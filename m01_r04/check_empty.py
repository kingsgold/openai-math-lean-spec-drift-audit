"""Explain modules without eligible exported roots from their exact patched source."""
import collections
import json
from pathlib import Path
import re
import subprocess as sp
import tempfile

from verify import HERE, R03, require


def fetch(repo,rev,path):
    return sp.check_output(['gh','api','-H','Accept: application/vnd.github.raw+json',
                            f'repos/{repo}/contents/{path}?ref={rev}'],timeout=45)


def commands(raw):
    # These files are limited to imports/namespace directives. Retain unknown
    # commands for manual inspection rather than treating them as imports.
    text = []
    depth = 0
    for line in raw.splitlines():
        buf, i = '', 0
        while i < len(line):
            if line.startswith('--',i) and not depth:
                break
            if line.startswith('/-',i):
                depth += 1
                i += 2
            elif line.startswith('-/',i) and depth:
                depth -= 1
                i += 2
            else:
                if not depth:
                    buf += line[i]
                i += 1
        if buf.strip():
            text.append(buf.strip())
    require(not depth, 'unclosed comment')
    return text


# Source-level comparison for the one ClassFieldTheory split. Instances, section
# context and attributes are not part of these named declaration blocks.
NAMED = re.compile(r"^(?:(public|private) )?((?:noncomputable )?(?:theorem|lemma|def|opaque|abbrev))\s+([\w']+)", re.M)


def named_blocks(text):
    out = {}
    for match in NAMED.finditer(text):
        access, kind, symbol = match.groups()
        body = re.split(r'\n(?=\S)',text[match.end():],maxsplit=1)[0].rstrip()
        require(symbol not in out, 'duplicate declaration: '+symbol)
        out[symbol] = access, kind, body
    return out


def inspect_split(path, before, after, diff, group):
    base = path[:-5]
    files = [p for p in json.loads((HERE/'sources.json').read_text())['ClassFieldTheory']
             if p.startswith(base) and p != path]
    require(len(files) == 5, 'unexpected split')
    with tempfile.TemporaryDirectory(dir=HERE) as folder:
        sp.run(['git','apply',*['--include='+p for p in files]],input=diff,cwd=folder,check=True)
        pieces = {Path(p).stem: (Path(folder)/p).read_text() for p in files}
    prefix = Path(path).stem
    chain = [prefix+s for s in ['Existence','FixedFields','NormRestriction','Automorphisms','Base']]
    roots = json.loads((HERE/(group['run']+'.json')).read_text())[group['key']]['roots_by_module']
    ns = next(m for m in roots if m.endswith('.'+prefix))[:-len(prefix)]
    old = named_blocks(before)
    require(len(old) == 30 and all(':=' in body for _,_,body in old.values()), 'block boundaries')
    changes, sizes, prev = {}, {}, after
    for module in chain:
        require('import '+ns+module in commands(prev), 'missing split import '+module)
        prev = pieces[module]
        require([l for l in commands(prev) if l.startswith('namespace ')] ==
                ['namespace GlobalClassFieldTheory','namespace Reciprocity'], 'wrong namespace')
        moved = named_blocks(prev)
        sizes[module] = {'named_blocks':len(moved),'export_roots':roots[ns+module]}
        for name,(access,kind,body) in moved.items():
            prev_access,prev_kind,prev_body = old.pop(name)
            require((kind,body)==(prev_kind,prev_body), 'changed block: '+name)
            if access!=prev_access:
                require((prev_access,access,kind)==('private','public','opaque'), 'unexpected visibility')
                changes[name] = {'module':module,'kind':kind,'from':prev_access,'to':access}
    require(not old and len(changes)==3, 'split coverage')
    return {'import_chain':chain, 'by_module':sizes, 'visibility':changes,
            'comparison':'same kind and same trimmed block after name up to next unindented line; excludes instances, attributes, imports and elaboration'}


def inspect_mathlib(mod, before, imports, mathlib):
    """Compare just these three upstreamed code fragments, not whole APIs."""
    target = mod.replace('Oka.', 'Mathlib.', 1).replace('Carleson.ToMathlib.', 'Mathlib.', 1)
    require(any(s in ('public import '+target, 'import '+target) for s in imports), 'missing direct import')
    repo = mathlib['url'].removeprefix('https://github.com/').removesuffix('.git')
    src = fetch(repo, mathlib['rev'], target.replace('.','/')+'.lean').decode()
    def code(content):
        return [s for s in commands(content) if not re.match(r'^(?:public )?import ',s)]
    old, new = code(before), code(src)
    result = {'import':target, 'pin':mathlib['rev'][:12], 'comparison':'comments and outer line whitespace stripped'}
    if '.Sheaf.' in mod:
        require(old==new, 'Sheaf source mismatch outside imports')
        result.update(scope='complete file except imports', lines=len(old))
    elif '.Presheaf.' in mod:
        start = next(i for i,s in enumerate(old) if s.startswith('def toSubfunctor '))
        end = old.index('end Submodule')
        first = new.index(old[start])
        require(new[first:first+end-start]==old[start:end], 'Presheaf definitions changed')
        context = iter(new)
        require(all(line in context for line in old),'Presheaf context reordered or missing')
        result.update(scope='toSubfunctor through mem_toSubfunctor_obj; surrounding lines in order',lines=end-start)
    else:
        require(list(named_blocks(before))==["ciSup₂_le'", "exists_lt_of_lt_ciSup₂'"], 'unexpected legacy names')
        starts = [i for i,s in enumerate(old) if s.startswith('theorem ')]
        end = old.index('end ConditionallyCompleteLinearOrderBot')
        require(len(starts)==2 and end-starts[0]==6, 'unexpected Carleson block boundaries')
        for start,stop in zip(starts,[starts[1],end],strict=True):
            first = new.index(old[start])
            require([line.replace(' => ',' ↦ ') for line in old[start:stop]]==new[first:first+stop-start],
                    'Carleson theorem block changed')
        result.update(scope='two theorem blocks; lambda arrow normalized; ambient variables not compared',lines=6)
    return result


def inspect(*, reuse=False):
    audit = json.loads((HERE/'audit_r04.json').read_text())
    target = HERE/'zero_root_sources.json'
    cached = json.loads(target.read_text()) if reuse and target.exists() else {}
    sources = json.loads((HERE/'sources.json').read_text())
    rev = R03['run']['pins']['openai/math']
    manifest = json.loads(fetch('openai/math',rev,'lean/lake-manifest.json'))
    deps = {p['name'].strip('«»'): p for p in manifest['packages']}
    out = {}
    for name,g in audit['packages'].items():
        missing = []
        for mod in g['zero_root_modules']:
            saved = cached.get(mod)
            if saved and saved['package']==name and saved['file'] in sources[name] and not saved['unexplained']:
                out[mod] = saved
            else:
                missing.append(mod)
        if not missing:
            continue
        dep = deps[name]
        repo = dep['url'].removeprefix('https://github.com/').removesuffix('.git')
        diff = fetch('openai/math',rev,'lean/patches/'+name+'-lean4341.patch')
        require(len(diff)==R03['patches'][name]['bytes'], 'patch size')
        for mod in missing:
            [path] = [p for p in sources[name] if ('/'+p).endswith('/'+mod.replace('.','/')+'.lean')]
            added = b'--- /dev/null\n+++ b/'+path.encode()+b'\n' in diff
            with tempfile.TemporaryDirectory(dir=HERE) as folder:
                dest = Path(folder)/path
                before = '' if added else fetch(repo,dep['rev'],path).decode()
                if not added:
                    dest.parent.mkdir(parents=True, exist_ok=True)
                    dest.write_text(before)
                sp.run(['git','apply','--include='+path],input=diff,cwd=folder,check=True)
                after = dest.read_text()
            cmds = commands(after)
            imports = [s for s in cmds if re.match(r'^(?:public )?import ',s)]
            extra = [s for s in cmds if s not in imports and not re.match(
                r'^(?:module$|public section$|namespace |end(?: |$)|set_option |open |variable |include )',s)]
            prior = list(named_blocks(before))
            out[mod] = {'package':name,'file':path,'added':added,'imports':len(imports),
                        'other_commands':dict(collections.Counter(c.split()[0] for c in cmds if c not in imports)),
                        'prior_declaration_names':prior,'unexplained':extra[:6]}
            if path.endswith('/FinitePadicAuxiliaryField.lean'):
                out[mod]['split'] = inspect_split(path,before,after,diff,g)
            if mod in {'Carleson.ToMathlib.Order.ConditionallyCompleteLattice.Indexed',
                       'Oka.Algebra.Category.ModuleCat.Presheaf.Submodule',
                       'Oka.Algebra.Category.ModuleCat.Sheaf.Submodule'}:
                out[mod]['mathlib'] = inspect_mathlib(mod,before,imports,deps['mathlib'])
            if mod=='HasseWeil.Foundation.WronskianAux.CNorm':
                require(commands(before)==cmds==['import Mathlib.Algebra.Polynomial.Basic'], 'CNorm code changed')
                out[mod]['unchanged_import'] = cmds[0]
    require(len(out)==sum(len(g['zero_root_modules']) for g in audit['packages'].values()),'missing zero-root file')
    target.write_text(json.dumps(out,ensure_ascii=False,indent=2)+'\n')
    require(not any(v['unexplained'] for v in out.values()), 'unexplained commands: '+str(target))
    print('Confirmed',len(out),'zero-root modules, prior named blocks:',
          {k:len(v['prior_declaration_names']) for k,v in out.items() if v['prior_declaration_names']})


if __name__=='__main__':
    inspect()
