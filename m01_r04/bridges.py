"""R05: test the five R02 signatures in the patched environment, not the whole old toolchain."""
import re

BRIDGES = {
    'Moved': ('carleson', 'Carleson/ToMathlib/Order/ConditionallyCompleteLattice/Indexed.lean',
              'Carleson.ToMathlib.Order.ConditionallyCompleteLattice.Indexed', "theorem ciSup₂_le'"),
    'Ord': ('AINTLIB', 'projects/HasseWeil/HasseWeil/Pic0/ClassGroupNorm.lean',
            'HasseWeil.Pic0.ClassGroupNorm', 'theorem Ring.ord_finset_prod'),
    'Herbrand': ('ClassFieldTheory', 'Lean4/GaloisCohomology/Cyclic/Herbrand/HerbrandLowDegree/Basic.lean',
                 'GaloisCohomology.Cyclic.Herbrand.HerbrandLowDegree.Basic', 'def rightRegularFunctionHerbrandH0'),
    'Limit': ('gromov', 'Gromov/Harmonic/LaplaceLinear.lean',
              'Gromov.Harmonic.LaplaceLinear', 'lemma F_n_conv_mu_lim'),
    'Cheby': ('PrimeNumberTheoremAnd', 'PrimeNumberTheoremAnd/Wiener.lean',
              'PrimeNumberTheoremAnd.Wiener', 'theorem vonMangoldt_cheby'),
    'Wiener': ('PrimeNumberTheoremAnd', 'PrimeNumberTheoremAnd/Wiener.lean',
               'PrimeNumberTheoremAnd.Wiener', 'lemma cheby.bigO'),
    'Visibility': ('ClassFieldTheory',
                   'Lean4/ClassFieldTheory/GlobalClassFieldTheory/Reciprocity/LocalGlobalArtinCompatibility/FinitePadicAuxiliaryField.lean',
                   'ClassFieldTheory.GlobalClassFieldTheory.Reciprocity.LocalGlobalArtinCompatibility.FinitePadicAuxiliaryField',
                   'private opaque'),
}


def head(text, key):
    hits = [s for s in text.split('\n') if s.startswith(key+' ')]
    if len(hits) != 1:
        raise ValueError('ambiguous header: '+key)
    return text[text.index('\n'+hits[0])+1:].split(':= by', 1)[0].strip()


def old_def(text, name):
    return next(s for s in text.splitlines() if s.startswith('def '+name+' '))


def extra_path(label, path):
    if label=='Visibility':
        return path.removesuffix('.lean')+'Automorphisms.lean'
    if label=='Wiener':
        return path.replace('/Wiener.lean','/Erdos970/Wiener.lean')


def make_bridge(label, old, new, extra=None):
    pkg, path, mod, key = BRIDGES[label]
    keys = [key] if label != 'Herbrand' else [key, 'def rightRegularFunctionHerbrandHMinusOne']
    src = 'import '+mod+'\n\nset_option autoImplicit false\n'
    pairs = [] if label in ('Moved','Visibility','Wiener') else [[head(src, k) for src in (old,new)] for k in keys]
    if label == 'Wiener':
        # Root Wiener does not transitively import the Erdos970 module.
        if 'namespace Erdos970' not in extra or old_def(old,'cumsum') != old_def(new,'cumsum'):
            raise ValueError('unexpected Wiener source')
        if any(old_def(old,n)!=old_def(extra,n) for n in ('chebyWith','cheby','cumsum')):
            raise ValueError('changed Erdos970 definitions')
        if 'replace hcheby := hcheby.bigO' not in old or 'replace hcheby := cheby.bigO hcheby' not in new:
            raise ValueError('unexpected caller')
        pairs = [[old_def(old,n),old_def(extra,n)] for n in ('chebyWith','cheby')]
        pairs.append([head(old,key),head(new,'theorem cheby.bigO')])
        src = 'import '+mod+'\nimport PrimeNumberTheoremAnd.Erdos970.Wiener\n\n'
        src += 'set_option autoImplicit false\nopen Filter\nnamespace M01Import\n'
        src += old_def(old,'chebyWith')+'\n'+old_def(old,'cheby')+'\n'
        src += '''variable {f : ℕ → ℂ}
theorem m01_with (C : ℝ) : chebyWith C f = Erdos970.chebyWith C f := by
  rfl
theorem m01_exists : cheby f = Erdos970.cheby f := by
  rfl
'''
        src += pairs[2][0].replace(key,'theorem m01_bigO')+' := by\n  exact _root_.cheby.bigO (f := f) h\nend M01Import\n'
        names = ['M01Import.m01_'+k for k in ('with','exists','bigO')]
    elif label == 'Visibility':
        # Import only the original module path, not any split component. Copy
        # the original binders and opens, and reactivate the moved instances.
        if new.splitlines()[-1] != 'import '+mod+'Existence':
            raise ValueError('unexpected import shim')
        src += old[old.index('open scoped IsMulCommutative'):old.index('local instance (p : Nat.Primes)')]
        src += '''local instance m01_prime (p : Nat.Primes) : Fact p.1.Prime := ⟨p.2⟩
attribute [local instance] rationalSeparableClosureAlgebra
  finitePadicAuxiliaryExtensionNormal finitePadicAuxiliaryExtensionQuotientFinite
  finitePadicAuxiliaryExtensionQuotientIsMulCommutative
'''
        names = []
        for i,block in enumerate(re.split(r'^private opaque\s+',old,flags=re.M)[1:]):
            header = block.split(':= by',1)[0].rstrip()
            symbol = header.split()[0]
            args = re.findall(r'^    \((\w+) :',header,re.M)
            if args != [['v','p','τ'],['v','p','τ','hdecomposition'],['v','p','τ','hτ']][i]:
                raise ValueError('unexpected binders: '+symbol)
            alias = 'm01_import_'+str(i)
            names.append('GlobalClassFieldTheory.Reciprocity.'+alias)
            moved = re.split(r'^public opaque\s+',extra,flags=re.M)[i+1].split(':= by',1)[0].rstrip()
            if moved != header:
                raise ValueError('changed opaque type: '+symbol)
            pairs.append(['private opaque '+header, 'public opaque '+moved])
            src += 'theorem '+alias+header[len(symbol):]+' := by\n  exact '+symbol+' (K := K) (L := L) '+' '.join(args)+'\n'
        if len(names)!=3:
            raise ValueError('unexpected private opaque count')
        src += 'end Reciprocity\nend GlobalClassFieldTheory\nend\n'
    elif label == 'Moved':
        if 'import Mathlib.Order.ConditionallyCompleteLattice.Indexed' not in new or 'theorem ' in new:
            raise ValueError('unexpected compatibility shim')
        src += '\n'.join(l for l in old.splitlines() if l.startswith('variable '))+'\n'
        names = ['m01_ciSup', 'm01_ciSup_exists']
        for k, alias in zip([key, "theorem exists_lt_of_lt_ciSup₂'"],names,strict=True):
            original = k + old.split(k,1)[1].split(':=',1)[0].rstrip()
            pairs.append([original,'supplied by Mathlib through the patched module'])
            src += original.replace(k,'theorem '+alias,1)+' := by\n  exact '+k.split()[1]+' h\n'
    elif label == 'Ord':
        src += '\nnamespace HasseWeil\n'+pairs[0][0].replace(key, 'theorem m01_ord')
        src += ' := by\n  exact Ring.ord_finset_prod s c hc\nend HasseWeil\n'
        names = ['HasseWeil.m01_ord']
    elif label == 'Limit':
        src += '\nnamespace GeneratesNS\nopen Generates MeasureTheory\nvariable [hGS : Generates]\ninclude hGS\n'
        src += pairs[0][0].replace(key, 'theorem m01_limit')
        src += ' := by\n  exact F_n_conv_mu_lim f_n_limit\nend GeneratesNS\n'
        names = ['GeneratesNS.m01_limit']
    elif label == 'Cheby':
        src += '\nopen Real BigOperators ArithmeticFunction\nnamespace M01Legacy\n'
        # Recreate the two former abbreviating definitions *as written*. Keep the
        # root cumsum of the patched module; separately check its text below.
        if old_def(old, 'cumsum') != old_def(new, 'cumsum'):
            raise ValueError('cumsum definition also changed')
        src += old_def(old, 'chebyWith')+'\n'+old_def(old, 'cheby')+'\n'
        # Λ is real-valued; the old statement used this file-local coercion.
        [coe] = [l for l in old.splitlines() if l.startswith('local instance {E : Type*} : Coe (E → ℝ) (E → ℂ)')]
        src += coe+'\n'+pairs[0][0].replace(key, 'theorem m01_cheby')
        src += ' := by\n  exact _root_.vonMangoldt_cheby\nend M01Legacy\n'
        names = ['M01Legacy.m01_cheby']
    else:
        ns = 'CyclicCohomology.ProfiniteCohomology.Herbrand'
        src += f'''\nnamespace {ns}
noncomputable section
universe uG uB
variable {{G : Type uG}} {{B : Type uB}} [Group G] [Fintype G] [CommGroup B]
'''
        names = []
        for key, suffix in zip(keys, ['h0','hminus'], strict=True):
            name = key.split()[1]
            defn = old[old.index('\n'+key+' ')+1:].split('\n\n',1)[0]
            old_body = defn.split(':= by',1)[1]
            if old_body.strip() != new[new.index('\n'+key+' ')+1:].split(':= by',1)[1].split('\n\n',1)[0].strip():
                raise ValueError('unexpected body change: '+name)
            # Express the old letI/exact body as a term for the equality test.
            # Test the old tactic-style inference separately, so its elaborator
            # status does not stand in for equality of the two quotient types.
            term = defn.replace(key,'def m01_old_'+suffix,1).replace(':= by\n', ':=\n', 1)
            src += term.replace('\n  exact Herbrand', '\n  Herbrand', 1)+'\n'
            bind, arg = ('', '') if suffix == 'h0' else (' (σ : G)', ' σ')
            src += f'''theorem m01_{suffix}{bind} :
    m01_old_{suffix} (G := G) (B := B){arg} = {name} (G := G) (B := B){arg} := by
  rfl
'''
            names.append(ns+'.m01_'+suffix)
        src += 'end\nend '+ns+'\n'
    # Replace only the one-line proof for each test, not the def bodies.
    challenge, n = re.subn(r'(?m)^(theorem m01_[\s\S]*? := by)\n  (?:exact [^\n]+|rfl)$', r'\1\n  sorry', src)
    if n != len(names) or 'sorry' in src or 'axiom ' in src:
        raise ValueError('bad bridge generation')
    return src, challenge, names, pairs


def check_symbol(mod, name, tag):
    path = root/('Check'+tag+'.lean')
    path.write_text('import '+mod+'\n#check @'+name+'\n')
    r, out = run(['lake','env','lean',path],lean,limit=300,must=False)
    r['message'] = clean(out)[-550:]
    r['symbol'] = name
    return r


def drift():
    emit('plan', PLAN)
    tools()
    controls()
    prepare()
    outcomes = {}
    for label in PLAN['labels']:
        name, rel, mod, _ = BRIDGES[label]
        try:
            pkg = packages/name
            before = get('git','show','HEAD:'+rel,cwd=pkg)
            after = (pkg/rel).read_text()
            extra = extra_path(label,rel)
            src, challenge, names, pairs = make_bridge(label,before,after,(pkg/extra).read_text() if extra else None)
            cfg = dict(challenge_module='ComparatorChallenges.R05'+label+'Question',
                       solution_module='ComparatorChallenges.R05'+label+'Answer',
                       definition_names=[], theorem_names=names, permitted_axioms=AXIOMS)
            for field, data in [('challenge_module',challenge), ('solution_module',src)]:
                with (lean/(cfg[field].replace('.','/')+'.lean')).open('x') as f:
                    f.write(data)
            outcome = compare(lean,cfg,label,5400)
            outcome.update(original=rel, package=name, headers=pairs, bridge=src, challenge=challenge)
            if outcome['passed']:
                probe = root/('Axioms'+label+'.lean')
                probe.write_text('import '+cfg['solution_module']+'\n'+''.join('#print axioms '+n+'\n' for n in names))
                outcome['axioms'] = clean(get('lake','env','lean',probe,cwd=lean))[-1100:]
                if label=='Cheby':
                    outcome['api'] = [check_symbol(mod,k,str(i)) for i,k in enumerate(
                        ['vonMangoldt_cheby','cheby','chebyWith','Erdos970.cheby'])]
                if label=='Wiener':
                    imports = mod+'\nimport PrimeNumberTheoremAnd.Erdos970.Wiener'
                    outcome['api'] = [check_symbol(imports,k,'W'+str(i)) for i,k in enumerate(
                        ['cheby','chebyWith','cheby.bigO','Erdos970.cheby','Erdos970.chebyWith'])]
                if label=='Herbrand':
                    legacy = root/'LegacyInference.lean'
                    body = re.sub(r'(def m01_old_.*) :=\n',r'\1 := by\n',src)
                    legacy.write_text(body.replace('\n  HerbrandH','\n  exact HerbrandH'))
                    status, _ = run(['lake','env','lean',legacy],lean,must=False)
                    outcome['legacy_tactic_inference'] = status
                if any((lean/(cfg[k].replace('.','/')+'.lean')).read_text()!=s for k,s in
                       [('challenge_module',challenge),('solution_module',src)]):
                    raise ValueError('probe source changed')
                get('git','diff','--exit-code','--quiet',cwd=pkg,
                    env={'GIT_INDEX_FILE': str(root/(name+'.index'))})
                get('git','apply','--reverse','--check',lean/'patches'/(name+'-lean4341.patch'),cwd=pkg)
                outcome['tree_rechecked'] = True
        except (OSError, ValueError, RuntimeError, StopIteration) as e:
            outcome={'passed':False, 'diagnostic':clean(repr(e))[-1100:]}
        outcomes[label]=outcome['passed']
        emit(label,outcome)
    emit('decisions',outcomes)
    get('git','diff','--exit-code','--quiet','--','OAI','ComparatorChallenges','patches','lakefile.lean',cwd=lean)
    emit('tracked_source_check',True)


if __name__ == '__main__':
    WALL = PLAN['wall']
    remote(workload=drift, audit_id=PLAN['id'])
