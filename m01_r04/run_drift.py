"""R05 follows R04. --check generates all probes locally without allocating a VM."""
import argparse
import json
from pathlib import Path
import subprocess as sp
import tempfile

import bridges
from run import HERE, PREVIOUS, launch


def generate(supplement=False):
    def blob(repo, rev, path):
        return sp.check_output(['gh','api','-H','Accept: application/vnd.github.raw+json',
                                f'repos/{repo}/contents/{path}?ref={rev}'],timeout=45)
    rev = PREVIOUS['run']['pins']['openai/math']
    manifest = json.loads(blob('openai/math',rev,'lean/lake-manifest.json'))
    deps = {p['name'].strip('«»'): p for p in manifest['packages']}
    samples = {}
    for label,(name,path,mod,key) in bridges.BRIDGES.items():
        if (label=='Wiener') != supplement:
            continue
        pkg = deps[name]
        repo = pkg['url'].removeprefix('https://github.com/').removesuffix('.git')
        raw = blob(repo,pkg['rev'],path)
        diff = blob('openai/math',rev,'lean/patches/'+name+'-lean4341.patch')
        with tempfile.TemporaryDirectory(dir=HERE) as home:
            target = Path(home)/path
            target.parent.mkdir(parents=True,exist_ok=True)
            target.write_bytes(raw)
            extra = bridges.extra_path(label,path)
            files = [path,extra] if extra else [path]
            sp.run(['git','apply',*['--include='+f for f in files]],cwd=home,input=diff,check=True)
            after = target.read_text()
            other = (Path(home)/extra).read_text() if extra else None
        if after == raw.decode():
            raise ValueError('patch not applied')
        src, problem, names, headers = bridges.make_bridge(label,raw.decode().strip(),after,other)
        if problem.count('sorry') != len(names) or src == problem:
            raise ValueError('missing challenge')
        samples[label] = dict(package=name,original=path,headers=headers,bridge=src,challenge=problem,theorems=names)
    dest = 'r05_wiener_inputs.json' if supplement else 'r05_inputs.json'
    (HERE/dest).write_text(json.dumps(samples,ensure_ascii=False,indent=2)+'\n')


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('--batch', choices=list('abcdefgh'), required=True)
    parser.add_argument('--labels', nargs='+', choices=list(bridges.BRIDGES), default=[l for l in bridges.BRIDGES if l!='Wiener'])
    parser.add_argument('--check', action='store_true')
    parser.add_argument('--capacity-retries', type=int, default=0, choices=range(5))
    args = parser.parse_args()
    if len(set(args.labels))!=len(args.labels):
        parser.error('duplicate probe labels')
    if 'Wiener' in args.labels and len(args.labels)!=1:
        parser.error('run the two-import supplement separately')
    if args.check:
        generate(supplement='Wiener' in args.labels)
    plan = dict(id='M01_R05_'+args.batch, labels=args.labels, account='0780', auto_submit=False,
                submitted=False, wall=13200)
    d = launch(plan, payload='bridges.py', check=args.check, retries=args.capacity_retries)
    if d is not None and d['decisions'] != dict.fromkeys(args.labels,True):
        raise SystemExit('some bridges incomplete; inspect the corresponding records')
