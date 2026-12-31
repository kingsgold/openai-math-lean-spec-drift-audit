"""Compare the R05 probes to the independently extracted, pinned R02 headers."""
import json
import re
import sys
from verify import AXIOMS, HERE, check_environment, require


API_SYMBOLS = {
    'Cheby': ['vonMangoldt_cheby','cheby','chebyWith','Erdos970.cheby'],
    'Wiener': ['cheby','chebyWith','cheby.bigO','Erdos970.cheby','Erdos970.chebyWith'],
}


def api_results(label, checks):
    require([v['symbol'] for v in checks]==API_SYMBOLS[label], label+' API coverage')
    result = {}
    for v in checks:
        name, text = v['symbol'], v['message']
        if v['rc']==0 and re.search(r'^@?'+re.escape(name)+r'\s*:',text,re.M):
            status = 'resolved'
        elif v['rc']==1 and f'Unknown identifier `{name}`' in text and 'lean.unknownIdentifier' in text:
            status = 'unknown'
        else:
            status = 'inconclusive'
        result[name] = status
    return result


def verify(batches):
    expected = json.loads((HERE/'r05_inputs.json').read_text())
    passed, sessions = {}, []
    for batch in batches:
        stem = 'M01_R05_'+batch
        d = json.loads((HERE/(stem+'.json')).read_text())
        u = json.loads((HERE/(stem+'.usage.json')).read_text())
        check_environment(d, u, stem)
        require(d['tracked_source_check'] and not d['finish'].get('error'), 'end')
        if 'Wiener' in d['plan']['labels']:
            supplement = json.loads((HERE/'r05_wiener_inputs.json').read_text())
            require(list(supplement)==['Wiener'] and d['plan']['labels']==['Wiener'], 'supplement')
            expected.update(supplement)
        require(len(d['plan']['labels'])==len(d['decisions']) and set(d['plan']['labels'])==set(d['decisions'])<=set(expected), 'labels')
        sessions.append(dict(id=stem,started=d['run']['started'],ended=d['finish']['ended'],
                             wall_s=d['finish']['elapsed_s'],released=not u['after']['own_present']))
        for label in d['plan']['labels']:
            r, src = d[label], expected[label]
            require(r['passed'] is d['decisions'][label], label+' decision')
            if not r['passed']:
                print(label,'incomplete:',r.get('diagnostic','')[-500:])
                continue
            require(r['tree_rechecked'] and all(r[k]==src[k] for k in ('bridge','challenge','original','headers','package')),label+' inputs')
            require(r['config']==dict(challenge_module='ComparatorChallenges.R05'+label+'Question',
                                      solution_module='ComparatorChallenges.R05'+label+'Answer',
                                      theorem_names=src['theorems'],definition_names=[],
                                      permitted_axioms=AXIOMS,enable_nanoda=True) and r['rc']==0,label+' checker')
            events=['Running nanoda kernel on solution','nanoda kernel accepts the solution',
                    'Running Lean default kernel on solution.','Lean default kernel accepts the solution','Your solution is okay!']
            require([x for x in r['events'] if x in events]==events, label+' events')
            for n in src['theorems']:
                m = re.search("'"+re.escape(n)+r"' depends on axioms:\s*\[([^\]]*)\]",r['axioms'])
                ok = bool(m) and set(a.strip() for a in m[1].split(',')) <= set(AXIOMS)
                require(ok or "'"+n+"' does not depend on any axioms" in r['axioms'], n+' axioms')
            require(label not in passed, 'duplicate bridge')
            passed[label] = dict(batch=stem, names=src['theorems'], seconds=r['seconds'],
                                 header_equal_ignoring_whitespace=[''.join(a.split())==''.join(b.split()) for a,b in r['headers']])
            if label in API_SYMBOLS:
                passed[label]['api'] = api_results(label, r['api'])
            if label=='Moved':
                # The second entry in each pair describes the supplying module,
                # not a second header. It is not a measured text mismatch.
                del passed[label]['header_equal_ignoring_whitespace']
            if label=='Herbrand':
                passed[label]['legacy_tactic_rc'] = r['legacy_tactic_inference']['rc']
    scope = 'five R02 signatures, two Carleson imports and three newly public ClassFieldTheory opaques'
    if 'Wiener' in expected:
        scope += '; two-import Wiener supplement: two predicate equalities and a big-O caller'
    return {'scope':scope, 'sessions':sessions, 'permitted_axioms':AXIOMS,
            'passed':passed, 'remaining':sorted(set(expected)-set(passed)),
            'theorems':sum(len(p['names']) for p in passed.values()), 'submitted':False, 'auto_submit':False}


if __name__=='__main__':
    if len(sys.argv)==1:
        raise SystemExit('provide at least one run suffix')
    result=verify(sys.argv[1:])
    (HERE/'audit_r05.json').write_text(json.dumps(result,ensure_ascii=False,indent=2)+'\n')
    print('R05:',result['theorems'],'theorems, remaining',result['remaining'])
    if result['remaining']:
        raise SystemExit(2)
