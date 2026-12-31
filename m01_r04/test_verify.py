"""Negative controls for the offline receipt checker. No synthetic proof is counted."""
import copy
import json
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

import verify
import verify_drift


class ReceiptTests(unittest.TestCase):
    def setUp(self):
        self.group = dict(package='Example', paths=['lean/A/B.lean'], modules=['A.B'],
                          roots=1, roots_by_module={'A.B': 1}, sample=['example'], flagged=[],
                          passed=True, tree_rechecked=True, source_count=1, closure=9,
                          export_bytes=1234, nanoda_message='Checked 9 declarations with no errors',
                          **{k: {'rc': 0} for k in ('build', 'export', 'lean', 'nanoda')})

    def check(self, *groups):
        return verify.package_record('Example', groups, ['lean/A/B.lean'])

    def test_positive(self):
        self.assertEqual(self.check(self.group)['roots'], 1)

    def test_mutations(self):
        for changes in [dict(package='Wrong'), dict(passed=False), dict(tree_rechecked=False),
                        dict(roots=0), dict(closure=0), dict(roots_by_module={}), dict(export_bytes=0),
                        dict(paths=['A/B.lean']), dict(modules=['A.C']), dict(unmapped=['A.B']),
                        dict(nanoda_message='Checked 0 declarations with no errors'),
                        dict(nanoda_message='Checked 8 declarations with no errors'),
                        dict(nanoda_message='axiom sorryAx\nChecked 9 declarations with no errors'),
                        dict(nanoda_message='Checked 9 declarations with no errors, skipping exported but unpermitted axioms'),
                        dict(nanoda_message='Checked 9 declarations with no typechecker errors, 1 pretty printer errors'),
                        *[{k:{'rc':124}} for k in ('build','export','lean','nanoda')]]:
            with self.subTest(changes=changes), self.assertRaises(ValueError):
                self.check(self.group | changes)

    def test_duplicate_split(self):
        with self.assertRaises(ValueError):
            self.check(self.group, copy.deepcopy(self.group))

    def test_reject_prior_driver_error(self):
        d = json.loads((verify.HERE.parent/'sp6h_mac_m01_frontier/M01_repair_b.json').read_text())
        for row in (v for k,v in d.items() if k.startswith('pkg_')):
            with self.subTest(pkg=row['package']), self.assertRaises(ValueError):
                verify.check_group(row,row['package'])

    def test_reference(self):
        self.assertEqual(len(verify.reference()), 24)

    def test_interrupt_and_environment(self):
        stem = 'M01_R04_i'
        receipt = json.loads((verify.HERE/(stem+'.json')).read_text())
        usage = json.loads((verify.HERE/(stem+'.usage.json')).read_text())
        verify.check_run(receipt, usage, stem)
        for patch in [dict(session='wrong'), dict(stop_rc=1), dict(submitted=True),
                      dict(cli=usage['cli']+['--gpu']), dict(public_push=True),
                      dict(before={'own_present':True}),dict(after={'own_present':True})]:
            with self.subTest(patch=patch), self.assertRaises(ValueError):
                verify.check_run(receipt,usage | patch,stem)
        result = verify.summarize(['i'])
        self.assertEqual(set(result['packages']), {'ClassFieldTheory'})
        self.assertFalse(result['attempts']['oka'][0]['passed'])
        self.assertNotIn('AINTLIB', result['attempts'])
        with self.assertRaisesRegex(ValueError,'duplicate success'):
            verify.summarize(['i','i'])

    def test_source_probes(self):
        inputs = json.loads((verify.HERE/'r05_inputs.json').read_text())
        self.assertEqual(sum(len(v['theorems']) for v in inputs.values()), 10)
        for v in inputs.values():
            self.assertNotIn('sorry', v['bridge'])
            self.assertEqual(v['challenge'].count('sorry'),len(v['theorems']))
        for label in ('Ord','Limit'):
            (old,new), = inputs[label]['headers']
            self.assertEqual(old.replace(':',' : ').split(),new.replace(':',' : ').split())
        self.assertIn('Coe (E → ℝ) (E → ℂ)',inputs['Cheby']['bridge'])
        modules = json.loads((verify.HERE/'zero_root_sources.json').read_text())
        split, = [m['split'] for m in modules.values() if 'split' in m]
        self.assertEqual(sum(m['named_blocks'] for m in split['by_module'].values()),30)
        self.assertEqual({old.split()[2] for old,new in inputs['Visibility']['headers']},set(split['visibility']))
        for old,new in inputs['Visibility']['headers']:
            self.assertEqual(old.replace('private opaque','public opaque',1),new)


class LegacyTests(unittest.TestCase):
    def test_legacy_verdicts(self):
        d = verify_drift.verify(['b'])
        self.assertEqual((d['theorems'],d['remaining']), (10, []))
        self.assertEqual(d['passed']['Herbrand']['legacy_tactic_rc'],0)
        self.assertEqual(d['passed']['Cheby']['api'],
                         {'vonMangoldt_cheby':'resolved','cheby':'unknown',
                          'chebyWith':'unknown','Erdos970.cheby':'unknown'})
        with self.assertRaisesRegex(ValueError,'duplicate bridge'):
            verify_drift.verify(['b','b'])

    def test_wiener_imports(self):
        result = verify_drift.verify(['b','c'])
        self.assertEqual((result['theorems'],result['remaining']),(13,[]))
        self.assertTrue(all(s['released'] for s in result['sessions']))
        extra = result['passed']['Wiener']
        self.assertEqual(extra['api'],{'cheby':'unknown','chebyWith':'unknown',
                                      'cheby.bigO':'resolved','Erdos970.cheby':'resolved',
                                      'Erdos970.chebyWith':'resolved'})
        self.assertEqual(extra['header_equal_ignoring_whitespace'], [True,True,False])
        inputs = json.loads((verify.HERE/'r05_wiener_inputs.json').read_text())['Wiener']
        self.assertEqual(inputs['challenge'].count('sorry'),3)
        self.assertNotIn('sorry',inputs['bridge'])
        self.assertEqual(inputs['bridge'].count('  rfl'),2)
        self.assertIn('exact _root_.cheby.bigO (f := f) h',inputs['bridge'])

    def test_name_diagnostics(self):
        d = json.loads((verify.HERE/'M01_R05_b.json').read_text())
        api = d['Cheby']['api']
        with self.assertRaisesRegex(ValueError,'coverage'):
            verify_drift.api_results('Cheby',api[:-1])
        api[0]['message'] = 'no output for this name'
        api[1]['rc'] = 124
        api[2]['message'] = api[1]['message']
        results = verify_drift.api_results('Cheby',api)
        self.assertEqual(list(results.values()), ['inconclusive']*3+['unknown'])

    def test_corrupt_bridge(self):
        d = json.loads((verify.HERE/'M01_R05_b.json').read_text())
        with tempfile.TemporaryDirectory(dir=verify.HERE) as td, patch.object(verify_drift,'HERE',Path(td)):
            for name in ('M01_R05_b.usage.json','r05_inputs.json'):
                (Path(td)/name).write_bytes((verify.HERE/name).read_bytes())
            for field,value in [('events',[]),('rc',124),('tree_rechecked',False),('bridge','sorry'),
                                ('challenge',''),('axioms',"'HasseWeil.m01_ord' depends on axioms: [sorryAx]")]:
                with self.subTest(field=field), self.assertRaises(ValueError):
                    changed = d | {'Ord':d['Ord'] | {field:value}}
                    (Path(td)/'M01_R05_b.json').write_text(json.dumps(changed))
                    verify_drift.verify(['b'])


if __name__ == '__main__':
    unittest.main()
