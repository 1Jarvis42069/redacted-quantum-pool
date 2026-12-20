#!/usr/bin/env python3
"""Unit test of guard_mutation.classify (no cargo): the EQUIVALENT list is honest.
Run from pool/:  python3 -m unittest difftest/tools/test_guard_mutation.py   (or python3 difftest/tools/test_guard_mutation.py)"""
import os, re, sys, unittest
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import guard_mutation as g

EQ = ["S FRI idx range", "P zeta in trace domain"]
IDS = [m for m, _, _, _ in g.M]

def sweep(**over):
    """A full sweep: every mutant KILLED except the two equivalents (SURVIVED), with overrides."""
    v = {m: ("SURVIVED" if m in EQ else "KILLED some_test") for m in IDS}
    v.update(over)
    return [(m, v[m]) for m in IDS]

def mline(lines):
    m = re.search(r"MUTATION total=(\d+) killed=(\d+) equivalent=(\d+) not-killed=(\d+): \[(.*)\]", "\n".join(lines))
    return tuple(int(x) for x in m.groups()[:4]), re.findall(r"'([^']+)'", m[5])

class Classify(unittest.TestCase):
    def test_list_is_exactly_the_two_known_survivors(self):
        self.assertEqual(sorted(k[0] for k in g.EQUIVALENT), sorted(EQ))
        for k in g.EQUIVALENT: self.assertIn(k, g.M)  # the whole mutant, not just its id
        for m in EQ: self.assertIn(m, IDS)

    def test_known_survivors_accepted_gate_passes(self):
        lines, code = g.classify(sweep())
        self.assertEqual(code, 0)
        self.assertEqual(mline(lines), ((60, 58, 2, 0), []))
        self.assertIn(f"EQUIVALENT accepted=2: {EQ}", lines)

    def test_equivalent_killed_fails(self):
        for m in EQ:
            lines, code = g.classify(sweep(**{m: "KILLED new_test"}))
            self.assertEqual(code, 1, m)
            self.assertTrue(any(l.startswith("EQUIVALENT-KILLED") and m in l for l in lines), lines)

    def test_other_survivor_fails(self):
        lines, code = g.classify(sweep(**{"S row width": "SURVIVED"}))
        self.assertEqual(code, 1)
        self.assertEqual(mline(lines), ((60, 57, 2, 1), ["S row width"]))

    def test_equivalent_not_cleanly_survived_fails(self):
        for v in ("BUILD-ERROR", "EXIT 101"):
            lines, code = g.classify(sweep(**{EQ[0]: v}))
            self.assertEqual(code, 1, v)
            self.assertEqual(mline(lines)[1], [EQ[0]])

    def test_sweep_missing_an_equivalent_fails(self):
        res = [r for r in sweep() if r[0] != EQ[1]]
        self.assertEqual(g.classify(res)[1], 1)
        # a filtered run that does not cover it is fine
        res = [r for r in sweep() if r[0].startswith("K ")]
        self.assertEqual(g.classify(res, "K ")[1], 0)

    def test_unknown_equivalent_name_refused(self):
        old = dict(g.EQUIVALENT)
        try:
            g.EQUIVALENT["no such mutant"] = "x"
            with self.assertRaises(AssertionError): g.classify(sweep())
        finally:
            g.EQUIVALENT.clear(); g.EQUIVALENT.update(old)

    def _with_m(self, i, new):
        """classify with M[i] replaced by `new` (M restored after)."""
        old = list(g.M)
        try:
            g.M[i] = new
            return g.classify(sweep())
        finally:
            g.M[:] = old

    def test_equivalent_keyed_by_exact_mutant_not_name(self):
        """reviewer re-check 12-11 L5: a renamed mutant, or one whose mutated text changed, is not accepted."""
        for name in EQ:
            i = IDS.index(name); mid, f, kind, arg = g.M[i]
            # same id, changed mutated text: refused
            with self.assertRaises(AssertionError): self._with_m(i, (mid, f, kind, arg[:-1] + " {"))
            # same text, another file: refused
            with self.assertRaises(AssertionError): self._with_m(i, (mid, f + ".x", kind, arg))
        # renamed mutant (same text, new id): the list no longer matches anything: refused
        i = IDS.index(EQ[0]); mid, f, kind, arg = g.M[i]
        old = list(g.M)
        try:
            g.M[i] = (mid + " v2", f, kind, arg)
            with self.assertRaises(AssertionError): g.classify([(m if m != mid else mid + " v2", v) for m, v in sweep()])
        finally:
            g.M[:] = old

    def test_name_only_entry_refused(self):
        """A third entry added by id alone (the old key) is refused even though the id is a real mutant."""
        old = dict(g.EQUIVALENT)
        try:
            g.EQUIVALENT["S row width"] = "x"
            with self.assertRaises(AssertionError): g.classify(sweep(**{"S row width": "SURVIVED"}))
        finally:
            g.EQUIVALENT.clear(); g.EQUIVALENT.update(old)

    def test_duplicate_mutant_id_refused(self):
        old = list(g.M)
        try:
            g.M.append(g.M[IDS.index(EQ[0])][:3] + ("if something_else {",))
            with self.assertRaises(AssertionError): g.classify(sweep())
        finally:
            g.M[:] = old

if __name__ == "__main__": unittest.main()
