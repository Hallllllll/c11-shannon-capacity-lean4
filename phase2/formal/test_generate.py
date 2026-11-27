"""Source-generation regression tests. Run with python3 -B test_generate.py."""
import hashlib
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

HERE = Path(__file__).resolve().parent
SOURCE = HERE.parent.parent / "c11-shannon-capacity-lean4"
PROTTI = "15582586090557143524934051605443136904729933830494234387625652511238161574916839372123149750083049477381054551299577047578167518160385837117810087560279395"


def save(path, data):
    path.write_text(json.dumps(data))


def cli(script, *args, success=True):
    result = subprocess.run([sys.executable, "-B", script, *args], capture_output=True, text=True)
    if (result.returncode == 0) != success:
        raise AssertionError(f"{result.args}\n{result.stdout}{result.stderr}")
    return result.stdout if success else result.stderr


class Generation(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory(dir=HERE)
        self.addCleanup(temp.cleanup)
        self.root = Path(temp.name)
        self.cert = self.root / "candidate.json"
        self.baseline = self.root / "baseline.json"
        self.project = self.root / "result"
        save(self.baseline, {"n": 11, "d": 1, "M": 1})

    def generate(self, *args, success=True, dest=None):
        return cli(HERE / "generate.py", "--certificate", self.cert, "--baseline", self.baseline,
                   "--out", dest or self.project, *args, success=success)

    def audit_plan(self):
        plan = json.loads(cli(HERE.parent / "audit/negative_replay.py", self.project,
                              "--certificate", "certificates/c11.json", "--plan"))
        self.assertEqual({p["file"] for p in plan.values()}, {"Data.lean", "Schedule.lean"})

    def test_release_and_pins(self):
        self.cert = SOURCE / "certificates/c11.json"
        save(self.baseline, {"n": 11, "dimension": 213, "M": PROTTI})
        self.assertIn("v1.0.0", self.generate(success=False))
        self.generate("--supplied-baseline")
        self.audit_plan()
        self.assertEqual((self.project / "certificates/c11.json").read_bytes(), self.cert.read_bytes())
        self.baseline = HERE.parent / "verification/baseline-v1.0.0.json"
        self.assertIn("strictly exceed", self.generate(success=False, dest=self.root / "tie"))

    def test_expanded_alphabet_and_mixed_arities(self):
        size = 71
        sep = [[False] * size for _ in range(size)]
        sep[1][70] = sep[70][1] = True
        base = [[] for _ in sep]
        base[0] = [0, 2]
        extra = [[] for _ in sep]
        extra[3] = [4, 6, 8]
        inner = [[] for _ in sep]
        inner[70] = [[0, 3, 0, 3]]
        obj = dict(n=11, base_dimension=3, sep=sep, bases={"alt": extra, "v": base},
                   tables={"four": inner, "five": [[[70, 0, 0, 0, 0]]]},
                   nodes=[dict(name="join!", children=["v", "alt"] * 2, table="four"),
                          dict(name="end?", children=["join!"] + ["v"] * 4, table="five")],
                   root="end?", M="576", d=24)
        draft = self.root / "draft.json"
        save(draft, obj)
        digest = hashlib.sha256(self.baseline.read_bytes()).hexdigest()
        cli(HERE.parent / "verification/finalize_candidate.py", draft, self.cert,
            "--baseline", self.baseline, "--baseline-sha256", digest)
        self.generate("--supplied-baseline", "--baseline-sha256", digest)
        self.audit_plan()
        data = (self.project / "Data.lean").read_text()
        self.assertIn("abbrev A := Fin 71", data)
        self.assertIn(str(1 << 70), data)
        self.assertIn("(70, [(0,", (self.project / "CodeTables/Part1.lean").read_text())
        self.assertIn("def M : ℕ := 576", (self.project / "Schedule.lean").read_text())
        self.assertIn("theorem comparison_bound", (self.project / "Main.lean").read_text())
        again = self.root / "again"
        self.generate("--supplied-baseline", dest=again)
        self.assertEqual((again / "sources.sha256").read_bytes(), (self.project / "sources.sha256").read_bytes())
        self.assertIn("rational inputs disagree", self.generate("--supplied-baseline", "--rational", "1/1", success=False,
                                                dest=self.root / "bad"))
        obj = json.loads(self.cert.read_text())
        obj["M"] = 577
        save(self.cert, obj)
        self.assertIn("recomputed", self.generate("--supplied-baseline", dest=self.root / "bad", success=False))
        self.assertFalse((self.root / "bad").exists())

    def test_exact_endpoint_and_one_label_table_reuse(self):
        base = [[0, 2, 22, 24, 242, 244, 264, 266]]
        obj = dict(n=11, base_dimension=3, sep=[[False]], bases={"v": base}, tables={"t": [[[0]]]},
                   nodes=[dict(name="a", children=["v"], table="t"), dict(name="b", children=["a"], table="t")],
                   root="b", M=8, dimension=3, L=1, Lnum=2, Lden=1)
        save(self.cert, obj)
        self.generate("--supplied-baseline")
        main = (self.project / "Main.lean").read_text()
        self.assertIn("(2 : ℝ) / 1 = (8 : ℝ)", main)
        self.assertIn("ratio_eq_root (by decide", main)
        self.assertEqual(len(list((self.project / "CodeTables").glob("*.lean"))), 2)


if __name__ == "__main__":
    unittest.main()
