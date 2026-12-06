"""Exercise the public entry point with a real Lake import and a namespaced private theorem."""

import json
from http.server import BaseHTTPRequestHandler, HTTPServer
from pathlib import Path
import subprocess
import sys
import tempfile
import threading
import unittest

ROOT = Path(__file__).resolve().parents[1]
HEADER = "private theorem short (p : Prop) (h : p) : p := "
OLD = "by\n  have k : p := by exact bridge p h\n  exact k"
PREFIX = "import Atlas.Support\nnamespace Atlas\n/- π, λ, ∀ -/\n" + HEADER
SUFFIX = "\ntheorem used (p : Prop) (h : p) : p := short p h\nend Atlas\n"


class OptimizeTest(unittest.TestCase):
    def setUp(self):
        self.temp = tempfile.TemporaryDirectory()
        self.addCleanup(self.temp.cleanup)
        self.project = Path(self.temp.name)
        (self.project / "Atlas").mkdir()
        (self.project / "lean-toolchain").write_text("leanprover/lean4:v4.36.0\n")
        (self.project / "lakefile.toml").write_text(
            'name = "trial"\n[leanOptions]\nautoImplicit = false\n[[lean_lib]]\nname = "Atlas"\n')
        (self.project / "Atlas/Support.lean").write_text(
            "namespace Atlas\ntheorem bridge (p : Prop) (h : p) : p := h\nend Atlas\n")
        self.input = self.project / "Atlas/Review.lean"
        self.input.write_text(PREFIX + OLD + SUFFIX)
        self.output = self.project / "Chosen.lean"

    def invoke(self, *args, metric="length", theorem="Atlas.short", check=True):
        result = subprocess.run([str(ROOT / "improver"), "optimize", str(self.input), "--theorem", theorem,
                                 "--metric", metric, "--output", str(self.output), *args],
                                capture_output=True, text=True, check=check)
        return json.loads(result.stdout) if check else result

    def term(self, name, proof):
        file = self.project / name
        file.write_text(proof)
        return str(file)

    def test_candidates(self):
        examples = [
            ("wrong-type", "by exact True.intro"),
            ("sorry", "by sorry"),
            ("extra-command", "h\naxiom injected : False"),
            ("changed-header", "<IMPROVED>" + HEADER.replace(": p :=", ": True :=") + "True.intro</IMPROVED>"),
            ("changed-privacy", "<IMPROVED>" + HEADER.removeprefix("private ") + "h</IMPROVED>"),
            ("tie", OLD),
            ("checkpoint", "<IMPROVED>\n" + HEADER + "by exact h\n</IMPROVED>"),
            ("second-best", "by exact h"),
        ]
        args = []
        for name, proof in examples:
            args += ["--candidate", self.term(name, proof)]
        report = self.invoke(*args)
        self.assertEqual(report["baseline_scores"], {"length": 3, "dependency": 1, "declarativity": 1})
        self.assertEqual([r["status"] for r in report["candidates"]], 5 * ["rejected"] + 3 * ["checked"])
        self.assertIn("sorryAx", report["candidates"][1]["reason"])
        self.assertIn("exactly one proof term", report["candidates"][2]["reason"])
        self.assertIn("header", report["candidates"][3]["reason"])
        self.assertEqual(report["selected_candidate"], str(self.project / "checkpoint"))
        self.assertEqual(report["selected"], 1)
        self.assertEqual(self.output.read_text(), PREFIX + "by exact h" + SUFFIX)
        self.assertEqual(self.input.read_text(), PREFIX + OLD + SUFFIX)

    def test_generate_reads_goal_context(self):
        generator = self.project / "generate.py"
        generator.write_text("import sys\nprompt = sys.stdin.read()\n"
                             "assert all(s in prompt for s in ['<CURRENT>', '<GOAL_STATE>', '⊢ p', 'Atlas.short'])\n"
                             "print('h')\n")
        report = self.invoke("--generate", f'"{sys.executable}" "{generator}"', metric="dependency")
        self.assertTrue(report["improved"], report)
        self.assertEqual((report["baseline"], report["selected"]), (1, 0))
        self.assertEqual(self.output.read_text(), PREFIX + "h" + SUFFIX)

    def test_checkpoint_response_via_chat_completions(self):
        requests = []

        class Handler(BaseHTTPRequestHandler):
            def do_POST(self):
                request = json.loads(self.rfile.read(int(self.headers["Content-Length"])))
                requests.append((self.path, request))
                content = "<ANALYSIS>Use the hypothesis.</ANALYSIS>\n<IMPROVED>\n" + HEADER + "h\n</IMPROVED>"
                reply = {"choices": [{"finish_reason": "stop", "message": {"content": content}}]}
                self.send_response(200)
                self.end_headers()
                self.wfile.write(json.dumps(reply).encode())

            def log_message(self, *args):
                pass

        with HTTPServer(("127.0.0.1", 0), Handler) as server:
            worker = threading.Thread(target=server.serve_forever, daemon=True)
            worker.start()
            try:
                backend = ROOT / "scripts/proof_generator.py"
                url = f"http://127.0.0.1:{server.server_port}/v1/chat/completions"
                report = self.invoke("--generate", f'"{sys.executable}" "{backend}" serve --url {url}')
            finally:
                server.shutdown()
                worker.join()
        self.assertEqual(requests[0][0], "/v1/chat/completions")
        self.assertEqual(requests[0][1]["model"], "riyazahuja/wSFT_length_iter_2")
        self.assertTrue(report["improved"], report)
        self.assertEqual((report["baseline"], report["selected"]), (3, 0))
        self.assertEqual(self.output.read_text(), PREFIX + "h" + SUFFIX)

    def test_repairs_a_failed_generation(self):
        generator = self.project / "repair.py"
        generator.write_text("import sys\nprompt = sys.stdin.read()\n"
                             "if '<DIAGNOSTIC>' in prompt:\n"
                             "    assert '<PREVIOUS>\\nby exact True.intro' in prompt and 'Lean rejected' in prompt\n"
                             "    print('by exact h')\n"
                             "else:\n    print('by exact True.intro')\n")
        report = self.invoke("--generate", f'"{sys.executable}" "{generator}"', "--samples", "2")
        self.assertEqual([r["status"] for r in report["candidates"]], ["rejected", "checked"], report)
        self.assertEqual(report["selected_candidate"], "generation 2")

    def test_declarativity_retains_original(self):
        best = self.term("tie", OLD)
        regression = self.term("regression", "h")
        report = self.invoke("--candidate", regression, "--candidate", best, metric="declarativity")
        self.assertFalse(report["improved"])
        self.assertEqual(report["selected"], 1)
        self.assertEqual(self.output.read_bytes(), self.input.read_bytes())

    def test_invalid_import_reports_the_header_error(self):
        # A standalone file has no Lake setup step to diagnose its imports.
        with tempfile.TemporaryDirectory() as standalone:
            self.input = Path(standalone) / "Invalid-header.lean"
            self.input.write_text("import NoSuchModuleForImProver\ntheorem t : True := True.intro\n")
            result = self.invoke("--candidate", self.term("term", "True.intro"), theorem="t", check=False)
        self.assertNotEqual(result.returncode, 0)
        self.assertIn("NoSuchModuleForImProver", result.stderr)
        self.assertFalse(self.output.exists())

    def test_mutual_command_fails_closed(self):
        self.input.write_text("mutual\n theorem first : True := True.intro\n"
                              " theorem second : True := True.intro\nend\n")
        result = self.invoke("--candidate", self.term("term", "True.intro"), theorem="second", check=False)
        self.assertNotEqual(result.returncode, 0)
        self.assertIn("single theorem or lemma", result.stderr)
        self.assertFalse(self.output.exists())


if __name__ == "__main__":
    unittest.main()
