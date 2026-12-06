#!/usr/bin/env python3
"""Report targeted review hints drawn from original Lean tactic syntax."""

import argparse
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent


def hints(source):
    lean = shutil.which(os.getenv("LEAN", "lean"))
    if lean is None:
        raise ValueError("Lean executable not found")
    env = {**os.environ, "PATH": str(Path(lean).parent) + os.pathsep + os.environ["PATH"]}
    with tempfile.TemporaryDirectory() as tmp:
        output = Path(tmp) / "hints.json"
        run = subprocess.run([lean, "--run", HERE / "ProofReview.lean", source.resolve(), output],
                             env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
        if run.returncode:
            raise ValueError(run.stdout.strip() or "Lean could not inspect the source")
        return json.loads(output.read_text())


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("source", type=Path)
    args = parser.parse_args()
    try:
        print(json.dumps(hints(args.source)))
    except (OSError, ValueError) as err:
        parser.exit(1, f"review: {err}\n")
