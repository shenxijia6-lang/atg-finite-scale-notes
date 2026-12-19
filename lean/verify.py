"""Build the project, audit the selected declarations and replay the import closure."""
from pathlib import Path
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parent
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def check_reports(source, output):
    names = re.findall(r"^#check (\S+)$", source, re.M)
    requests = re.findall(r"^#print axioms (\S+)$", source, re.M)
    if names != requests or len(names) != 144 or len(set(names)) != 144:
        raise ValueError("Expected 144 distinct, paired declaration checks")
    reports = re.findall(r"^'([^']+)' depends on axioms: \[([^\]]*)\]$", output, re.M)
    if [name for name, _ in reports] != names:
        raise ValueError("Missing, unexpected or out-of-order axiom report")
    for name, raw in reports:
        extra = set(raw.split(", ")) - ALLOWED
        if extra:
            raise ValueError(f"{name} has unexpected axioms {sorted(extra)}")
    print(f"Passed the axiom check for {len(names)} declarations.", flush=True)


def main():
    subprocess.run(["lake", "build"], cwd=ROOT, check=True)
    run = subprocess.run(
        ["lake", "env", "lean", "-DwarningAsError=true", "Check.lean"],
        cwd=ROOT, stdout=subprocess.PIPE, encoding="utf-8"
    )
    if run.returncode:
        sys.stderr.write(run.stdout)
        run.check_returncode()
    check_reports((ROOT / "Check.lean").read_text(encoding="utf-8"), run.stdout)
    subprocess.run(
        ["lake", "env", "leanchecker", "--fresh", "-v", "FiniteWire"],
        cwd=ROOT, check=True
    )
    print("Fresh kernel replay passed.")


if __name__ == "__main__":
    main()
