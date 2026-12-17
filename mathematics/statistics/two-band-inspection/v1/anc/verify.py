"""Run from the unmodified source tree with python3 -E -B anc/verify.py.

Read index.json first. The local SHA-256 inventory catches accidental edits.
A digest supplied with the files is not an external proof of authenticity.
All worker paths below are fixed by this script.
"""
from hashlib import sha256
import json
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
WORKERS = ("finite.py", "limits.py", "challenges.py", "independent.py",
           "check_blocks.py", "figure.py")
FILES = {"main.tex", "estilo.tex", "contrast.tex", "anc/reference.log",
         "anc/verify.py"} | {"anc/" + n for n in WORKERS}


def check_files():
    inventory = json.loads((HERE / "index.json").read_text(encoding="utf-8"))
    rows = inventory["sha256"]
    if set(rows) != FILES:
        raise SystemExit("FAIL inventory membership")
    for name in sorted(FILES):
        path = ROOT / name
        if not path.is_file() or path.is_symlink() or sha256(path.read_bytes()).hexdigest() != rows[name]:
            raise SystemExit("FAIL integrity " + name)


def main():
    if not __debug__ or sys.version_info < (3, 11):
        raise SystemExit("Use Python 3.11+ with assertions enabled, without -O")
    if len(sys.argv) != 1:
        raise SystemExit(__doc__)
    check_files()
    transcript = []
    for name in WORKERS:
        print("Checking", name, flush=True)
        proc = subprocess.run([sys.executable, "-E", "-B", "-S", str(HERE / name)],
                              cwd=ROOT, check=True, stdout=subprocess.PIPE,
                              text=True, encoding="utf-8")
        transcript.append("[" + name + "]\n" + proc.stdout)
        print(proc.stdout, end="")
    reference = (HERE / "reference.log").read_text(encoding="utf-8")
    if "".join(transcript) != reference:
        raise SystemExit("Output differs from reference.log. Inspect displayed digits and checks.")
    check_files()
    print("PASS all checks")


if __name__ == "__main__":
    main()
