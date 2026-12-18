"""Verify the small-divisors files, then check proofs in a fresh directory."""
from argparse import ArgumentParser
from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory
from time import monotonic
import os
import re
import shutil
import subprocess
import sys


HERE = Path(__file__).resolve().parent
EXPECTED_PDF = "6f1cb79531e3de873736263688a0ef902b122bdfc601777bad8026cf38228b7c"
MODULES = ("Blocks", "Counting", "Factors", "Boxes", "Exceptions", "PrimePowers")
SOURCES = {"README.md", "main.tex", "estilo.tex", "verify.py", "evidence/checks/examples.py"}
SOURCES.update(f"evidence/lean/{name}.lean" for name in MODULES)
ALLOW = {"propext", "Classical.choice", "Quot.sound"}


def require(ok, message):
    if not ok:
        raise SystemExit(message)


def verify_inputs(pdf):
    expected = {}
    for entry in (HERE / "SHA256SUMS").read_text(encoding="ascii").splitlines():
        digest, name = entry.split("  ", 1)
        require(name in SOURCES and name not in expected, f"Unexpected path {name!r}")
        expected[name] = digest
    require(set(expected) == SOURCES, "Incomplete manifest")
    data = {}
    for name in sorted(SOURCES):
        path = HERE / name
        require(path.resolve() == path and path.is_file(), f"Not a regular input {name}")
        data[name] = path.read_bytes()
        require(sha256(data[name]).hexdigest() == expected[name], f"SHA-256 mismatch {name}")
    print("PASS SHA-256 for", len(data), "listed inputs.")
    if pdf is not None:
        digest = sha256(pdf.read_bytes()).hexdigest()
        require(digest == EXPECTED_PDF, "PDF mismatch")
        print("PASS manuscript SHA-256", digest)
    else:
        print("NOT CHECKED PDF identity. Supply --pdf separately to check.")
    return data


def execute(command, home, env):
    start = monotonic()
    p = subprocess.run(command, cwd=home, stdout=subprocess.PIPE,
                       stderr=subprocess.STDOUT, text=True, encoding="utf-8", env=env)
    print(p.stdout, end="")
    print("exit", p.returncode, "seconds", round(monotonic() - start, 3), flush=True)
    require(p.returncode == 0, f"Command failed on {command[-1]}")
    return p.stdout


def check_lean(lean, inputs, work, env):
    engine = shutil.which(lean)
    require(engine, "Lean not found. Use an installed Lean 4.8.0 binary.")
    engine = str(Path(engine).absolute())
    version = execute([engine, "--version"], work, env)
    require("version 4.8.0," in version, "Use Lean 4.8.0 for this replay.")
    seen = 0
    for module in MODULES:
        source = inputs[f"evidence/lean/{module}.lean"].decode("utf-8")
        require(not re.search(r"\b(sorry|admit|axiom|unsafe|native_decide)\b", source),
                f"Manual inspection required for {module}")
        reports = re.findall(r"^#print axioms (\w+)$", source, re.M)
        require(reports, f"No listed checkpoints in {module}")
        (work / f"{module}.lean").write_text(source, encoding="utf-8")
        print("Checking", module, "from source", flush=True)
        text = execute([engine, "--trust=0", "-j1", "-o", f"{module}.olean",
                        f"{module}.lean"], work, env)
        require("warning:" not in text and "error:" not in text, f"Diagnostic in {module}")
        rows = re.findall(r"^'Blocks\.(\w+)' depends on axioms: \[([^\]]*)\]$", text, re.M)
        require([name for name, _ in rows] == reports, f"Unexpected axiom output in {module}")
        for name, names in rows:
            require(set(names.split(", ")) <= ALLOW, f"Unexpected axiom for {name}")
        seen += len(reports)
    print("PASS", len(MODULES), "Lean modules and", seen, "named axiom checks.")


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--pdf", type=Path, help="path to small-divisors-v1.pdf")
    parser.add_argument("--lean", default="lean", help="installed Lean 4.8.0 executable")
    parser.add_argument("--examples-only", action="store_true", help="omit all formal checking")
    options = parser.parse_args()
    require(sys.version_info >= (3, 9), "Python 3.9 or later required")
    print("Python", sys.version.split()[0])
    data = verify_inputs(options.pdf)
    with TemporaryDirectory(prefix="small-divisors-") as directory:
        work = Path(directory).resolve()
        env = dict(os.environ)
        for key in list(env):
            if key.startswith(("LEAN_", "PYTHON")):
                del env[key]
        env.update(LEAN_PATH=str(work), TMPDIR=str(work), PYTHONDONTWRITEBYTECODE="1")
        (work / "examples.py").write_bytes(data["evidence/checks/examples.py"])
        execute([sys.executable, "-IBS", "examples.py"], work, env)
        if options.examples_only:
            print("NOT CHECKED Lean proofs. Only the examples were requested.")
        else:
            check_lean(options.lean, data, work, env)
    print("No analytic limits or priority claims have been machine-verified.")


if __name__ == "__main__":
    main()
