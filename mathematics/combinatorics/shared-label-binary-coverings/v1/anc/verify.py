"""Reader checks for Binary coverings with a one-dimensional label kernel.

Run python3 -I -B anc/verify.py from the source directory. Use --quick to
check the inputs and the two rows without the finite enumeration. Use
--proof to print the elementary blocking argument after verification.
Python 3.9 or later, standard library only. No network or data downloads.
"""
import argparse
from hashlib import sha256
import json
from pathlib import Path
import subprocess
import sys

CONFIG = "97f285101e3470c448f13eed7e116a2f8f7a78ff0d7279b65a04037b0a8eb07f"
ROOT = Path(__file__).resolve().parents[1]


def require(condition, message):
    if not condition:
        raise SystemExit(message)


def read_checked(name, digest):
    path = ROOT / name
    require(path.is_file() and not path.is_symlink(), "Missing or linked file: " + name)
    data = path.read_bytes()
    require(sha256(data).hexdigest() == digest, "SHA-256 mismatch: " + name)
    return data


def render_proof(record):
    sections = ["# " + record["title"], "\n".join(record["statement"])]
    for step in record["steps"]:
        sections.append("**" + step["heading"] + ".** " + "\n".join(step["lines"]))
    proof = ("\n\n".join(sections) + "\n").encode("utf-8")
    require(sha256(proof).hexdigest() == record["sha256_utf8_markdown"],
            "The rendered blocking argument has changed.")
    return proof


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--quick", action="store_true", help="skip the finite enumeration")
    parser.add_argument("--proof", action="store_true", help="print only the proof on success")
    args = parser.parse_args()
    require(__debug__, "Run with assertions enabled")
    require(sys.version_info >= (3, 9), "Python 3.9 or later required")
    config = json.loads(read_checked("anc/verification.json", CONFIG))
    inputs = {n: read_checked(n, h) for n, h in config["sha256"].items()}
    proof = render_proof(config["blocking_estimate"])
    expected = inputs["anc/expected.log"]
    lines = expected.decode("utf-8").splitlines()
    require(len(lines) == config["checks"]["output_lines"], "Unexpected log length")
    for row in config["checks"]["table"]:
        m = row["dimension"]
        words = min(2**i + 2**(m+1-i) - 2 for i in range(1, m+1))
        blocks = 8*(2**m - 1) + 6*words
        require((words, blocks) == (row["words_per_omission"], row["blocks"]),
                "Table arithmetic failed")
        require(f"m, T, B: {m} {words} {blocks}" in lines, "Row missing from the log")
    if not args.quick:
        out = subprocess.check_output([sys.executable, "-I", "-B", "anc/check.py"], cwd=ROOT)
        require(out.replace(b"\r\n", b"\n") == expected, "Finite output differs from anc/expected.log")
    if args.proof:
        sys.stdout.buffer.write(proof)
    else:
        print("OK. Input hashes, proof text and both table rows match.")
        if not args.quick:
            print(f"OK. All {len(lines)} output lines match anc/expected.log.")


if __name__ == "__main__":
    main()
