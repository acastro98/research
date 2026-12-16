"""Compare synthetic calculations in memory. Run without -O."""
import hashlib
import json
from pathlib import Path
import sys
import adversary
import checks
import diagnostics
import continuous_repair
import joint_obstruction
import paper_cases
import prefix
import reserve


def main():
    if not __debug__ or sys.version_info < (3, 9):
        raise SystemExit("Use Python >= 3.9 without -O")
    tests = dict(examples=checks.examples, paper_cases=paper_cases.evaluate,
                 adversary=adversary.run, prefix=prefix.test,
                 mixtures=checks.random_mixtures, reserve_test=reserve.finite,
                 local=checks.local, three=diagnostics.complete)
    keys = sys.argv[1:]
    full = keys == ["all"]
    if full or keys == ["short"]:
        print("Examples", json.dumps(diagnostics.examples(),sort_keys=True), flush=True)
    if full:
        keys = list(tests)
    if keys == ["short"]:
        keys = list(tests)[:4]
    if not keys or any(key not in tests for key in keys):
        raise SystemExit("Choose short, all, or names from " + " ".join(tests))
    for key in keys:
        result = json.loads(json.dumps(tests[key](), default=str, sort_keys=True))
        expected = json.loads((Path("expected")/(key+".json")).read_text(encoding="utf-8"))
        if result != expected:
            print("DIFFERENCE", key, json.dumps(result, sort_keys=True), flush=True)
            raise SystemExit(1)
        canonical = json.dumps(result, sort_keys=True, separators=(",", ":")).encode()
        print("PASS", key, hashlib.sha256(canonical).hexdigest(), flush=True)


    if full:
        continuous_repair.run()
        joint_obstruction.main()
        print("PASS all", flush=True)


if __name__ == "__main__":
    main()
