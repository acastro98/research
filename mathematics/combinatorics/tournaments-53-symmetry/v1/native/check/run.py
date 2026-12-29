"""Rebuild the three finite checks with Python >=3.9 and C++17. No network or data inputs."""
import argparse, difflib, hashlib, os, shutil, subprocess, tempfile
from pathlib import Path
src = Path(__file__).resolve().parent
def check_integrity():
    entries = {}
    for line in (src / "SHA256SUMS").read_text().splitlines():
        h, name = line.split()
        if Path(name).name != name or name in entries:
            raise ValueError("Invalid manifest entry")
        entries[name] = h
    names = {p.name for p in src.iterdir() if p.suffix in (".cpp",".hpp",".py",".log")}
    if entries.keys() != names:
        raise ValueError("Incomplete manifest")
    for name,h in entries.items():
        if hashlib.sha256((src/name).read_bytes()).hexdigest() != h:
            raise ValueError("Changed file "+name)
def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--sanitize",action="store_true",help="also check for undefined behaviour")
    opt = parser.parse_args()
    check_integrity()
    compiler = os.environ.get("CXX","c++")
    flags = ["-std=c++17","-O3","-Wall","-Wextra","-UNDEBUG"]
    if opt.sanitize:
        flags.extend(["-fsanitize=undefined","-fno-sanitize-recover=all"])
    # The source copy and all generated files stay inside this working directory.
    with tempfile.TemporaryDirectory(prefix="replay-",dir=Path.cwd()) as temp:
        job = Path(temp)
        for f in src.iterdir():
            if f.suffix in (".cpp",".hpp"):
                shutil.copyfile(f,job/f.name)
        env = dict(os.environ,TMPDIR=temp,LC_ALL="C")
        for task in ("small","seventeen","cyclic"):
            subprocess.run([compiler,*flags,task+".cpp","-o",task],check=True,cwd=job,env=env)
            actual = subprocess.check_output([str(job/task)],cwd=job,env=env)
            expected = (src/(task+".log")).read_bytes()
            if actual != expected:
                print("".join(difflib.unified_diff(expected.decode().splitlines(True),actual.decode().splitlines(True))))
                raise RuntimeError("Output mismatch in "+task)
            print(task,"PASS",hashlib.sha256(actual).hexdigest(),flush=True)
    check_integrity()
    print("All computations and byte comparisons passed.")
if __name__=="__main__":
    main()
