"""Second implementations and examples. Run at packet root with python3 -B audit/run.py."""
import ast, itertools, os, re, subprocess, sys, tempfile
from pathlib import Path
if not __debug__:
    raise RuntimeError("Python assertions must be enabled")
src = Path(__file__).resolve().parent
def run_cpp(t,folder):
    cmd=[os.environ.get("CXX","c++"),"-O3","-std=c++17","-Wall","-Wextra","-UNDEBUG",str(src/(t+".cpp")),"-o",t]
    env=dict(os.environ,TMPDIR=str(folder),LC_ALL="C")
    subprocess.run(cmd,check=True,cwd=folder,env=env)
    return subprocess.check_output([str(folder/t)],text=True,cwd=folder,env=env).splitlines()
def run_py(name):
    return subprocess.check_output([sys.executable,"-B",str(src/name)],text=True).splitlines()
def numbers(s):
    return tuple(map(int,re.findall(r'\d+',s)))
def main(folder):
    # Generate with separate code before comparing against the first program's log.
    words = run_cpp('scan13',folder)
    patterns = run_py('fixed17.py')
    phase = run_cpp('phase',folder)
    for f in ('offset.py','example.py'):
        print(*run_py(f),sep='\n')
    log = (src.parent/'check'/'small.log').read_text().splitlines()
    a = [numbers(s)[:7] for s in words if s.startswith('pass ')]
    b = [(int(s[0]),*map(int,s.split()[1:7])) for s in log if re.match(r"[012]\.\d+ ",s)]
    assert len(set(a))==len(a)==len(b)==46 and sorted(a)==sorted(b)
    c = [numbers(s) for s in words if s.startswith("summary ")]
    d = [numbers(s)[1:] for s in log if s.startswith("13 k ")]
    assert c==d and len(c)==3
    print("scan13",c,"all keys identical")
    observed={}
    allowed=[(6,11,6),(7,10,7),(10,7,10),(11,6,11)]
    for s in patterns[1:]:
        f,g,de,means,movers,noeq,ct,v=s.split(maxsplit=7)
        values=ast.literal_eval(v)
        assert len(values)==int(ct)==len(set(values))
        if f==g!='-':
            assert len(values)==12
        else:
            assert sorted(values)==allowed
        observed[f,g]=(int(de),int(means),int(ct))
    assert set(observed)==set(itertools.product('-ABC',repeat=2)) and len(patterns)==17
    for (f,g),value in observed.items():
        labels=[x for x in (f,g) if x!='-']
        kind=tuple('-' if x=='-' else 'AB'[labels.index(x)] for x in (f,g))
        assert observed[kind]==value
    for s in log:
        if s.startswith("17 fixed"):
            h=s.split()
            assert observed[('-' if h[2]=='-1' else 'A'),('-' if h[3]=='-1' else 'AB'[int(h[3])])]==tuple(map(int,[h[5],h[7],h[9]]))
    print("fixed17, all 16 patterns checked")
    assert len(phase)==2
    for line in phase:
        row,*values=line.split()
        cells=next(s.split() for s in log if s.split()[0]==row)
        assert cells[7]=='paired'
        expected = [cells[9].split('/')[-1],cells[11].split('/')[-1],cells[15],cells[17],cells[19],cells[21]]
        assert values==expected and int(values[2])==169*int(cells[13])
        print("placements",line)
    assert {s.split()[0] for s in phase}=={'1.22','1.26'}
    print("Additional checks passed")
with tempfile.TemporaryDirectory(prefix='auditing-',dir=Path.cwd()) as temp:
    main(Path(temp).resolve())
