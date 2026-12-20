"""Verify the supporting lemmas against the clean core, Lean 4.8.0, single thread."""
from pathlib import Path
import hashlib,sys,subprocess,re,shutil,os,time
def require(cond,*messages):
    if not cond: raise AssertionError(*messages)
def digest(f):
    return hashlib.sha256(f.read_bytes()).hexdigest()
here=Path(__file__).resolve().parent
src=here/'src'
core=here.parent
M,lib,out=[Path(x).resolve() for x in sys.argv[1:]]
require((M/'lean-toolchain').read_text().strip()=='leanprover/lean4:v4.8.0')
require(digest(M/'lake-manifest.json')=='645ef136c11ffe9cabdaec95f40b79eb0bfed6654506af3717ce649011812813')
subprocess.run([sys.executable,'-IBS',str(core/'check.py'),str(M),str(lib),'--audit-only'],
               check=True,stdout=subprocess.DEVNULL)
require({f.stem for f in lib.glob('*.olean')}=={f.stem for f in (core/'src').glob('*.lean')})
order=['LagTable','Packed','ControlHull','ExpControl','PackedSupport']
require(set(order)=={f.stem for f in src.glob('*.lean')})
require(not set(order).intersection(f.stem for f in lib.glob('*.olean')))
out.mkdir(exist_ok=False)
dirs=[out,lib,M/'.lake/build/lib']+sorted((M/'.lake/packages').glob('*/.lake/build/lib'))
env=dict(os.environ,LEAN_NUM_THREADS='1',LEAN_PATH=os.pathsep.join(map(str,dirs)))
env.pop('LEAN_SRC_PATH',None)
lean=Path(shutil.which('lean'))
print('Lean',subprocess.check_output([lean,'--version'],cwd=out,env=env,text=True).strip(),digest(lean),flush=True)
required=set(['ER01.Cert.Table.restore','ER01.Cert.Table.restore_strict','ER01.Packed.bias_total',
    'ER01.Packed.packed_positive','ER01.Bernstein.exact_poly','ER01.Bernstein.last_bound',
    'ER01.Bernstein.uniform_error','ER01.Bernstein.allocate','ER01.Bernstein.joint',
    'ER01.Cell.remainder','ER01.Cell.integer_exp','ER01.Cert.Table.packed_support',
    'ER01.Cert.Table.conditional_support'])
passed=set()
for k in order:
    f=src/(k+'.lean')
    s=re.sub(r'/-.*?-/','',f.read_text(),flags=re.S)
    bad=r'\b(sorry|sorryAx|admit|admitAx|unsafe|axiom|partial|opaque|native_decide|run_tac|elab|extern|set_option|implemented_by|ofReduceBool|ofReduceNat)\b'
    require(not re.search(bad,s) and not re.search(r'/-|-/|--',s),k)
    deps=re.findall(r'^import ([A-Za-z]+)$',s,re.M)
    require(len(deps)==len(re.findall(r'\bimport\b',s)),k)
    require(deps and all((lib/(j+'.olean')).exists() or (out/(j+'.olean')).exists() for j in deps),k)
    dst=out/f.name
    shutil.copyfile(f,dst)
    log=out/(k+'.log')
    t=time.monotonic()
    with log.open('xb') as fd:
        subprocess.run([lean,'-j1','-o',k+'.olean',dst.name],env=env,cwd=out,check=True,stdout=fd,stderr=subprocess.STDOUT)
    require(dst.read_bytes()==f.read_bytes() and (out/(k+'.olean')).stat().st_size>0,k)
    declarations=re.findall(r'^#print axioms ([\w.]+)$',s,re.M)
    reports=log.read_text().splitlines()
    for wanted,line in zip(declarations,reports,strict=True):
        m=re.fullmatch(r"'([^']+)' depends on axioms: \[([^\]]*)\]",line)
        require(m and m[1]==wanted and wanted not in passed,k,wanted,line)
        require(set(m[2].split(', '))<={'Classical.choice','Quot.sound','propext'},m[2])
        passed.add(wanted)
    print(k,digest(f),len(declarations),round(time.monotonic()-t,3),flush=True)
require(passed==required,required-passed,passed-required)
print('PASS supporting implications',len(order),'modules',len(passed),'distinct reports')
print('These are lemmas about general inputs. The program and its numerical inputs are external.')
