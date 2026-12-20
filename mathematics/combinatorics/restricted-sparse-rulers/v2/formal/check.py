"""Fresh, serial Lean build. No package manager, network, generator or numerical oracle.
Usage: python3 -IBS check.py MATHLIB_ROOT NEW_OUTPUT (with Lean 4.8.0 on PATH).
"""
import argparse,sys,hashlib,subprocess,re,shutil,time,os
from pathlib import Path
from collections import Counter
ROOT=Path(__file__).resolve().parent
SRC=ROOT/'src'
DENY=r'\b(sorry|sorryAx|admit|axiom|unsafe|native_decide|run_tac|elab|opaque|extern|implemented_by|ofReduceBool|ofReduceNat|admitAx|partial|set_option\s+debug\.\w+)\b'
ALLOWED={'propext','Quot.sound','Classical.choice'}
def need(cond,*why):
    if not cond: raise AssertionError(*why)
def digest(p):
    return hashlib.sha256(Path(p).read_bytes()).hexdigest()
def scan():
    order=[];imports=set();jobs={};dep={};seen=set()
    for f in SRC.glob('*.lean'):
        mod=f.stem
        s=f.read_text()
        text=re.sub('/-.*?-/','',s,flags=re.S)
        text=re.sub(r'--[^\n]*','',text)
        need('/-' not in text and '-/' not in text and re.search(DENY,text) is None,'code lint',mod)
        imp=re.findall(r'^import (.+)$',text,re.M)
        need(all(re.fullmatch(r'[A-Za-z0-9_.]+',k) for k in imp),'imports',mod)
        need(len(imp)==len(re.findall(r'\bimport\b',text)),mod)
        dep[mod]=[k for k in imp if not k.startswith('Mathlib.')]
        imports.update(set(imp)-set(dep[mod]))
        jobs[mod]=re.findall(r'^#print axioms ([\w.]+)$',text,re.M)
        need(jobs[mod] or mod=='Layout','no report',mod)
    def visit(m):
        if m in order:return
        need(m in dep and m not in seen,'dependency',m)
        seen.add(m)
        for k in dep[m]:visit(k)
        order.append(m)
    visit('Conclusion')
    need(set(order)==set(dep),'unreachable',set(dep)-set(order))
    return order,sorted(imports),jobs
def main():
    p=argparse.ArgumentParser()
    p.add_argument('mathlib',type=Path)
    p.add_argument('out',type=Path)
    p.add_argument('--audit-only',action='store_true')
    args=p.parse_args()
    M=args.mathlib.resolve(); out=args.out.resolve()
    order,imports,jobs=scan()
    need((M/'lean-toolchain').read_text().strip()=='leanprover/lean4:v4.8.0','toolchain')
    need(digest(M/'lake-manifest.json')=='645ef136c11ffe9cabdaec95f40b79eb0bfed6654506af3717ce649011812813','Mathlib package manifest')
    libs=[M/'.lake/build/lib']+sorted((M/'.lake/packages').glob('*/.lake/build/lib'))
    for mod in imports:
        file=libs[0]/(mod.replace('.','/')+'.olean')
        need(file.exists(),'missing Mathlib import',mod)
        print('IMPORT',mod,digest(file))
    print('Local modules',len(order),'direct Mathlib imports',len(imports),flush=True)
    env=dict(os.environ,LEAN_NUM_THREADS='1',LEAN_PATH=os.pathsep.join(map(str,[out]+libs)))
    env.pop('LEAN_SRC_PATH',None)
    exe=shutil.which('lean')
    need(exe,'Lean not available')
    version=subprocess.check_output([exe,'--version'],cwd=ROOT,env=env,text=True).strip()
    print('LEAN',version,digest(exe),flush=True)
    need('version 4.8.0,' in version,version)
    if not args.audit_only:
        out.mkdir(parents=True,exist_ok=False)
    seen={};counts=Counter();total=0
    for m in order:
        f=SRC/(m+'.lean');src=out/f.name; log=out/(m+'.log')
        start=time.monotonic()
        if not args.audit_only:
            shutil.copyfile(f,src)
            with log.open('xb') as fh:
                subprocess.run([exe,'-j1','-o',m+'.olean',src.name],cwd=out,env=env,
                    stdout=fh,stderr=subprocess.STDOUT,check=True)
        need(src.read_bytes()==f.read_bytes() and (out/(m+'.olean')).stat().st_size>0,m)
        txt=log.read_text()
        need(not re.search(r'error:|warning:|sorryAx|ofReduceBool|admitAx',txt),m,'diagnostic')
        reports=re.findall(r"^'([^']+)' depends on axioms: \[([^\]]*)\]$",txt,re.M)
        need(len(reports)==txt.count('depends on axioms:'),m)
        for name,(actual,aa) in zip(jobs[m],reports,strict=True):
            ax=set(aa.split(', '))
            need(name==actual and ax<=ALLOWED and seen.get(name,ax)==ax,m,name,actual,ax)
            if name not in seen:counts.update(ax)
            seen[name]=ax;total+=1
        print('MODULE',m,digest(src),len(reports),round(time.monotonic()-start,3),flush=True)
    must='''ER01.exact_restriction ER01.exact_minimum ER01.short_ruler ER01.travel_bound
        ER01.diskRoot ER01.bend_deriv ER01.binomial_error ER01.square_bound ER01.modeError
        ER01.score_le ER01.fourierObstruction ER01.reflect_separator ER01.Cert.combined_cap
        ER01.Cert.recover_products ER01.Cert.mark_sound ER01.Cert.cap_of_grid
        ER01.Asym.limit_feasible ER01.Asym.uniform_square ER01.Cert.signs_complete
        ER01.Cert.words_from_leaves ER01.Cert.projected_of_cover ER01.Cert.certificate_finite
        ER01.Cert.certificate_uniform ER01.Cert.certificate_continuous ER01.Cert.certificate_limit'''.split()
    need(set(must)<=set(seen),'required reports',set(must)-set(seen))
    print('REPORTS',total,'unique',len(seen),dict(counts))
    print('PASS conditional on ER01.Cert.Certificate. The numerical verification is external.')
if __name__=='__main__':main()
