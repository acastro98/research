"""Recheck selected first-row representatives with and without cached unions."""
from pathlib import Path
from hashlib import sha256
from tempfile import TemporaryDirectory
import subprocess,os,shlex
if not __debug__:raise RuntimeError('omit -O')
V=Path(__file__).resolve().parents[1]
src=V/'scripts/nocap.cpp'
samples=((1,0),(13,358),(14,1127))
def main():
    (V/'ensayos').mkdir(exist_ok=True)
    with TemporaryDirectory(dir=V/'ensayos') as tmp:
        T=Path(tmp)
        C=shlex.split(os.environ.get('CXX','c++'))
        flags=['-std=c++17','-O3','-Wall','-Wextra','-pedantic']
        print('nocap.cpp SHA256',sha256(src.read_bytes()).hexdigest())
        outputs={}
        for name,extra in (('default',[]),('direct',['-DDIRECT']),('cross',['-DCHECK_CACHE'])):
            exe=T/name
            subprocess.run(C+flags+extra+[str(src),'-o',str(exe)],cwd=T,check=True)
            for i,j in samples:
                cmd=[str(exe),str(i),'10000',str(j)]
                p=subprocess.run(cmd,cwd=T,check=True,stdout=subprocess.PIPE,stderr=subprocess.PIPE)
                assert p.stdout==outputs.setdefault((i,j),p.stdout)
                count=next(t for t in p.stdout.decode().splitlines() if t.startswith('3 ')).split()
                print(name,*cmd[1:],'normalized at 3',count[1],'stdout SHA256',sha256(p.stdout).hexdigest())
        print('PASS three samples only. Cached, direct and instrumented outputs are identical.')
if __name__=='__main__':main()

