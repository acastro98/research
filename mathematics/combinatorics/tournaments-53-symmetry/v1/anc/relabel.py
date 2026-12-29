"""Change representatives and permute rows. Run from the packet root."""
import os, re, subprocess, tempfile
from pathlib import Path
src = Path(__file__).resolve().parent / 'check'
def require(ok, label):
    if not ok:
        raise RuntimeError(label)
def replace_once(data, before, after):
    require(data.count(before) == 1, before)
    return data.replace(before,after)
def normalize(lines):
    # Reuse of a single scan may attach its full counts to a different word.
    summary, labels, scans, whole = [], {}, {}, []
    for line in lines:
        if not re.match(r"[012]\.\d+ ",line):
            summary.append(line)
            continue
        label,*details=line.split()
        k = int(label[0])
        key = (k, *map(int,details[:6]))
        require(key not in labels, "duplicate key")
        test=details[6:]
        if test[0]=="single":
            shape=test[2]
            if test[3]!="reused":
                require(shape not in scans,"repeated scan")
                scans[shape]=test[3:]
            test=test[:3]
        labels[key]=test
        whole.append(key)
    require(len(labels)==46 and len(scans)==3,"coverage")
    return (summary,labels,scans),whole
with tempfile.TemporaryDirectory(prefix="relabel-",dir=Path.cwd()) as temp:
    root=Path(temp)
    for f in src.iterdir():
        if f.suffix not in ('.hpp','.cpp'):
            continue
        data=f.read_text()
        if f.name=='blocks.hpp':
            # sum(-complement X) = sum(X). Handles both directions of a join.
            data=replace_once(data,'if(sum%13==0)','if(sum%13==(n==0||n==13?0:1))')
        if f.name=='quotient.hpp':
            data=replace_once(data,'for(int d=0;d<=13;d++)\n    for(int c=0;c<=13;c++)',
                              'for(int c=0;c<=13;c++)\n    for(int d=0;d<=13;d++)')
            data=replace_once(data,'return out;', 'return vector<Model>(out.rbegin(),out.rend());')
        if f.name=='seventeen.cpp':
            data=replace_once(data,'rotate17(m,i)<m','rotate17(m,i)>m')
        (root/f.name).write_text(data)
    for name in ('small','seventeen'):
        env=dict(os.environ,TMPDIR=temp,LC_ALL='C')
        subprocess.run([os.environ.get('CXX','c++'),'-O3','-std=c++17','-Wall','-Wextra','-UNDEBUG',
                        name+'.cpp','-o',name],cwd=root,env=env,check=True)
        changed=subprocess.check_output([str(root/name)],cwd=root,env=env,text=True).splitlines()
        original=(src/(name+'.log')).read_text().splitlines()
        if name=='small':
            a,old=normalize(original)
            b,new=normalize(changed)
            require(a==b and old!=new,'different counts or ineffective test')
            print("13 sum-one representatives. Same counts on 46 keys and 3 cached shapes.")
            print("Keys at a new position",sum(u!=v for u,v in zip(old,new)))
        else:
            strip=lambda lines: [line for line in lines if not line.startswith("witness ")]
            require(strip(changed)==strip(original),"changed distribution")
            print("17 greatest rotations. Both full count lines agree.")
