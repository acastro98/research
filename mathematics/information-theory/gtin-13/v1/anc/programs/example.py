"""G01 v01. Synthetic decimal strings only. Python 3, no installation needed."""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'base/clean10/src'))
from gtin import tag, valid, recover, completions
if not __debug__:raise RuntimeError('omit -O')

def main():
    before='1231232123123'
    lost='123123123123'
    added='12312392123123'
    assert valid(before)
    stored=tag(before)
    print('Original',before,'stored tag',stored)
    # Compute the worked line of the paper without calling the tag routine.
    order='0561278349'
    digits=[order.index(d) for d in before]
    desc=[i for i in range(1,13) if digits[i-1]>digits[i]]
    costs=[2,1]*6+[2]
    prefix=[sum(costs[:i]) for i in desc]
    subtotal=sum((int(x)%5)*h for x,h in zip(before,costs))
    assert desc==[3,6,7,10] and prefix==[5,9,11,15] and subtotal==40
    assert subtotal%5==0 and (sum(prefix)-subtotal//5)%20==stored
    print('Descents',desc,'prefix costs',prefix,'residue cost',subtotal)
    print('Unreduced score',sum(prefix)-subtotal//5,'modulo 20 gives',stored)
    print('One digit lost',lost)
    print('Gap  digit  original       tag')
    candidates=completions(lost)
    assert len(set(candidates))==13 and stored==12
    for gap,x in enumerate(candidates):
        assert valid(x) and x[:gap]+x[gap+1:]==lost
        print(f'{gap+1:3}  {x[gap]:>5}  {x}  {tag(x):2}' + (' *' if tag(x)==stored else ''))
    for message in (lost,added):
        original=recover(message,stored)
        assert original==before
        print('Received',message,'->',original)
    # A wrong but well-formed tag can select a different valid original.
    other=recover(lost,13)
    assert other==candidates[7] and other!=before
    print('Negative control, wrong tag 13 ->',other)
    print('PASS. Under the single-edit promise, the tag must be reliable.')

if __name__=='__main__':main()
