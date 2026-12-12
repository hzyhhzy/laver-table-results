"""The minimality question concerns pattern order. This is only an
obstruction to a proof strategy, not a smaller exponential example."""
from prepare import *
from math import comb
from unbounded import gaplist

word='0,3,0,3,1^2,2,0^5,2,1,2,0,1^60,2,0^26,1^6,2,0^3,1^57,2,1^2'
ds='0^60,3,0^6,26,0^57,7,0^2'
def h(n):
    if n<2:return 61+n
    return 61+33*(n-1)+16*comb(n,2)+3*comb(n,3)
def main():
    p=replay(word)
    ref=target('E')
    assert m.compare_patterns(p,ref)==-1 and m.compare_patterns(p,target('C'))==1
    z,w=gain(ds,prefix(m,ref,26))
    assert independent.convert(z)==independent.convert(p)
    assert size(p)==62 and check(p)['J']==0
    assert prune(p)==({27:{27:1,6:1},6:{6:1}},{27:4,6:1},{6:4,27:3})
    diff=next(i for i in range(1,28) if not eqrow(p,ref,i))
    print('first difference',diff,m._row_key(p,diff),m._row_key(ref,diff))
    print('matrix',prune(p),'ops',len(unpack(word)))
    print([(y,J) for y,J in gaplist(data(p),62) if len(J)>1])
    sz=[size(step(p,n)) for n in range(11)]
    assert sz==[h(n) for n in range(11)]
    print('verified heights',sz)
    print('longest actual traceback',independent.longest)
    assert (root/'back62.txt').read_text(encoding='utf-8').strip()==p.to_string()
if __name__=='__main__':main()
