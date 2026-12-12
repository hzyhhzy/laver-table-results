"""Finite tests of the strengthened cubic lower bound. All the step counters in
the written proof are unbounded. This program only checks examples."""
from prepare import *
import ranks as old
from random import Random

def eligible(t):
    q,L,d,H,e,a,B,p,seal=(t[x] for x in
         ('q','L','d','H','e','a','g','p','seal'))
    good=set()
    for z in range(1,len(q)):
        if B[z]!=4:continue
        b=q[z]
        if not (B[b]==5 and d[b]==2 and L[b]==3 and not seal[b]):continue
        c=q[b]
        if any(q[v]==b and v not in good for v in range(b+1,z)):continue
        for r in range(z+1,len(q)):
            if q[r]<z:break
            if a[r]>=z:continue
            if not (B[r]==3 and d[r]+1==L[r] and e[r]<=c and H[r]>=z):break
        else:
            good.add(z)
            continue
        if q[r]<z:good.add(z)
    return good

def trial(p,bound,debug=False):
    return old.ranks(p,bound,debug,special_leaves=eligible)

def audit(total=400,seed=126):
    rng=Random(seed)
    t=target("C")
    n=0
    for j in range(total):
        i=rng.randint(7,11)
        p=prefix(m,t,i)
        path=[]
        for k in range(60):
            n+=1
            if trial(p,1) is None:
                print("counterexample",i,rle(path),size(p));show(p)
                trial(p,1,True)
                raise ValueError("violated")
            if p.is_succ() or size(p)>140:break
            if k and rng.randrange(4)==0:
                size_before=size(p)
                d=rng.randint(1,size_before-1)
                p=prefix(m,p,d);path.extend([0]*(size_before-d))
            else:
                d=0 if rng.randrange(2) else rng.randint(1,min(size(p)*2,24))
                p,ops=gain([d],p);path.extend(ops)
    print("guarded rank tests",n,"seed",seed)
if __name__=='__main__':
    for i in range(7,15):
        p=prefix(m,target("C"),i)
        print(i,eligible(check(p,detail=True)),trial(p,1))
    audit(int(sys.argv[1]) if len(sys.argv)>1 else 300)
