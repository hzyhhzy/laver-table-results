from fast import *
from random import Random
def shrink(ds,degree,loops=50,lex=False,keep=2,extra=0):
    if isinstance(ds,str):ds=unpack(ds)
    t=rebuild(ds)
    assert shape(t)>=degree
    def rank(p):
        return key(p) if lex else (len(p),key(p))
    for j in range(loops):
        prop=set()
        for i in range(keep,len(ds)):
            for k in range(i+1,len(ds)+1):
                if k==i+1 or sum(ds[i:k])>0 or k==len(ds):
                    prop.add(tuple(ds[:i]+ds[k:]))
            for k in range(ds[i]):prop.add(tuple(ds[:i]+[k]+ds[i+1:]))
        if extra:
            for i in range(keep,len(ds)):
                for x in range(0,min(extra,ds[i]+extra)):
                    for l in range(1,4):
                        if i+l<=len(ds):prop.add(tuple(ds[:i]+[x]+ds[i+l:]))
        best=t;val=rank(t);v=ds
        for u in prop:
            q=rebuild(u)
            if q and shape(q)>=degree:
                r=rank(q)
                if r<val or (r==val and len(u)<len(v)):
                    val=r;best=q;v=u
        if tuple(ds)==tuple(v):break
        t=best;ds=list(v)
        print(j,len(t)-1,shape(t),rle(ds),flush=True)
    return ds
if __name__=='__main__':
    ds=unpack((home/'growth_0302_exp_quartic_full_delta.txt').read_text())
    for deg in [4,3]:
        print('DEGREE',deg)
        z=shrink(ds,deg)
        print('lex',rle(shrink(z,deg,lex=True,extra=10)))
