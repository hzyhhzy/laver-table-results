"""Find a bounded rank assignment by least fixed point on the visible tree.
Requires the ordinary (J-free) structural conditions from the 030 proof.
"""
from probe import check, raw, size, m, prefix, unpack, rle
from random import Random

def ranks(p, bound, debug=False, allow_closed=False, *, special_leaves=None):
    T=check(p,detail=True)
    if T['J']:return
    q,L,d,H,e,a,B,owner,hidden,seal,red,cut=(T[x] for x in
        ('q','L','d','H','e','a','g','owner','hidden','seal','cold','p'))
    hot=T['views'][0][1]
    # Blue gets -1. Red starts at 0. Vertex 0 is a dummy.
    R=[v-1 for v in red]
    cons=[]
    def require(k,src=(),shift=0):
        cons.append((k,tuple(src),shift))
    def same(k,l):
        require(k,(l,));require(l,(k,))
    def path(lo,hi):
        ls=[]
        while hi>lo:
            ls.append(hi)
            hi=q[hi]
        assert hi==lo
        return ls[::-1]
    protected = special_leaves(T) if special_leaves is not None else set()
    for r in range(1,len(q)):
        if hidden[r]:
            if B[r]>=4 and not allow_closed:return
            continue
        if hot[q[r]]: require(r,(e[q[r]],))
        if r in protected:
            assert B[r]==4
            continue
        if B[r]>=4:
            if d[r]!=2:return
            require(cut[r],(),1)
            for v in path(cut[r],r):
                if red[v]:require(cut[r],(v,),1)
            continue
        if L[r]==1:continue
        same(r,cut[r])
        if d[r]<3:continue
        u=p.rows[r]
        for j in range(1,d[r]):
            y,z=u[j:j+2]
            J=path(u[L[r]+j-1],u[L[r]+j])
            same(y,J[0])
            if len(J)<2:continue
            require(z,(),1)
            for v in J[1:]:
                require(z,(v,))
                chain=[]
                while owner[v]>a[r] and hot[v]:
                    chain.append(e[v])
                    v=e[q[v]]
                if owner[v]<=a[r]:
                    require(z,chain,1)
    changed=True
    while changed:
        changed=False
        for k,src,shift in cons:
            value=min((R[t] for t in src),default=0)+shift
            if value>R[k]:
                if value>bound or not red[k]:
                    if debug:print('failed constraint',k,src,shift,R,value)
                    return
                R[k]=value
                changed=True
    return R

def audit(trials=160,seed=4129):
    rng=Random(seed)
    cnt=0
    for i in range(trials):
        j=i%3
        if j==0:
            p=raw('0,3,0,2,1');k=1
        elif j==1:
            p=raw('0,3,0,2,3,0^2');k=2
        else:
            p=raw('0,3,0,2');k=6
        path=[rng.randint(2,7)]
        if j==2:k=path[0]
        p=raw(path,p)
        for step in range(25):
            if ranks(p,k) is None:
                print(j,rle(path),p.to_string())
                ranks(p,k,True)
                raise ValueError('failed bound')
            cnt+=1
            if p.is_succ() or size(p)>260:break
            u=rng.choice([0,1,1,1,2,2,2,3])
            path.append(u)
            p=raw([u],p)
            if u>=2:
                n=rng.randint(max(2,size(p)//3),size(p))
                path.extend([0]*(size(p)-n)); p=prefix(m,p,n)
    print('ranked descendants',cnt,'seed',seed)
if __name__=='__main__':
    audit()
