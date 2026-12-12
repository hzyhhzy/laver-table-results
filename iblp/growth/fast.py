from probe import m,I, rle, unpack, home, Counter
def data(p):
    return [((),0,0,0,0,0)]+[(tuple(u),l,len(u)-l,u[-l-1],u[-2],u[-l]) for u,l in zip(p.rows[1:],p.rows[0])]
def reset(pat):
    return m.Pattern([[x[1] for x in pat[1:]]]+[list(x[0]) for x in pat[1:]])
def up(pat,gain):
    n=len(pat)-1
    if not n:return None
    src,step,dim,P,_,_=pat[n]
    if not P:return None
    end=n+gain
    A=src[0]
    t=pat[:n]
    f=list(range(n+1))
    gap=[() for _ in f]
    while True:
        for i in range(dim-1):
            v=src[i]
            w=f[src[step+i]]
            f[v]=w
            if not v:continue
            a=f[pat[v][4]]
            z=t[w][4]
            g=[]
            while z>a:
                g.append(z)
                z=t[z][4]
            gap[v]=tuple(reversed(g))
        for r in range(P,n):
            u,l,d,p,q,e=pat[r]
            b=len(t)
            f[r]=b
            if l==1:
                v=tuple(f[i] for i in u)
                t.append((v,l,d,f[p],f[q],b))
                if b==end:return t
                continue
            gap[r]=tuple(range(f[q]+1,f[q]+1+len(gap[p]))) if d>=3 else ()
            a=[f[u[0]]];h=[f[u[l]]]
            for i in range(1,d):
                y=u[i]
                if gap[y]:
                    a.extend(gap[y])
                    h.extend(range(f[u[l+i-1]]+1,f[u[l+i-1]]+1+len(gap[y])))
                a.append(f[y]);h.append(f[u[l+i]])
            chain=gap[e]
            mid=(l==d)
            for j in range(len(chain)+1):
                p2=chain[j-1] if j else f[p]
                e2=chain[j] if j<len(chain) else f[e]
                ismid=mid and j==len(chain)
                k=len(a)+j
                ss=tuple(a)+chain[:j]+(() if ismid else (e2,))+tuple(h)+tuple(range(b+1,b+j+1))
                t.append((ss,k+1-ismid,k,p2,ss[-2],e2))
                if len(t)>end:return t
def rebuild(ds,bases=None):
    pat=data(I)[:-1]
    for d in ds:
        pat=up(pat,d)
        if not pat:return
    return pat
def key(pat):
    return tuple(r[0][r[1]:][::-1]+r[0][:1] for r in pat[1:])
def shape(pat,info=False):
    u,l,d,P,_,_=pat[-1]
    if d<=2:return 1
    mid=u[:d-1]; n=len(pat)-1
    def base(x):
        while x>P and pat[x][2]>2:x=pat[x][3]
        return x
    F=u[l:]
    edges={}
    for i in range(1,len(mid)):
        b=F[i-1];w=F[i]
        if pat[w][4]==b:continue
        h=[]
        while w>b:
            h.append(base(w))
            w=pat[w][4]
        edges[mid[i]]=h
    if not edges:return 1
    if info:print('edges',edges,'P',P)
    for v,h in edges.items():
        assert v in h,(v,h)
        if h.count(v)>1:return 99
    D={k:2 for k in edges}
    for i in range(len(edges)+1):
        nd={k:max([2]+[D[w]+1 for w in h if w!=k and w in D]) for k,h in edges.items()}
        if nd==D:return max(D.values())
        D=nd
    return 99
if __name__=='__main__':
    from probe import gain,size
    for fn in ['growth_03023_audit_0303_min_current_delta','cubic_candidate_delta','growth_0302_exp_quartic_full_delta','growth_0302_exp_from_0303_delta','growth_0302_exp_upedge_lead_delta','quartic_candidate_small_delta']:
        word=(home/(fn+'.txt')).read_text()
        p,w=gain(word);print(fn, rle(w))
        t=rebuild(unpack(word))
        assert t==data(p),next(((a,b) for a,b in zip(t,data(p)) if a!=b),None)
        print(size(p),shape(t,True))
