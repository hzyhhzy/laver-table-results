from pathlib import Path
import sys
from collections import Counter
from itertools import groupby
here=Path(__file__).resolve().parent
home=here/'examples'
sys.path.insert(0,str(here.parent/'minimum'))
from verify65 import load, prefix, size
from criterion import check
m=load()
I=m.Pattern(m.initial_rows,m.initial_mask)
def rle(ops):
    return ','.join(str(k)+(f'^{j}' if j>1 else '') for k,vals in groupby(ops) for j in [len(list(vals))])
def unpack(s):
    return [int(x[0]) for t in s.strip().split(',') for x in [t.split('^')] for i in range(int(x[1]) if len(x)>1 else 1)]
def raw(s,p=I):
    if isinstance(s,str): s=unpack(s)
    for k in s:
        p,a=m._apply_number(p,k,True)
        if a!=k: raise ValueError((a,k))
    return p
def child(p,d):
    k=0
    while True:
        k+=1
        q,a=m._apply_number(p,k,True)
        if a!=k:raise ValueError((k,d,size(p)))
        n=size(p)+d
        if size(q)>=n:return prefix(m,q,n),[k]+[0]*(size(q)-n)
def gain(s,p=None):
    if isinstance(s,str):s=unpack(s)
    w=[]
    if p is None:p=raw([0]);w=[0]
    for d in s:
        p,c=child(p,d)
        w+=c
    return p,w
def matrix(pat,verbose=False):
    s=pat.rows; n=len(s)-1
    if pat.is_succ() or not n:return {},{},{}
    a=[0]+[x[0] for x in s[1:]]
    q=[0]+[x[-2] for x in s[1:]]
    L=[0]+s[0]
    d=[0]+[len(x)-l for x,l in zip(s[1:],s[0])]
    p=[0]+[x[-l-1] for x,l in zip(s[1:],s[0])]
    e=[0]+[x[-l] for x,l in zip(s[1:],s[0])]
    P=p[n];H=s[n][L[n]:]
    mid=s[n][:d[n]-1]
    def path(x,y):
        road=[]
        while y>x:
            road.append(y)
            y=q[y]
        assert y==x,(x,y)
        return road[::-1]
    def base(v):
        while v>P and d[v]>=3:
            v=p[v]
        if v in mid and v:return v
    g={}
    b={}
    out={}
    for i,u in enumerate(mid):
        if not u:continue
        road=path(H[i-1] if i else u,H[i])
        g[u]=Counter(filter(None,map(base,road)))
        if i==0:g[u][u]+=1
        b[u]=len(road)-(i>0)
    for r in range(P,n):
        if L[r]>1 and base(e[r]):out[r]=base(e[r])
    if verbose:
        print('n',n,'P',P,'H',H,'mid',mid,'gap',g,'const',b,'output',out)
        print('first',stream((g,b,out),8))
    return g,b,out
def stream(mtx,length):
    g,b,out=mtx
    w={v:0 for v in g}
    z=[]
    for j in range(length):
        w={v:b[v]+sum(a*w[u] for u,a in c.items()) for v,c in g.items()}
        z.append(sum(w[v] for v in out.values()))
    return z
def show(p):
    t=check(p,detail=True)
    for v,x in enumerate(p.rows[1:],1):
        print(f"{v:3}",t['g'][v], '+' if t['cold'][v] else '-', '!' if t['views'][0][1][v] else ' ',f"{t['owner'][v]:2}",f"{t['p'][v]:2}",f"{t['e'][v]:2}",' '.join(('*' if i in p.mask[v] else '')+str(i) for i in x), '/', t['L'][v])
    matrix(p,True)
if __name__=='__main__':
    for fn in ['growth_03023_audit_0303_min_current_delta','cubic_candidate_delta','growth_0302_exp_quartic_full_delta','growth_0302_exp_from_0303_delta']:
        word=(home/(fn+'.txt')).read_text()
        p,w=gain(word);print(fn, rle(w))
        if size(p)<40:show(p)
        else:matrix(p,True)
