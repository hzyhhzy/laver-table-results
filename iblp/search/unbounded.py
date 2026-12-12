"""Static certificates for an arbitrary expand index and an arbitrary retained
prefix of the output. Run under python -B -X utf8 (assertions enabled)."""
from prepare import *
from collections import Counter

def path(t,x,y):
    a=[]
    while y>x:
        a.append(y); y=t[y][4]
    assert y==x
    return a[::-1]

def projected(t,w,P):
    while w>P and t[w][2]>2:w=t[w][3]
    return w

def gaplist(t,r):
    s,l,d,p,q,e=t[r]
    for i in range(1,d-1):
        yield s[i],path(t,s[l+i-1],s[l+i])

def quadratic(t):
    D={y:J for y,J in gaplist(t,len(t)-1) if len(J)>1}
    for y,J in D.items():
        assert [x for w in J if (x:=projected(t,w,t[-1][3])) in D]==[y],(y,J,t[-1])

def certify(t,M,stats):
    N=len(t)-1
    S,L,D,K,Q,E=t[-1]
    c=S[0]
    assert K>0
    if D==1:
        stats['translation']+=1
        # All points below K are fixed and the tree above K is copied as is.
        for r in range(K,N):quadratic(t[:r+1])
        return
    assert K<=M or c>M
    if c>M:
        stats['upper']+=1
        assert D==2 and K==next(iter(path(t,c,K))) and t[K][4]==c
        assert all(t[r][3]<c for r in range(K,N))
        loop=path(t,c,S[L])
        for r in range(K,N):
            new={}
            for y,J in gaplist(t,r):
                assert y<=M
                z=J+loop if c in J else J
                if len(z)>1:new[y]=z
            stats['upper gaps']+=len(new)
            for y,J in new.items():
                # The only block-dependent portion is loop, repeated j times.
                hits=[]
                for k,w in enumerate(J):
                    if w<c:
                        x=w
                    else:
                        if t[w][2]<=2:continue
                        x=t[w][3]
                        assert x<c
                    if x>M:
                        assert x>t[r][3]
                        if t[x][2]<=2:continue
                        x=t[x][3]
                    assert x<=M and (x<=t[r][3] or t[x][2]<=2),(w,x,r,t[r])
                    if x in new:
                        assert c not in J or k<len(J)-len(loop)
                        hits.append(x)
                assert hits==[y],(r,y,J,hits,t[-1])
        return
    stats['lower']+=1
    assert K<=M and ((not c) or (S[:-1] in [(2,3),(2,3,4),(2,3,4,5),(2,3,4,6),(2,3,4,8),(2,3,4,5,6),(2,3,4,5,6,8),(5,6),(6,8)]))
    if c:
        assert all(t[r][2]<=2 for r in path(t,c,S[L]))
    for r in range(K,N):
        s,l,d,p,q,e=t[r]
        if d<=2:continue
        if s[0]!=0:
            # Only the two early B ladders in E. Their first edge is adjacent.
            assert M==8 and r in (7,9) and d==3 and s[1]==3
            assert s[l]==(5 if r==7 else 6) and s[l+1]==(6 if r==7 else 8)
            assert s[l+1]>=K and t[s[l+1]][2]==2
            continue
        assert s[l]>=K and p<=M
        assert sum(len(a)>1 for _,a in gaplist(t,r))<=1
        for y,J in gaplist(t,r):
            if t[J[0]][3]!=y:
                assert M==8 and y==3 and J==[23] and t[23][3]==8 and K<=8
                assert s[s.index(3)+1]==4 and t[8][2]==2
                continue
            assert J[0]>K and t[J[0]][3]==y and t[J[0]][2]>=2
            assert t[J[0]][2]>2 or y==1
            if len(J)==1:continue
            stats['lower gaps']+=1
            assert t[J[0]][2]>2
            for w in J[1:]:
                x=t[w][3]
                assert t[w][2]>=3 and y<x<=M and t[x][2]<=2
                if x<=p:continue
                if x>=K or x<c:
                    assert x>=4 and x<=6
                    continue
                if x==c:
                    stats['anchor']+=1
                    assert t[c][2]<=2
                    continue
                stats['strict']+=1
                assert c==0 and y<x<K
                F=S[L:]
                assert M<F[S.index(y)]
                for b in path(t,F[S.index(x)-1],F[S.index(x)]):
                    assert b>K and t[b][3]<=M and t[b][2]>2
def run(name,lo):
    pat=target(name)
    stats=Counter()
    for i in range(lo,28):
        p=prefix(m,pat,i)
        k=0
        while not p.is_succ():
            t=data(p)
            if i<27 or k:quadratic(t)
            try:certify(t,6 if name=='C' else 8,stats)
            except Exception:
                print('at',name,i,k,t[-1]);raise
            stats['controllers']+=1
            p=step(p,1)
            assert data(p)==up(t,0) and size(p)==i
            k+=1
        stats['max ones']=max(k,stats['max ones'])
    print(name,stats)
if __name__=='__main__':
    if not __debug__:raise ValueError('assertions must be enabled')
    run('C',8)
    run('E',7)
