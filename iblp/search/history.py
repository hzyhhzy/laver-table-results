from prepare import *
from random import Random

def history(p,showinfo=False,mode=0):
    t=check(p,detail=True)
    q,L,d,H,e,a,B,owner,hidden,seal,red,cut=(t[x] for x in
        ('q','L','d','H','e','a','g','owner','hidden','seal','cold','p'))
    hot=t['views'][0][1]
    D=[{}]
    for i in range(1,len(q)):
        x=i; h={}
        while x:
            h[owner[x]]=x
            if not hot[x]:break
            x=e[q[x]]
        D.append(h)
    def path(lo,hi):
        ls=[]
        while hi>lo:
            ls.append(hi);hi=q[hi]
        assert hi==lo
        return ls[::-1]
    def judge(y,w):
        if mode==1: return D[w].get(owner[y],y+1)<=y
        if mode==2: return bool(set(D[w].values()) & set(D[y].values()))
        return any(D[w][k]<=D[y][k] for k in D[y] if k in D[w])
    for r in range(1,len(q)):
        if hidden[r] or L[r]==1 and B[r]<4:continue
        if B[r]>=4:
            inputs=[(a[r],path(a[r],H[r]))]
        else:
            u=p.rows[r]
            inputs=[(u[i],path(u[L[r]+i-1],u[L[r]+i])[1:]) for i in range(1,d[r]-1)]
        for y,J in inputs:
            for w in J:
                if showinfo and hot[w]:print(r,'A' if B[r]<4 else 'B',y,w,D[y],D[w])
                if judge(y,w):
                    return r,y,w,D[y],D[w],B[r]
def search(seed,N,limit=100,nm='E',mode=0,lo=8,hi=27):
    rng=Random(seed)
    T=target(nm)
    best=limit+1; cnt=0
    for _ in range(N):
        i=rng.randint(lo,hi)
        p=prefix(m,T,i)
        path=[]
        for _ in range(90):
            n=size(p)
            if p.is_succ() or n>=best or n>limit:break
            if rng.randrange(2)==1: d=0
            else:d=rng.randint(1,min(best-n,25))
            if d==0 and rng.randrange(3)==0:
                for _ in range(rng.randint(0,9)):
                    if p.is_succ():break
                    p=raw([1],p);path.append(0)
                if p.is_succ():break
            p,_=gain([d],p);path.append(d)
            cnt+=1
            h=history(p,mode=mode)
            if h:
                best=size(p)
                print(nm,'len',best,'before',i,rle(path),h,flush=True)
                break
    print('tested',cnt,'best',best)
if __name__=='__main__':
    for nm in "CE":
        print(nm,history(target(nm),True))
    if len(sys.argv)>1:search(16747,int(sys.argv[1]),mode=int(sys.argv[2]))
