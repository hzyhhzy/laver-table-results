"""Cross-check the route cover, witness recurrences and the C++ row writer."""
from prepare import *
from probe import I
from verify import T,height
from random import Random
from subprocess import check_output
from unbounded import run

def route(name):
    x=target(name)
    a=I
    for k in unpack(HI[name]):
        s=size(a)
        i=next((r for r in range(1,min(s,27)+1) if not eqrow(a,x,r)),None)
        if i is None:
            assert s>27 and k==0
        else:
            assert m._row_key(a,i)>m._row_key(x,i)
            assert (k==0 and i<s) or (k>0 and i==s)
        for h in range(k):
            low=step(a,h)
            assert size(low)<27 and independent.convert(low)==independent.convert(x)[:size(low)+1]
        a=step(a,k)
    assert independent.convert(a)==independent.convert(x)
    assert T[name]==prune(a)
    assert [size(step(x,j)) for j in range(8)]==[height(name,j) for j in range(8)]
    if name=='C':
        assert independent.convert(replay('0,3,0,2,2,0,1,2,0^6'))==independent.convert(a)[:12]
    else:
        assert independent.convert(replay('0,3,0,2'))==independent.convert(a)[:8]
    print(name,'coverage and witness',prune(x))

def cross(name,program,count=96):
    rng=Random(127529)
    a=target(name)
    num=0
    for i in range(count):
        n=27 if i<4 else rng.randint(8,27)
        p=prefix(m,a,n)
        ds=[]
        if i<4:ds=[(0,),(1,),(29,),(16,0,6)][i]
        else:ds=[rng.choice([0,0,0,1,3,rng.randint(1,14)]) for _ in range(rng.randint(1,14))]
        path=[]
        for d in ds:
            if p.is_succ() or size(p)+d>=90:break
            q,word=gain([d],p)
            v=step(p,word[0])
            assert not any(word[1:])
            assert independent.convert(q)==independent.convert(v)[:size(q)+1]
            assert data(q)==up(data(p),d)
            assert m.compare_patterns(q,p)<0
            p=q;path.append(d)
            num+=1
        if not path:continue
        assert m.compare_patterns(p,a)<0
        r=check_output([str(root/program),name,str(n),'27','94','2','1','4090','4090',*map(str,path)],cwd=root,text=True)
        assert [list(map(int,line.split())) for line in r.splitlines()]==[[l,*u] for u,l,*_ in data(p)[1:]], (n,path)
    print(name,'C++ trajectory checks',count,'original/independent/Python steps',num)

if __name__=='__main__':
    if not __debug__:raise ValueError("assertions must be enabled")
    for name in 'CE':
        route(name)
        run(name,8 if name=='C' else 7)
        if len(sys.argv)>1:cross(name,sys.argv[1])
    print('uncapped trace length',independent.longest)
