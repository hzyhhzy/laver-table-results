"""Run python -B -X utf8 verify.py. No PyPI dependencies."""
from math import comb
from collections import Counter
from probe import I, m, here, raw, matrix, stream, unpack, size, check, prefix
from verify65 import eqrow
from ranks import ranks
import uncapped65 as independent

LO = {
    'C':'0,3,0,2,1',
    'Q':'0,3,0,2,3,0^2',
    'E':'0,3,0,2',
}
HI = {
    'C':'0,3,0,2^2,0,1,2,0^3,2,1,3,1^23,2,0,1,2,0^2',
    'Q':'0,3,0,2,3,0,1^2,2,0^6,2,1,3,1,3,0^4,1,2',
    'E':'0,3,0,3,1^2,2,0^5,2,1,2,1^2',
}
EARLY_FAMILY=dict(HI,C='0,3,0,2^2,0,1,2,0^3,2,1,3,1,2')
OTHER={
    'C':'0,3,0,2^2,0,2,1,2,0^4,2,1,2,1^2',
    'Q':'0,3,0,2,3,0,2,1,2,0^4,1,2,0^8,2,1,2,1,2,1^2',
    'E':'0,3,0,3,1^2,2,0^5,2,1,2,1^2',
}
N={'C':27,'Q':47,'E':27}
T={
    'C':({2:{2:1,5:1},5:{5:1}}, {2:3,5:1},{2:2,5:4}),
    'Q':({2:{2:1,5:1,8:2},5:{5:1,8:1},8:{8:1}},{2:13,5:5,8:1},{2:2,5:3,8:5}),
    'E':({6:{6:2}},{6:4},{6:3})
}
def height(name,n):
    if n<2:return N[name]+n-1
    if name=='C':
        return 26+21*(n-1)+10*comb(n,2)+2*comb(n,3)
    if name=='Q':
        return 46+38*(n-1)+46*comb(n,2)+17*comb(n,3)+2*comb(n,4)
    return 12*(1<<n)+7*n-5

def step(p,k):
    u=raw([k],p)
    if independent.apply(independent.convert(p),k)!=independent.convert(u):
        raise ValueError(('uncapped mismatch',size(p),k))
    return u

def replay(word):
    p=I
    for k in unpack(word):
        v=step(p,k)
        assert m.compare_patterns(v,p)<0
        p=v
    return p

def prune(p):
    g,b,out=matrix(p)
    keep={v for v,h in b.items() if h}
    while True:
        more={v for v,row in g.items() if keep.intersection(row)}
        if more<=keep:break
        keep.update(more)
    return ({v:{w:a for w,a in g[v].items() if w in keep} for v in keep},
            {v:b[v] for v in keep},dict(Counter(v for v in out.values() if v in keep)))

def finite_prefix(name,q):
    # Check every smaller integer choice, and where larger ones can first differ.
    a=I
    for k in unpack(LO[name]):
        t=next((j for j in range(1,min(size(a),size(q))+1)
                if not eqrow(a,q,j)),None)
        if t is None:
            assert size(a)>size(q) and k==0
        else:
            assert m._row_key(a,t)>m._row_key(q,t)
            assert (k==0 and t<size(a)) or (k>0 and t==size(a))
        for h in range(k):
            s=step(a,h)
            assert size(s)<size(q) and independent.convert(s)==independent.convert(q)[:size(s)+1]
        a=step(a,k)
    assert independent.convert(a)==independent.convert(q)
    k={'C':1,'Q':2,'E':1}[name]
    for i in range(size(q)):
        assert ranks(prefix(m,q,i),k) is not None
    for j in range(1,16):
        s=step(q,j)
        assert ranks(s,max(2,j) if name=='E' else k) is not None
        if name=='E':
            assert size(s)==(7 if j==1 else 6+3*(j-1))
            for r in range(7,size(s)+1):
                b=6+(r-7)//3*3
                assert s.rows[r]==list(range(b-1,r+1)) and s.rows[0][r-1]==r-b
        else:
            assert size(s)==size(q)+max(0,j-2)
            b=3 if name=='C' else 6
            for r in range(size(q),size(s)+1):
                assert s.rows[r]==[b-1,b,b+1,r-1,r] and s.rows[0][r-1]==3
    print(name,'lower',size(q),'rows, route, side choices, scalar ranks and 15 template tests OK')

def recovered_cubic(p):
    from probe import gain
    # The historical len word includes the initial 0. gain supplies it.
    old,ops=gain('2,1,1,0,6,6,0,1,0^23,2,0,4')
    assert len(ops)==43 and ops==unpack(HI['C'])
    assert independent.convert(old)==independent.convert(p)
    v=replay(EARLY_FAMILY['C'])
    assert independent.read((here/'C.txt').read_text(encoding='utf-8'))==independent.convert(v)
    assert size(v)==25 and m.compare_patterns(p,v)==-1
    assert all(eqrow(p,v,j) for j in range(1,21))
    assert m._row_key(p,21)==[21,16,15,14,8,0]
    assert m._row_key(v,21)==[21,20,14,8,0]
    assert m.compare_patterns(v,replay(OTHER['C']))==-1
    assert [size(step(p,n))+1 for n in range(1,12)]==[28,58,101,158,231,322,433,566,723,906,1117]
    print('Historical cubic: len == raw, 43 steps, C27 < C25 at row 21, archived counts matched')
    return v

def main():
    if not __debug__:raise RuntimeError('Run without -O')
    ds=[]
    for name in HI:
        q=replay(LO[name]);p=replay(HI[name]);s=replay(OTHER[name])
        assert size(p)==N[name]
        assert check(p)['J']==0 and p.rows[-1][0]==0
        assert m.compare_patterns(q,p)<0
        top=replay(dict(C='0,3,0,2,2,0,1',Q='0,3,0,2,3,0,1,1',E='0,3,0,3,1,1')[name])
        assert m.compare_patterns(p,top)<0
        if name!='E':
            sharp=step(top,1)
            assert size(sharp)==size(q)+1 and size(sharp)==size(top)
            assert independent.convert(sharp)==independent.convert(p)[:size(sharp)+1]
            assert m.compare_patterns(q,sharp)<0 and m.compare_patterns(sharp,p)<0
            print(name,'sharp prefix',size(sharp),'rows, last keys',m._row_key(sharp,size(sharp)),m._row_key(top,size(top)))
        assert m.compare_patterns(p,s)==(0 if name=='E' else -1)
        assert independent.convert(p)[:size(q)+1]==independent.convert(q)
        assert prune(p)==T[name]
        dest=here/('C27.txt' if name=='C' else name+'.txt')
        display='\n'.join('('+','.join(('*' if v in p.mask[i] else '')+str(v)
            for v in reversed(p.rows[i]))+')'+str(p.rows[0][i-1]) for i in range(1,len(p.rows)))
        assert ''.join(display.split())==p.to_string()
        if dest.exists():
            assert dest.read_text(encoding='utf-8').strip()==display
        else:
            dest.write_text(display+'\n',encoding='utf-8')
        assert independent.read(display)==independent.convert(p)
        finite_prefix(name,q)
        d=size(p)-p.rows[-1][-p.rows[0][-1]-1]
        inserts=stream(matrix(p),48)
        assert all(height(name,j+1)==size(p)-1+j*d+sum(inserts[:j]) for j in range(1,49))
        values=[size(step(p,i)) for i in range(8 if name=='E' else 10)]
        assert values==[height(name,i) for i in range(len(values))]
        print(name,HI[name],values,prune(p))
        if name=='C':ds.extend((q,sharp,p,recovered_cubic(p),top))
        else:ds.extend((q,p,top) if name=='E' else (q,sharp,p,top))
    assert all(m.compare_patterns(a,b)==-1 for a,b in zip(ds,ds[1:]))
    print('L2 < S2 < C27 < C25 < B2 < L3 < S3 < Q < B3 < T < E < R[3][1]^2')
    print('uncapped replay OK, longest trace read',independent.longest)

if __name__=='__main__':main()
