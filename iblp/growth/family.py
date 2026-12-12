"""Generate the degree-(k+1) witnesses or their exact height for an index n."""
from argparse import ArgumentParser
from math import comb
from probe import rle, unpack, size, m, raw
from verify import replay, step, prune, OTHER, ranks

def operations(k):
    if k<2:raise ValueError('k >= 2')
    ops=[0,3,0,2,k,0,2,1]
    for i in range(1,k-1):
        ops.extend([2]+[0]*(4*i)+[1])
    ops.extend([2]+[0]*(4*(k-1))+[2]+[1,2]*(k-1)+[1,1])
    return ops

def earlier(k):
    if k<2:raise ValueError('k >= 2')
    w=[0,3,0,2,k,0]+[1]*(k-1)+[2]+[0]*(3*k-3)+[2,1]
    for j in range(k-1):
        w.extend([3]+[0]*(4*((1<<j)-1))+[1])
    return w+[2]

def earlier_coeffs(k):
    x=[(4<<(k-1-i))-3 for i in range(k)]
    ans=[]
    for _ in range(k):
        ans.append(sum(((1<<i)+1)*v for i,v in enumerate(x)))
        s=0
        for i in range(k-1,-1,-1):
            x[i],s=s,2*s+x[i]
    return ans

def check_earlier(k):
    from verify import EARLY_FAMILY,independent
    w=earlier(k)
    if k in (2,3):assert w==unpack(EARLY_FAMILY['C' if k==2 else 'Q'])
    p=replay(rle(w))
    top=raw([0,3,0,2,k,0]+[1]*(k-1))
    low=step(top,1)
    assert size(low)==3*k+2==size(top)
    assert independent.convert(p)[:size(low)+1]==independent.convert(low)
    assert m.compare_patterns(low,p)<0 and m.compare_patterns(p,top)<0
    assert ranks(p,k) is not None
    L=step(low,0)
    for n in range(2,6):
        stacked=step(low,n)
        assert size(stacked)==size(L)*n
        for i in range(1,size(stacked)+1):
            j=(i-1)%size(L)+1
            assert stacked.rows[i]==[v+i-j for v in L.rows[j]]
            assert stacked.rows[0][i-1]==L.rows[0][j-1] and not stacked.mask[i]
    active=[3*i-1 for i in range(1,k+1)]
    assert prune(p)==({v:{t:(1<<max(j-i-1,0)) for j,t in enumerate(active) if t>=v}
                       for i,v in enumerate(active)},
                      {v:(4<<(k-1-i))-3 for i,v in enumerate(active)},
                      {v:(1<<i)+1 for i,v in enumerate(active)})
    assert size(p)==(4<<k)+6*k-3
    assert earlier_coeffs(k)[-1]==2
    assert size(step(p,2))==count(k,2,True)
    print('earlier degree',k+1,'rows',size(p),'coefficients',*earlier_coeffs(k))

def coeffs(k):
    # Coefficients of binom(n,2),...,binom(n,k+1) for n >= 2
    x=[4*i+1 for i in range(k-1,-1,-1)]
    values=[]
    for _ in range(k):
        values.append(sum((i+2)*a for i,a in enumerate(x)))
        s=0
        for i in range(k-1,-1,-1):
            x[i],s=s,s+x[i]
    return values

def count(k,n,early=False):
    if n<0 or k<2:raise ValueError('k >= 2, n >= 0')
    N=(4<<k)+6*k-3 if early else 2*k*k+10*k-1
    if n<2:return N+n-1
    return N-1+(N-3*k)*(n-1)+sum(c*comb(n,d) for d,c in enumerate(earlier_coeffs(k) if early else coeffs(k),2))

def test(last,early=False):
    for k in range(2,last+1):
        if early:
            check_earlier(k)
            continue
        w=operations(k)
        if k in (2,3):assert w==unpack(OTHER['C' if k==2 else 'Q'])
        p=replay(rle(w))
        top=raw([0,3,0,2,k,0])
        low=step(top,0)
        assert size(low)==3*k+1
        assert m.compare_patterns(low,p)<0 and m.compare_patterns(p,top)<0
        assert ranks(step(low,4),k-1) is not None
        assert ranks(p,k) is not None
        active=[3*i-1 for i in range(1,k+1)]
        assert prune(p)==({v:{w:1 for w in active if w>=v} for v in active},
                          {v:4*(k-1-i)+1 for i,v in enumerate(active)},
                          {v:i+2 for i,v in enumerate(active)})
        assert coeffs(k)[-1]==2
        assert size(p)==count(k,1)
        assert size(step(p,2))==count(k,2)
        print('degree',k+1,'rows',size(p),'binomial coefficients',*coeffs(k))
if __name__=='__main__':
    ap=ArgumentParser()
    ap.add_argument('k',nargs='?',type=int,default=2)
    ap.add_argument('--index',type=int)
    ap.add_argument('--early',action='store_true')
    ap.add_argument('--test-through',type=int)
    args=ap.parse_args()
    if args.test_through:
        if not __debug__:raise RuntimeError('Run without -O')
        test(args.test_through,args.early)
    else:
        print('degree',args.k+1,'rows',count(args.k,1,args.early))
        print(','.join(map(str,(earlier if args.early else operations)(args.k))))
        print('binomial coefficients',*(earlier_coeffs if args.early else coeffs)(args.k))
        if args.index is not None:print(count(args.k,args.index,args.early))
