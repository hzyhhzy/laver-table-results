"""Low restriction inputs for 04. Positive row labels, zero at last slot.
At most A20. The high product checks use only rows >=3840 in A20.
"""
import time
from array import array
start=time.monotonic()
def table(n,lo):
    assert n<=20
    N=1<<n
    a=[None]*N
    a[0]=range(N)
    total=0
    for i in range(N-1,lo-1,-1):
        t=array('I',[0])
        b=(i+1)%N
        while b:
            assert t[-1]<b and i<b
            t.append(b)
            y=a[b]
            b=y[(i+1)%len(y)]
        assert N%len(t)==0
        a[i]=t
        total+=len(t)
        if i%2048==0:
            assert time.monotonic()-start<90 and total<100_000_000
    print('A',n,'from',lo,'entries',total,'time',round(time.monotonic()-start,2))
    return lambda x,y:a[x][y%len(a[x])]
def v(x): return (x&-x).bit_length()-1 if x else 999
def bridge(n,i,j):
    mul=table(n,1)
    g=1 if j==0 else ((1<<j)-(1<<i))
    M=[(a,v(mul(a,1<<j))) for a in range(g,1<<n,1<<(j+1))]
    print(i,j,M[:4],sorted(M,key=lambda p:p[1])[:5], min(v(mul(a,1<<(j+1))) for a,_ in M))
if __name__=='__main__':
    bridge(18,5,9)
