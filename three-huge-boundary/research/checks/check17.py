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
mul=table(16,1)
def v(x): return (x&-x).bit_length()-1 if x else 999
assert mul(1,3)==14
a,b=1,2
for step in range(1<<16):
    if a==0:break
    a,b=mul(a,b),a
else:raise AssertionError('did not reach zero')
assert b==13
print('composition of 1 and 2 in A16 ->',b,'in',step,'steps')
mul=table(17,1)
for a,i,j in [(13,2,16),(14,4,16),(14,2,8),(6,1,3),(1,3,8),(3,1,3),(7,0,3),(7,1,4)]:
    assert v(mul(a,1<<i))==j
mul=table(20,3840)
assert mul(3840,15)==3855
assert mul(3855,256)==0
assert mul(3840,32768)==524288
print('All checks OK.')
