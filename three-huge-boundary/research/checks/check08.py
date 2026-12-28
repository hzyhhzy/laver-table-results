"""Only low restrictions in A17. Strict values below height 17."""
from array import array
import time
start=time.monotonic()
n=17;N=1<<n
a=[None]*N;a[0]=range(N);tot=0
def mul(i,b):
    t=a[i]
    return t[b%len(t)]
for i in range(N-1,0,-1):
    t=array('I',[0])
    b=(i+1)%N
    while b:
        assert t[-1]<b and i<b
        t.append(b)
        b=mul(b,i+1)
    assert N%len(t)==0
    a[i]=t
    tot+=len(t)
    if i%2048==0:
        assert time.monotonic()-start<50 and tot<30_000_000
for x,i,j in [(1,0,1),(1,1,2),(1,2,4),(1,3,8),(2,2,4),(3,1,3),(3,2,4),(4,2,3),(5,1,3),(6,1,3),(7,1,4),(8,2,2),(9,1,2),(10,1,2),(11,1,4),(12,2,4),(13,2,16),(14,2,8),(14,4,16),(255,7,15)]:
    b=mul(x,1<<i)
    assert b and b&-b==1<<j,(x,i,j,b)
for x,y,k in [(1,2,12),(1,3,14),(14,3,255)]:
    assert mul(x,y)%(1<<16)==k
assert mul(7,4)==0
print('OK',tot,'entries',round(time.monotonic()-start,1),'s')
