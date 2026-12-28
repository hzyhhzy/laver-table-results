"""Verify the low congruences and the relevant critical images for the
alternative action. A17 needs under 4 million period entries."""
from small import table,v
p=table(17,1)
def congr(a,b,n):
    assert (a-b)%(1<<n)==0,(a,b,n)
def comp(a,b):
    return (p(a,b+1)-1)%(1<<17)
congr(comp(14,1),comp(1,comp(1,1)),8)
for i,j,k in [(2,3,6),(1,3,8),(14,3,12),(14,2,8),(15,4,8),(15,1,5),(7,1,4),(8,3,4),(255,8,16),(255,7,15),(255,1,9)]:
    assert v(p(i,1<<j))==k,(i,j,k)
congr(p(8,7),15,5)
congr(p(1,7)+1,255,16)
print('Congruences and finite observations OK')
