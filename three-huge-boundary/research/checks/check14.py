from small import table,v
d=17
M=table(d,1)
def value(a,i,t=d):return min(t,v(M(a,1<<i)))
tests=0;partial=0
for w in [1,2,4,8,16]:
    for b in range(w,d,w):
        if b+w>d:continue
        for s in range(0,b,w):
            a=2**b-2**s
            for t in range(w):
                partial+=1
                assert value(a,s+t)==b+t,(s,b,w,t)
            for L in range(1<<w):
                for i in range(1,1+2**s):
                    y=L*(1<<s)+i
                    r=(L*(1<<b)+a+i)%(1<<(b+w))
                    assert M(a,y)%(1<<(b+w))==r,(s,b,w,L,i)
                    tests+=1
print('jump probe',partial,tests)
for w,k in [(2,4),(4,4),(8,2)]:
    count=0
    for a in range(2**k):
        g=sum((2**w-1)<<(w*i) for i in range(k) if a>>i&1)
        for i in range(k):
            f=value(a,i,k)
            for t in range(w):
                assert value(g,w*i+t,w*k)==min(w*k,w*f+t),(w,k,a,i,t)
                count+=1
    print('block probe',w,k,count)
