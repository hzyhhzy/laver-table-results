from fast import *
def locate(target,debug=False):
    a=data(I)
    i=1;w=[];goal=len(target)-1
    while True:
        n=len(a)-1
        while i<=n and i<=goal and a[i]==target[i]:i+=1
        if i>goal:return w
        if i>n:return None
        if n>i:
            a=a[:i+1]
            while w and w[-1]<n-i and len(w)>1 and w[-1]>=0:
                n-=w.pop()
            if not w:w=[i-5]
            else:w[-1]-=n-i
        if debug:print(i,a[i][0],a[i][1],target[i][0],target[i][1],w)
        if a[i][0][a[i][1]:][::-1]+a[i][0][:1] <= target[i][0][target[i][1]:][::-1]+target[i][0][:1]:return None
        a=up(a,goal-i)
        if not a:return None
        w.append(goal-i)
def recover(t,debug=False):
    start=data(I)[:-1];n=len(t)-1
    p=start; w=[]; i=1
    while True:
        while i<len(p) and i<=n and p[i]==t[i]:i+=1
        if i>n: return w
        if i==len(p):return None
        if len(p)>i+1:
            if not w:return None
            w[-1]-=len(p)-i-1
            p=p[:i+1]
        if debug:print(i,p[i][:2],'tar',t[i][:2],rle(w))
        if key(p[i-1:])[0] <= key(t[i-1:i+1])[0]:return None
        p=up(p,n-i)
        if not p:return None
        w.append(n-i)
def restrict(t,keep):
    nums={v:r for r,v in enumerate(keep)}
    result=[t[0]]
    for i in keep[1:]:
        u,l,d,p,q,e=t[i]
        if any(v not in nums for v in u):return
        result.append((tuple(nums[x] for x in u),l,d,nums[p],nums[q],nums[e]))
    return result
def short(t):
    keep=[len(t)-1]
    while keep[-1]:
        keep.append(t[keep[-1]][4])
    return restrict(t,keep[::-1])
def display(t):
    for i,(u,l,*_) in enumerate(t[1:],1):print(i,u,l)
if __name__=='__main__':
    for word in ['2,1,5,0^7,8,3,0^6,6,0','2,1,18,0^7,11^2,0^8,19,0^6,6,0','2,4,0^2,7,7,0,3,0^2']:
        t=rebuild(unpack(word))
        print('recovered',recover(t))
        q=short(t);print('new',len(q)-1,shape(q),recover(q,True))
