"""Search within a bounded edit distance of the three gain paths.
This is for finding witnesses, not the proof of the infinite bounds.
"""
from fast import data, rebuild, up, shape, key
from probe import gain, unpack, rle, m, raw
from verify import HI, LO, height
PATHS=dict(C='2,1,1,0,6,6,0,1,0,4',Q='2,1,4,0^2,9,9,0,1,0,5,0,12',E='2,4,0^2,7,7,0,3,0^2')
def edits(w,r):
    for i in range(len(w)+1):
        if i<len(w):yield w[:i]+w[i+1:]
        for k in range(r+1):
            yield w[:i]+(k,)+w[i:]
            if i<len(w) and w[i]!=k:yield w[:i]+(k,)+w[i+1:]
def run(name,limit=16):
    start=tuple(unpack(PATHS[name]))
    original=gain(start)[0]
    assert data(original)==rebuild(start)
    seed=start[1:]
    words=set([seed])
    for i in range(2):
        words.update(w for p in list(words) for w in edits(p,limit))
    target={'C':3,'Q':4,'E':99}[name]
    smaller=0
    lo=data(raw(LO[name]))
    old=data(original)
    best=key(old)
    prev=()
    stack=[rebuild([2])]
    for w in sorted(words):
        j=0
        while j<min(len(prev),len(w)) and prev[j]==w[j]:j+=1
        del stack[j+1:]
        for d in w[j:]:
            q=stack[-1]
            if not q:stack.append(None);continue
            stack.append(up(q,d))
        prev=w
        p=stack[-1]
        if not p or len(p)<=len(lo) or p[:len(lo)]!=lo:continue
        if key(p)>=best:continue
        smaller+=1
        if shape(p)<target:continue
        pat,ops=gain([2]+list(w))
        assert data(pat)==p
        if m.compare_patterns(pat,original)>=0:continue
        best=key(p)
        print('candidate',name,len(p)-1,rle((2,)+w),rle(ops),shape(p,True),flush=True)
    print('tested',name,len(words),'words after 030, inside open bracket before updates',smaller,flush=True)
if __name__=='__main__':
    for name in HI:run(name)
