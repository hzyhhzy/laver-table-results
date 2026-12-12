"""Test the extra decomposition used for the 0311 bound.

The checker accepts a concrete decorated pattern, not the single-use
controller S=I[0][3][1][1] before its first move. All paths here use the
original module, at sizes too small to touch its trace-length limit.
"""
import argparse
from collections import Counter
from pathlib import Path
from random import Random
import json

from invariant import inspect_pattern, require, InvariantError
from verify import DEFAULT_LIB, HERE, height, module, failures

S_OPS = [0,3,1,1]


def dissect(m, p):
    """Remove a subtree only if its initial row has the specified B host.
    Every component must pass the full original invariant after compression.
    """
    n = height(p)
    endpoints = [n]*(n+1)
    spine = [0]
    for r in range(1,n+1):
        parent = p.rows[r][-2]
        while spine[-1]>parent:
            endpoints[spine.pop()]=r-1
        require(spine[-1]==parent,'not preorder',r,parent)
        spine.append(r)
    todo = [(0,n,0)]
    counters = Counter()
    while todo:
        start,stop,depth = todo.pop()
        counters['components']+=1
        counters['depth']=max(counters['depth'], depth)
        core = m.Pattern([[]])
        proj = {start:0}
        last, r = start, start+1
        cached_host = None
        while r<=stop:
            u = p.rows[r]
            k = p.rows[0][r-1]
            if (last>start and k==1 and len(u)==3 and not p.mask[r]):
                a = p.rows[last]
                l = p.rows[0][last-1]
                if l>=2 and len(a)==2*l and u[:2]==a[l:l+2]:
                    if cached_host is None:
                        cached_host = inspect_pattern(core)['origin'][-1] == 5
                    if cached_host:
                        require(endpoints[r]<=stop, 'subtree end',r)
                        counters['attachments']+=1
                        counters['nonempty']+=int(r<endpoints[r])
                        counters['long_host']+=int(l>2)
                        todo.append((r,endpoints[r],depth+1))
                        r = endpoints[r]+1
                        continue
            proj[r]=len(proj)
            require(all(x in proj for x in u), 'cross reference',start,r,u)
            core.rows[0].append(k)
            core.rows.append([proj[x] for x in u])
            core.mask.append({proj[x] for x in p.mask[r]})
            last,r,cached_host=r,r+1,None
        inspect_pattern(core)
        counters['ordinary']+=height(core)
    require(counters['ordinary']+counters['attachments']==n, 'coverage')
    return counters


def replay(m,ops):
    p=m.Pattern(m.initial_rows,m.initial_mask)
    for k in ops:
        p,actual=m._apply_number(p,k,True)
        require(actual==k, 'fallback',k)
    return p


def historical(m):
    records=json.loads((HERE/'boundary-cases.json').read_text(encoding='utf-8'))
    distinct=set()
    peak, depth, attachments=0,0,0
    for name,runs in records.items():
        ops=tuple(k for k,c in runs for _ in range(c))
        require(list(ops[:4])==S_OPS and ops not in distinct,'archive',name)
        distinct.add(ops)
        p=m.Pattern(m.initial_rows,m.initial_mask)
        for k in ops:
            p,j=m._apply_number(p,k,True)
            require(j==k and height(p)<200000,'historical step',name,k)
            peak=max(peak,height(p))
        q,j=m._apply_number(p,2,True)
        require(j==2 and height(q)<200000,'historical [2]',name)
        for u in (p,q):
            d=dissect(m,u)
            require(not failures(m,u),'bad historical state',name)
            depth=max(depth,d['depth'])
            peak=max(peak,height(u))
            attachments+=d['attachments']
    print('historical paths and their [2] outputs OK',len(distinct), 'peak',peak,
          'attachment occurrences',attachments, 'deepest',depth)


def checks(m,trials,seed):
    r = replay(m,[0,3,0])
    s = replay(m,S_OPS)
    b = replay(m,[0,3,1])
    a = replay(m,[0,3])
    require(height(s)==7 and s.rows[-1]==[0,1,2,6,7] and s.rows[0][-1]==3, 'boundary')
    require(m.compare_patterns(r,s)<0 and m.compare_patterns(s,b)<0,'order')
    print('R',r.to_string())
    print('S',s.to_string())
    print('seventh row keys',[m._row_key(u,7) for u in (a,b,s)])
    # Confirm the special sixth row and its later return in the 65-row example.
    ops=json.loads((HERE/'cases.json').read_text('utf-8'))['Above65']
    done,states,_=m.reconstruct_pattern_list(ops,True)
    require(done==ops and len(ops)==174 and
            all(m._is_prefix(r,u) for u in states[3:]), 'prefix kept')
    parent=states[-2]
    require(parent.rows[-1]==[4,5,31] and parent.rows[0][-1]==1
            and parent.rows[30][:5]==[0,1,2,3,4] and parent.rows[0][29]==6
            and parent.rows[30][9]==29 and 29 not in parent.mask[30], 'return')
    f,*_=m._f(parent)
    require((f(3),f(4))==(3,5) and failures(m,states[-1])[0]==(5,4),
            'missing point')
    print('Above65, last controller',parent.rows[-1], '3,4 ->',f(3),f(4),
          'first hole', failures(m,states[-1])[0])
    require(not failures(m,s),'bad boundary')
    counts = Counter()
    def test(p):
        require(height(p)<200000, 'outside the intended finite test')
        require(not failures(m,p), 'bad',height(p))
        d = dissect(m,p)
        counts['inputs']+=1
        counts['max_height']=max(counts['max_height'],height(p))
        counts['max_depth']=max(counts['max_depth'],d['depth'])
        for key in ('attachments','nonempty','long_host','ordinary'):
            counts[key]+=d[key]

    test(r)
    for k in range(1,17):
        for src,expected in ((a,b),(b,s)):
            q,j=m._apply_number(src,k,True)
            require(j==k and m._is_prefix(expected,q) and q.mask[:8]==expected.mask,'initial prefix',k)
        v,j=m._apply_number(s,k,True)
        require(j==k,'start',k)
        if k==1:
            require(v.rows[-1]==[6,7] and v.rows[0][-1]==1,'S[1]')
        else:
            require(height(v)==6*k,'translated height',k)
            for t in range(k):
                for i in range(1,7):
                    idx=6*t+i
                    require(v.rows[idx]==[6*t+x for x in r.rows[i]] and
                            v.rows[0][idx-1]==r.rows[0][i-1] and not v.mask[idx], 'translated row',k,idx)
        test(v)
    for key,ops in json.loads((HERE/'cases.json').read_text('utf-8')).items():
        if not key.startswith('Above'):
            continue
        p = replay(m,ops)
        require(m.compare_patterns(s,p)<0 and m.compare_patterns(p,b)<0 and
                m._is_prefix(s,p) and p.mask[:8]==s.mask and failures(m,p), 'control',key)
        try:
            dissect(m,p)
        except InvariantError as e:
            print(key,'S < example < 031, first failure of decomposition',e.args[0])
        else:
            raise AssertionError(('outside input accepted',key))
    rng=Random(seed)
    for _ in range(trials):
        p=s
        for _ in range(rng.randint(8,21)):
            n=height(p)
            if not n or n>200:
                break
            k=rng.choice((0,1,1,1,2,2,2,3,4,5,6) if n<70 else (0,1,1,2,2,3))
            q,actual=m._apply_number(p,k,True)
            require(actual==(0 if p.is_succ() else k),'ordinary operation',n,k,actual)
            test(q)
            if height(q)>n and rng.randrange(5):
                end=rng.randint(n,min(height(q),230))
                if end<height(q):
                    while height(q)>end:
                        q.cut()
                    test(q)
            p=q
    print('OK',trials,'random paths, seed',seed,dict(counts))


if __name__=='__main__':
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--module',type=Path,default=DEFAULT_LIB)
    ap.add_argument('--trials',type=int,default=200)
    ap.add_argument('--seed',type=int,default=311)
    ap.add_argument('--historical',action='store_true')
    opts=ap.parse_args()
    lib=module(opts.module)
    checks(lib, opts.trials, opts.seed)
    if opts.historical:
        historical(lib)
