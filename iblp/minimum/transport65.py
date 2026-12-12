"""Test the proof's actual per-block colour assignments, not just existence."""
from argparse import ArgumentParser
from collections import Counter
from pathlib import Path
from random import Random
from bisect import bisect_left

from verify65 import DEFAULT, check, load, need, prefix, size, step, witness
from stress65 import jump


def active_at(out, g):
    a = []
    v = size(out)
    while v:
        if g[v] == 6:
            a.append(out.rows[v][-2])
        v = out.rows[v][-2]
    return a[::-1]


def red_b(data, y):
    red = data['views'][y][0]
    return {v for v in range(1, data['n']+1)
            if data['g'][v] == 5 and (data['seal'][v] or data['L'][v]==2) and red[v]}


def option(m, p, t, rng, stats):
    """Test some choices permitted by the proof beyond the default checker."""
    if not t['active']:
        return t
    choices = {y:red_b(t,y) for y in t['active']}
    y = rng.choice(t['active'])
    possible = [r for r in range(y+1, t['n']+1)
                if t['g'][r]==5 and (t['seal'][r] or t['L'][r]==2)
                and r not in choices[y]]
    if not possible:
        return t
    rng.shuffle(possible)
    for v in possible[:2]:
        choices[y].add(v)
        try:
            alt = check(p, t['g'], detail=True, choices=choices)
        except ValueError:
            choices[y].remove(v)
            continue
        stats['alternate choices'] += 1
        return alt
    return t


def scan(m, old, t, k):
    n = t['n']
    P = t['p'][n]
    v = old
    for _ in range(k-1):
        v = m._copy_full(v)
    v.cut()
    ob = [0]*n
    oi = list(range(n))
    g = t['g'][:n]
    starts = [{} for _ in range(k)]
    starts[0] = dict(enumerate(range(n)))
    record = {}
    for j in range(1, k):
        for r in range(P, n):
            a = len(g)
            starts[j][r] = a
            m._mark_completion(v, a, record)
            width = m._native_completion(v, a, record)+1
            ob.extend([j]*width)
            oi.extend([r]*width)
            g.extend([t['g'][r]]*width)
    need(m._pattern_equal(v, step(m,old,k)), 'scan mismatch')
    return v, g, ob, oi, starts


def verify_end(m, old, t, scan_data, end, stats):
    v,g,ob,oi,starts = scan_data
    out = prefix(m,v,end)
    last = ob[end]
    N = t['n']
    P = t['p'][N]
    anchors = active_at(out,g)
    options = {}
    selected = {}
    extended = oi[end]
    if t['hidden'][extended] and t['hidden'][extended]<N:
        extended = t['hidden'][extended]
    if t['seal'][extended] and t['seal'][extended]<N:
        extended = t['seal'][extended]
    # Find the new medium and sealed first vertices directly.
    units = set()
    for r in range(1,end+1):
        if g[r] != 5:
            continue
        l = out.rows[0][r-1]
        if len(out.rows[r]) == 2*l:
            units.add(out.rows[r][l+1])
    for y in anchors:
        b, Y = ob[y],oi[y]
        mode = 'low' if y<P else 'prior' if b<last else 'partial'
        stats[mode] += 1
        if mode=='partial':
            sub = check(prefix(m,old,extended),t['g'][:extended+1],detail=True)
            if Y not in t['active']:
                stats['re-entered inactive'] += 1
        else:
            sub = t
        need(Y in sub['active'], 'not active',Y,y,b,end)
        selected[y] = (mode,b,Y,sub)
        origin_red = red_b(sub,Y)
        options[y]={r for r in units if (mode=='low' or ob[r]==b) and oi[r] in origin_red}
    info=check(out,g[:end+1],detail=True,choices=options)
    stats['states'] += 1
    stats['views'] += len(anchors)+1
    stats['exceptions'] += len(info['exceptions'])
    stats['max active'] = max(stats['max active'], len(anchors))
    # Inspect the intervals on whole packets. Unsealing the cut staircase
    # changes b1's colour, so the interval check uses only complete blocks.
    if end!=size(v):
        return out,info
    a=t['a'][N]
    for Yp in (0,*anchors):
        mode,b,Y,sub = selected.get(Yp,('basic',-1,0,t))
        red, hot = info['views'][Yp]
        for j in range(1, last+1):
            sk = Y if (mode=='low' or j==b) else 0
            src = sub if sk else t
            before = src['views'][sk][0][:]
            # Open the last completed staircase of the input, if any.
            if t['hidden'][N] == N:
                before[old.rows[N][t['L'][N]+1]] = 1
            def addr(x):
                if x<a:
                    return x
                if x>=P:
                    return starts[j][x]
                z=old.rows[N]
                i=bisect_left(z,x)
                need(i<len(z) and z[i]==x, 'undefined')
                return starts[j-1][z[i+t['L'][N]]]
            for z in range(P,N):
                if t['hidden'][z] and t['hidden'][z]!=N:
                    continue
                i=addr(z)
                y=addr(t['q'][z])
                road=[]
                while i>y:
                    road.append(i)
                    i=info['q'][i]
                need(road and i==y,'edge',z,road,y)
                need(before[z]==red[road[-1]],'first edge',j,z,Yp,before[z],road)
                if len(road)>1:
                    stats['stretched']+=1
                    if t['g'][N]==6:
                        need(not any(red[x] for x in road),'J blue path',z,Yp,road)
                        stats['J high stretch']+=1
    return out,info


def exercise(m,p,t,k,rng,stats):
    try:
        sc=scan(m,p,t,k)
        n=size(p)
        length=size(sc[0])
        ends={length, rng.randint(n,length)}
        if sc[1][n-1]==6 or t['g'][-1]==6:
            ends.add(n)
        for end in sorted(ends):
            verify_end(m,p,t,sc,end,stats)
        stats['steps']+=1
    except Exception:
        print('failed input',p.to_string(),'k',k,flush=True)
        raise
    return sc[0]


def run(m, trials, seed, h, do_orbits):
    rng=Random(seed)
    u,_,_=witness(m)
    s=Counter()
    if do_orbits:
        for i in range(6,65):
            p=prefix(m,u,i)
            while not p.is_succ():
                t=option(m,p,check(p,detail=True),rng,s)
                exercise(m,p,t,2,rng,s)
                p=step(m,p,1)
        print('transport orbits',seed,dict(s),flush=True)
    s=Counter()
    for i in range(trials):
        p=prefix(m,u,rng.randint(6,64))
        for _ in range(rng.randint(3,10)):
            n=size(p)
            if n>h or p.is_succ():
                break
            if rng.randrange(10)==0:
                p,_=jump(m,p,rng)
                if p.is_succ():
                    break
            t=option(m,p,check(p,detail=True),rng,s)
            k=rng.choice([2,2,3,3,4] if n<h//2 else [2,2,3])
            q=exercise(m,p,t,k,rng,s)
            end=rng.randint(n,min(size(q),h))
            p=prefix(m,q,end)
    if trials:
        print('transport paths',trials,seed,h,dict(s),flush=True)


if __name__=='__main__':
    ap=ArgumentParser()
    ap.add_argument('--module',type=Path,default=DEFAULT)
    ap.add_argument('--orbits',action='store_true')
    ap.add_argument('--seed',type=int,default=6501)
    ap.add_argument('--height',type=int,default=108)
    ap.add_argument('--trials',type=int,default=150)
    args=ap.parse_args()
    run(load(args.module),args.trials,args.seed,args.height,args.orbits)
