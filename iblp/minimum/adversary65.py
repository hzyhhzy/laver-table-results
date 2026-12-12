"""Try to falsify closure on constructed inputs. Does not assert reachability.

Only the strict prefixes of U in this script have a known standard origin.
Use --mode 0 for one extra row above each, --mode 1 for random continuations.
"""
from argparse import ArgumentParser
from collections import Counter
from pathlib import Path
from random import Random

from verify65 import DEFAULT, Invalid, check, load, need, prefix, size, witness
from stress65 import audit_step


def candidates(m, base, t, max_option=6):
    n = size(base)+1
    s = base.rows
    q, piv, cold, e, d, L = (t[k] for k in ('q', 'p', 'cold', 'e', 'd', 'L'))
    path = [n-1]
    while path[-1]:
        path.append(q[path[-1]])
    path.reverse()

    def ok_star(b, x, y):
        if L[b] < 3 or d[b] != L[b]-1 or t['seal'][b] or t['hidden'][b]:
            return False
        v = b
        while v > x and piv[v] > x:
            v = piv[v]
        return v > x and piv[v] == x and L[v] > 1 and e[v] == y

    # For a short row, choose the image segment backwards, beginning at n.
    def paths(u, j, right, end, fixed, opt):
        if not j:
            full = u + right
            masks = [set(fixed)]
            for x in opt[:max_option]:
                masks.extend([c | {x} for c in masks])
            if len(opt)>max_option:
                masks.append(set(fixed+opt))
            for marks in masks:
                yield full, len(u), marks
            return
        x, y, z = u[j-1:j+2]
        # The first j-1 positions of the image must still fit after e.
        last = end-1
        first = index[u[-1]] + j
        forced = cold[z]
        if not forced or right == [n]:
            first = max(first, last)
        for k in range(last, first-1, -1):
            b = path[k]
            if len(u) >= 4 and len(right)>1 and cold[path[k+1]] != cold[y]:
                continue
            mark = j>1 and ok_star(b, x, y)
            if forced and not mark:
                continue
            yield from paths(u, j-1, [b]+right, k,
                             fixed+([b] if forced else []),
                             opt+([b] if mark and not forced else []))

    def rows():
        for j in range(len(path)):
            b = path[j]
            if t['hidden'][b]:
                continue
            yield [b,n], 1, set()
            if j:
                yield path[j-1:j+1]+[n], 1, set()
            if j>=2:
                yield path[j-2:j+1]+[n], 2, set()
            for start in range(0,j-2):
                if not cold[path[start+1]] or cold[path[start+2]]:
                    continue
                for k in range(2,(j-start+2)//2+1):
                    u = path[start:start+k+1]
                    yield from paths(u,k-1,[n],j+1,[],[])
        # The preceding row of a completed medium staircase determines its top.
        if n>1 and L[-1] >= 3 and d[-1] == L[-1]-1:
            yield s[-1]+[n], L[-1], base.mask[-1]|{n-1}

    index = {x:i for i,x in enumerate(path)}
    for u, l, star in rows():
        v = m.Pattern([s[0]+[l]]+s[1:]+[u], base.mask+[star])
        try:
            info = check(v,detail=True)
        except Invalid:
            continue
        need(info['g'][:-1] == t['g'], 'earlier labels changed')
        yield v, info


def probe(m, b, t, k, rng, allcuts, counts):
    counts['inputs'] += 1
    counts['type'+str(t['g'][-1])] += 1
    try:
        w, labels = audit_step(m,b,k,t,counts)
        cuts = {size(b), size(w)}
        if allcuts:
            cuts.update(range(size(b),size(w)+1))
        elif size(w)>size(b):
            cuts.add(rng.randint(size(b),size(w)))
        for end in sorted(cuts):
            p = prefix(m,w,end)
            try:
                check(p,labels[:end+1])
            except Invalid:
                print('fail-length',end,'of',size(w),'new',p.to_string(),flush=True)
                raise
            counts['outputs'] += 1
    except Exception:
        print('source',b.to_string(),'k',k,flush=True)
        raise
    return w, labels


def main():
    ap=ArgumentParser()
    ap.add_argument('--module', type=Path, default=DEFAULT)
    ap.add_argument('--start',type=int, default=0)
    ap.add_argument('--stop', type=int, default=65)
    ap.add_argument('--k',type=int, default=3)
    ap.add_argument('--allcuts', action='store_true')
    ap.add_argument('--seed',type=int,default=7065)
    ap.add_argument('--mode',type=int,default=0)
    ap.add_argument('--walks',type=int,default=1)
    ap.add_argument('--depth',type=int,default=5)
    args=ap.parse_args()
    m=load(args.module)
    u,_,_=witness(m)
    rng=Random(args.seed)
    counts=Counter()
    for i in range(args.start,args.stop):
        b=prefix(m,u,i)
        t=check(b, detail=True)
        if not args.mode:
            for p,info in candidates(m,b,t):
                if p.is_succ():
                    continue
                probe(m,p,info,args.k,rng,args.allcuts,counts)
        else:
            for _ in range(args.walks):
                x,xt=b,t
                for j in range(args.depth):
                    options=list(candidates(m,x,xt))
                    if not options:
                        break
                    p,info=rng.choices(options,weights=[
                        (12 if z[1]['g'][-1]==6 else
                         0.2 if z[1]['g'][-1]==1 else
                         3 if z[1]['g'][-1] in (5,4) else 1) *
                        (1 + len(z[0].mask[-1])) *
                        (1+len(z[1]['active']))**2 for z in options])[0]
                    if not p.is_succ():
                        w,lab=probe(m,p,info,args.k,rng,args.allcuts,counts)
                        if size(p)<60 and rng.randrange(6)==0:
                            q=prefix(m,w,rng.randint(size(p),min(65,size(w))))
                            # In this mode certify all new retained prefixes.
                            for r in range(size(p),size(q)+1):
                                check(prefix(m,q,r),lab[:r+1])
                            p,info=q,check(q,detail=True)
                    x,xt=p,info
        if i%5==4 or i==args.stop-1:
            print('through',i,'inputs',counts['inputs'],'outputs',counts['outputs'],flush=True)
    print('OK synthetic',vars(args),dict(counts))
if __name__=='__main__':
    main()
