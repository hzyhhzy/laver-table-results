"""Small independent check of the choice of red B sites at every start prefix."""
from argparse import ArgumentParser
from collections import Counter
from itertools import product
from pathlib import Path

from verify65 import DEFAULT, Invalid, check, load, need, prefix, witness


def forced(p, info, y):
    n = info['n']
    arcs = [set() for _ in range(n+1)]
    q, e, piv = (info[k] for k in ('q', 'e', 'p'))
    red = {i for i in range(1,n+1) if info['cold'][i]} | {y}

    def same(a, b):
        arcs[a].add(b)
        arcs[b].add(a)

    for v in range(1, n+1):
        k = info['d'][v]
        if k >= 3:
            same(v, piv[v])
        if info['hidden'][v]:
            continue
        if info['L'][q[v]] >= 2:
            arcs[e[q[v]]].add(v)
        if k >= 3:
            u = p.rows[v]
            l = info['L'][v]
            for j in range(1,k):
                b, w = u[l+j-1:l+j+1]
                while q[w] > b:
                    w = q[w]
                need(q[w] == b,'path', v,j)
                same(u[j],w)
    todo = list(red)
    while todo:
        v = todo.pop()
        for w in arcs[v]-red:
            red.add(w)
            todo.append(w)
    return red


def run(m):
    u, _, _ = witness(m)
    labels = check(prefix(m,u,64))['g']
    counts = Counter()
    for i in range(65):
        p = prefix(m,u,i)
        t = check(p,labels[:i+1],detail=True)
        if not t['active']:
            continue
        y, = t['active']
        sites = [v for v in range(1,i+1) if t['g'][v]==5
                 and (t['L'][v]==2 or t['seal'][v])]
        closure = forced(p,t,y)
        default = {v for v in range(1,i+1) if t['views'][y][0][v]}
        need(default == closure,'deterministic choice',i)
        accepted = []
        for bits in product((0,1),repeat=len(sites)):
            sel = {v for v,bit in zip(sites,bits) if bit}
            counts['assignments']+=1
            try:
                c=check(p,labels[:i+1],detail=True,choices={y:sel})
            except Invalid:
                continue
            accepted.append({v for v in range(1,i+1) if c['views'][y][0][v]})
        need(accepted and closure in accepted and set.intersection(*accepted)==closure,
             'least red set',i)
        counts['prefixes']+=1
        counts['accepted']+=len(accepted)
        counts['unique']+=int(len(accepted)==1)
        print(i,y,','.join(map(str,sites)),','.join(map(str,sorted(closure.intersection(sites)))),
              len(accepted),2**len(sites))
    print('OK',dict(counts))


if __name__=='__main__':
    ap=ArgumentParser()
    ap.add_argument('--module',type=Path,default=DEFAULT)
    run(load(ap.parse_args().module))
