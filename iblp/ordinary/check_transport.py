"""Check individual claims about each copy against the original iblp.py.

Uses the same CLI as verify.py. All addresses come from the actual scan.
No artificial completion limit is substituted for the algorithm.
"""
from bisect import bisect_left
from collections import Counter

from invariant import inspect_pattern, require
from verify import height, main

stats = Counter()


def path(q, x, y):
    chain = []
    while y > x:
        chain.append(y)
        y = q[y]
    require(y == x, 'unrelated', x, chain)
    chain.reverse()
    return chain


def audit(m, p, labels, out, more, number, starts, record):
    n = height(p)
    if labels[-1] == 6:
        return
    s = p.rows
    prefix = p.clone()
    prefix.cut()
    old = inspect_pattern(prefix, labels[:-1])
    whole = inspect_pattern(p, labels)
    new = inspect_pattern(out, more)
    q, P = whole['q'], whole['pivot'][n]
    a, c, l = s[n][0], s[n], s[0][-1]
    color = old['red'] + [whole['red'][n]]
    q2, col2 = new['q'], new['red']
    limit = height(out)
    children = [[] for _ in range(limit+1)]
    for i in range(1,limit+1):
        children[q2[i]].append(i)

    def relay(r, b, x):
        tr = new['traces'][r,b]
        require(tr[-1] == x, 'new threshold', r, b, x)
        for v, w in zip(tr,tr[1:-1]):
            y = new['e'][v]
            require(y < v and q2[y] == w and (y,w) in new['traces'] and
                    new['traces'][y,w][-1] >= x, 'new P', r, b, y)
        for y in children[b]:
            if y > r:
                break
            require((y,b) in new['traces'] and new['traces'][y,b][-1] >= x,
                    'new Q', r, b, y)

    for j in range(1, number):
        stats['blocks'] += 1

        def phi(x):
            if x < a:
                return x
            if x >= P:
                return starts[j,x]
            u = bisect_left(c,x)
            require(c[u] == x, 'map domain', j, x)
            b = c[u+l]
            return b if j == 1 else starts[j-1,b]

        for v in c[:len(c)-l-1]:
            if not v:
                continue
            z = path(q2,phi(q[v]),phi(v))
            require(col2[z[0]] == color[v], 'first middle', j,v,z)
            stats['middle'] += 1

        for r in range(P,n):
            u = s[r]
            h = starts[j,r]
            k = s[0][r-1]
            d = len(u)-k
            stats['families'] += 1
            if not old['hidden'][r]:
                z = path(q2,phi(q[r]),h)
                require(col2[z[0]] == color[r], 'first upper', j,r,z)
                require(new['owner'][h] == phi(old['owner'][r]), 'owner', j,r,h)
                for v in z:
                    require(new['owner'][v] == new['owner'][h], 'owner path', j,r,v)
                stats['rewired'] += int(len(z)>1)

            w = sorted(record.get(h,()))
            require(new['H'][h] == phi(whole['H'][r]), 'H', j,r,h)
            if k > 1:
                mid = path(q2,phi(u[d-1]),phi(u[d]))
                require(mid[:-1] == w, 'central interval', j,r,h,w,mid)
                for i,v in enumerate(mid):
                    require(new['pivot'][h+i] == (mid[i-1] if i else phi(u[d-1]))
                            and new['e'][h+i] == v, 'family', j,r,h+i)
            if labels[r] >= 4:
                require(not w, 'B native', j,r,h)
                stats['B'] += 1
            stats['native'] += bool(w)
            stats['inserted'] += len(w)

            v = out.rows[h]
            L = out.rows[0][h-1]
            for i in range(1,d):
                x,y,z = u[i-1:i+2]
                b = u[k+i-1]
                left = path(q2,phi(x),phi(y))
                active = color[z]
                stats['source_edges'] += 1
                if not active:
                    require(len(left)==1, 'blue opening', j,r,x,y)
                if len(left)>1:
                    stats['filled'] += 1
                if b in p.mask[r] and phi(b) not in out.mask[h]:
                    require(not active, 'red star lost', j,r,b)
                    stats['lost_blue'] += 1
                if active:
                    stats['red'] += 1
                    if whole['traces'][r,b][-2] < P:
                        stats['red_low'] += 1
                        tr = whole['traces'][r,b]
                        first = next(t for t in tr if t<P)
                        if first >= a:
                            stats['red_mixed'] += 1
                for u0,x2 in enumerate([phi(x)]+left[:-1]):
                    b2 = phi(b)+u0
                    i0 = bisect_left(v,x2)
                    require(v[i0] == x2 and v[i0+L] == b2, 'pair', r,h,x2,b2)
                    if active:
                        require(b2 in out.mask[h], 'red witness', j,r,b,b2)
                        relay(h,b2,x2)
                    if u0:
                        require(col2[b2] == col2[x2], 'subdivision colour', r,b2,x2)


if __name__ == '__main__':
    main(audit)
    print('Transport OK', dict(stats))
