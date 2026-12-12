"""Check the sufficient conditions proposed for strict prefixes of U.

Only the public rows/mask representation is needed. No expansion function
or repository-local heuristic is used. Positions and vertices are 1-based.
"""
from bisect import bisect_left


class Invalid(ValueError):
    pass


def need(ok, *why):
    if not ok:
        raise Invalid(why)


def check(pattern, labels=None, detail=False, choices=None):
    """Check a single prefix. Optional choices maps each extra host Y to
    the exact set of red visible B small media and sealed first vertices.
    If omitted use the deterministic choice for the finite certificate.
    """
    s, m = pattern.rows, pattern.mask
    n = len(s) - 1
    need(n >= 0 and len(s[0]) == n and len(m) == n+1 and not m[0], 'header')
    L = [0] + list(s[0])

    def vec():
        return [0] * (n+1)

    a, p, e, q, H, d, depth, seal, hidden, g, owner, cold = (vec() for _ in range(12))
    kids = [[] for _ in range(n+1)]
    ancestors = [0]
    stars = {}
    hosts = {}
    first_closed = set()

    def path(lo, hi):
        """Vertices in (lo,hi], read backwards."""
        while hi > lo:
            yield hi
            hi = q[hi]
        need(hi == lo, 'not ancestor', lo, hi)

    def child(v, w):
        need(v < w, 'bad interval', v, w)
        while q[w] > v:
            w = q[w]
        need(q[w] == v, 'not ancestor', v, w)
        return w

    for r in range(1, n+1):
        u, l = s[r], L[r]
        k = d[r] = len(u)-l
        need(l == 1 and k in (1, 2) or k >= 2 and l >= 2 and k in (l-1, l),
             'type', r, k, l)
        need(u[0] >= 0 and u[-1] == r and sorted(set(u)) == u, 'row', r)
        a[r], p[r], e[r], H[r], q[r] = u[0], u[k-1], u[k], u[l], u[-2]
        while ancestors[-1] > q[r]:
            ancestors.pop()
        need(q[r] == ancestors[-1], 'preorder', r)
        ancestors.append(r)
        depth[r] = depth[q[r]] + 1
        kids[q[r]].append(r)
        for i in range(1, len(u)):
            if i <= k:
                need(q[u[i]] == u[i-1], 'gap', r, u[i-1], u[i])
            else:
                child(u[i-1], u[i])
        need(m[r] <= set(u[l+1:-1]), 'mask', r)
        for b in m[r]:
            j = bisect_left(u, b)-l
            x, y = u[j], u[j+1]
            need(L[b] >= 3 and d[b] == L[b]-1, 'not short', r, b)
            need(not (seal[b] or hidden[b]), 'exposed star', r, b)
            tr = [b]
            while tr[-1] > x:
                tr.append(p[tr[-1]])
            need(len(tr) >= 2 and tr[-1] == x, 'trace', r, b, x, tr)
            t = tr[-2]
            need(L[t] > 1 and e[t] == y, 'alignment', r, b, t, y)
            stars[r, b] = tuple(tr)
        if k == l and l >= 3:
            y = u[l+1]
            need(u[l+1:] == list(range(y, r+1)), 'staircase indices', r)
            need(m[r] == set(range(y, r)), 'staircase stars', r)
            for j, v in enumerate(range(y, r), 1):
                need(L[v] == j+2 and s[v] == u[:j+2]+u[l:l+j+1]
                     and m[v] == set(range(y, v)), 'staircase', r, v)
            need(r == n or s[r+1][-2] <= y, 'staircase exit', r)
            seal[y] = r
            for v in range(y+1, r+1):
                hidden[v] = r

    # Assign the original labels 1..5 and label 6 for a J row.
    for r in range(1, n+1):
        u, l, k = s[r], L[r], d[r]
        if hidden[r]:
            b = hidden[r]
            g[r] = g[s[b][L[b]+1]]
            cold[r] = cold[p[r]]
            owner[r] = H[r] if g[r] == 3 else owner[a[r]]
            continue
        need(not any(hidden[x] for x in u), 'hidden reference', r)
        if k == 1:
            g[r] = 1
        elif owner[u[1]] == a[r]:
            g[r] = 2 if l == 1 else 3
        elif l >= 2:
            g[r] = 5
        else:
            g[r] = 4 if cold[u[1]] else 6
        A = g[r] <= 3
        opens = k >= 3 or k == 2 and l == 3 and not seal[r]
        owner[r] = (H[r] if opens else a[r]) if A else owner[a[r]]
        cold[r] = int(k == 1 or g[r] == 3 and (k == 2 or cold[p[r]])
                      or g[r] == 5 and k == 2 and opens)
        if owner[r] == q[r]:
            need(cold[r], 'first colour', r)
        else:
            need(owner[q[r]] == owner[r], 'primary', r)
            if q[q[r]] == owner[r]:
                need(not cold[r], 'second colour', r)
        if not A:
            need(a[r] > 0 and depth[a[r]] - depth[owner[r]] >= 2, 'depth', r)
        end = r if l == 1 or seal[r] else child(e[r], r)
        if A:
            for v in path(a[r], end):
                need(owner[v] == a[r], 'A left', r, v)
            if k >= 3:
                for v in path(H[r], r):
                    need(owner[v] == H[r], 'A right', r, v)
        else:
            for v in path(a[r], r):
                need(owner[v] == owner[r], 'B/J interval', r, v)
            if g[r] != 6:
                for v in path(a[r], end):
                    need(bool(cold[v]) == (q[v] == a[r]), 'B left', r, v)
                if k >= 3:
                    for j in range(1, k):
                        v = u[l+j]
                        need(q[v] == u[l+j-1] and bool(cold[v]) == (j == 1),
                             'B right', r, j)
        if g[r] == 6:
            x, y = a[r], p[r]
            need(g[y] == 5 and (L[y] == 2 or seal[y]) and q[y] == x, 'J host', r)
            need(y not in first_closed, 'J siblings', r)
            hosts[r] = y
        else:
            first_closed.add(q[r])

    if labels is not None:
        need(list(labels) == g, 'label mismatch', labels, g)

    # Test the separation at every J ancestor, including the hidden vertices.
    open_j = []
    for r in range(1, n+1):
        while open_j and open_j[-1] > q[r]:
            open_j.pop()
        if open_j and a[r] < open_j[-1]:
            j = open_j[-1]
            need(g[r] == 3 and d[r]+1 == L[r] and e[r] < j <= H[r],
                 'crossing', r, j)
            k = bisect_left(open_j, a[r]+1)
            need(e[r] < open_j[k], 'outer crossing', r, open_j[k])
        if g[r] == 6:
            open_j.append(r)
    active = tuple(hosts[v] for v in ancestors if v in hosts)

    def marks_parent(w, v, x):
        return q[w] == v and (w, v) in stars and stars[w, v][-1] >= x

    views = {}
    exceptions = []
    for Y in (0, *active):
        red, hot = vec(), vec()
        for r in range(1, n+1):
            k, l, u = d[r], L[r], s[r]
            if k >= 3:
                red[r] = red[p[r]]
            elif g[r] == 5 and (seal[r] or l == 2):
                if Y and choices is not None:
                    red[r] = int(r in choices[Y])
                else:
                    red[r] = int(r == Y or hot[q[r]])
            else:
                red[r] = cold[r]
            hot[r] = int(l > 1 and red[e[r]])
            if not Y:
                need(red[r] == cold[r], 'cold recurrence', r)
            need(red[r] >= cold[r], 'monotonicity', Y, r)
            if r < Y:
                need(red[r] == cold[r], 'before selected host', Y, r)
            if g[r] == 6:
                need(not red[a[r]] and not hot[a[r]], 'host base', Y, r)
                need(red[p[r]] == (p[r] == Y), 'other host', Y, r)
            if g[r] <= 3:
                for v in u[1:k]:
                    need(not (g[v] == 5 and hot[v]), 'A source barrier', Y, r, v)
                if k >= 3:
                    for v in path(H[r], q[r]):
                        need(not (g[v] == 5 and hot[v]), 'A image barrier', Y, r, v)
            else:
                need(not (g[a[r]] == 5 and hot[a[r]]), 'B/J start', Y, r, a[r])
                for v in path(a[r], q[r]):
                    need(not (g[v] == 5 and hot[v]), 'B/J barrier', Y, r, v)
            if hidden[r]:
                continue
            if k >= 2 and g[r] != 6:
                need(red[u[1]], 'first source', Y, r)
            need(not hot[q[r]] or red[r], 'hot child', Y, r, q[r])
            for j in range(1, k):
                x, y, z = u[j-1:j+2]
                b, w = u[l+j-1:l+j+1]
                if k >= 3:
                    need(red[y] == red[child(b, w)], 'colour', Y, r, j)
                if not red[z]:
                    need(q[w] == b, 'blue', Y, r, j)
                    continue
                if b not in m[r]:
                    need(Y and r == n and j == k-1 and z == Y and k >= 3,
                         'red missing', Y, r, j, b)
                    exceptions.append((Y, r, j, b))
                    continue
                tr = stars[r, b]
                for v, t in zip(tr, tr[1:-1]):
                    need(e[v] < v and marks_parent(e[v], t, x), 'P', Y, r, b, v, t)
                for c in kids[b]:
                    if c > r:
                        break
                    need(marks_parent(c, b, x), 'Q', Y, r, b, c)
        if Y and choices is not None:
            need(set(choices[Y]) == {r for r in range(1, n+1)
                       if g[r] == 5 and (seal[r] or L[r] == 2) and red[r]},
                 'wrong choice domain', Y)
        if detail:
            views[Y] = (red, hot)

    result = dict(n=n, active=active, exceptions=exceptions, J=len(hosts), g=g)
    if detail:
        result.update(a=a, q=q, p=p, e=e, H=H, L=L, d=d, hidden=hidden,
                      seal=seal, cold=cold, views=views, stars=stars, owner=owner)
    return result
