"""Finite checker for the hypotheses of proof.zh-CN.md. Standard library only.

Pass a Pattern with rows and mask as in iblp.py. The checker is independent
of the expansion code. It does not certify reachability or reject bad patterns
by itself. A failure says that one of the sufficient hypotheses was not met.
"""
from bisect import bisect_left


class InvariantError(ValueError):
    pass


def require(value, *info):
    if not value:
        raise InvariantError(info)


def inspect_pattern(p, labels=None):
    s, m = p.rows, p.mask
    n = len(s)-1
    require(n >= 0 and len(s[0]) == n and len(m) == n+1 and not m[0], 'header')
    if labels is not None:
        require(len(labels) == n+1, 'label count')
    k = [0] + list(s[0])

    def zeros():
        return [0]*(n+1)

    a, q, pivot, e, h, d = [zeros() for _ in range(6)]
    depth, seal, hidden, origin, owner, red = [zeros() for _ in range(6)]
    traces = {}
    broken = []
    hot = []
    children = [[] for _ in range(n+1)]

    def path_after(start, end):
        v = end
        while v > start:
            yield v
            v = q[v]
        require(v == start, 'not ancestor', start, end)

    def child(start, end):
        require(start < end, 'strict ancestor', start, end)
        v = end
        while q[v] > start:
            v = q[v]
        require(q[v] == start, 'not ancestor', start, end)
        return v

    def trace(r, j):
        u = s[r]
        x, b = u[j-k[r]], u[j]
        result = [b]
        while result[-1] > x:
            result.append(pivot[result[-1]])
        require(len(result) > 1 and result[-1] == x, 'inexact trace', r, b, x)
        t = result[-2]
        require(k[t] >= 2 and e[t] == u[j-k[r]+1], 'alignment', r, b, t)
        return tuple(result)

    for r in range(1, n+1):
        u = s[r]
        l = k[r]
        d[r] = f = len(u)-l
        require((l == 1 and f in (1, 2)) or (l >= 2 and f == l) or
                (l >= 3 and f == l-1), 'shape', r, f, l)
        require(u[-1] == r and u[0] >= 0 and u == sorted(set(u)), 'points', r)
        a[r], q[r], pivot[r], e[r], h[r] = u[0], u[-2], u[f-1], u[f], u[l]
        children[q[r]].append(r)
        depth[r] = depth[q[r]]+1
        if q[r] < r-1:
            child(q[r], r-1)
        for j in range(1, len(u)):
            if j <= f:
                require(q[u[j]] == u[j-1], 'source/central gap', r, j)
            else:
                child(u[j-1], u[j])
        require(m[r] <= set(u[l+1:-1]), 'star position', r)
        for b in sorted(m[r]):
            require(k[b] >= 3 and d[b] == k[b]-1, 'head type', r, b)
            require(not seal[b] and not hidden[b], 'export from staircase', r, b)
            traces[r,b] = trace(r, bisect_left(u, b))
        if f == l and l >= 3:
            x = u[l+1]
            require(u[l+1:] == list(range(x,r+1)), 'staircase numbers', r)
            require(m[r] == set(range(x,r)), 'staircase stars', r)
            for j, t in enumerate(range(x,r), 1):
                require(k[t] == j+2 and s[t] == u[:j+2]+u[l:l+j+1]
                        and m[t] == set(range(x,t)), 'staircase row', r, t)
            require(r == n or s[r+1][-2] <= x, 'staircase return', r)
            seal[x] = r
            for t in range(x+1,r+1):
                hidden[t] = r

    def marks_parent(v, b, threshold):
        return (v,b) in traces and q[v] == b and traces[v,b][-1] >= threshold

    for r in range(1,n+1):
        u, l, f = s[r], k[r], d[r]
        if hidden[r]:
            first = s[hidden[r]][k[hidden[r]]+1]
            origin[r] = origin[first]
            red[r] = red[pivot[r]]
            owner[r] = h[r] if origin[r] == 3 else owner[a[r]]
            if labels is not None:
                require(labels[r] == origin[r], 'staircase origin', r)
            continue

        require(not any(hidden[x] for x in u), 'hidden point', r)
        # A first source edge starts its primary interval. A B edge is strictly
        # inside such an interval. Thus provenance can be inferred without a log.
        group_a = f == 1 or owner[u[1]] == a[r]
        if f == 1:
            origin[r] = 1
        elif group_a:
            origin[r] = 2 if l == 1 else 3
        else:
            origin[r] = 4 if l == 1 else 5
        if labels is not None:
            require(labels[r] == origin[r], 'origin', r, origin[r], labels[r])

        opens = f >= 3 or (f == 2 and l == 3 and not seal[r])
        owner[r] = (h[r] if opens else a[r]) if group_a else owner[a[r]]
        red[r] = int(f == 1 or (group_a and l > 1 and (f == 2 or red[pivot[r]])) or
                     (not group_a and l == 3 and f == 2 and not seal[r]))
        if q[r] == owner[r]:
            require(red[r], 'first edge', r)
        else:
            require(owner[q[r]] == owner[r], 'primary interval', r)
            if q[q[r]] == owner[r]:
                require(not red[r], 'second edge', r)
        if k[q[r]] > 1 and red[e[q[r]]]:
            require(red[r], 'child of hot row', r, q[r])
        if l > 1 and red[e[r]]:
            hot.append(r)
        z = r if l == 1 or seal[r] else child(e[r],r)
        if group_a:
            for y in path_after(a[r], z):
                require(owner[y] == a[r], 'A left', r, y)
            if f >= 3:
                for y in path_after(h[r], r):
                    require(owner[y] == h[r], 'A right', r, y)
        else:
            require(depth[a[r]]-depth[owner[a[r]]] >= 2, 'B start', r)
            for y in path_after(a[r],r):
                require(owner[y] == owner[a[r]], 'B interval', r, y)
            for y in path_after(a[r],z):
                require(bool(red[y]) == (q[y] == a[r]), 'B left', r, y)
            if f >= 3:
                for j in range(1,f):
                    y = u[j+l]
                    require(q[y] == u[j+l-1] and bool(red[y]) == (j == 1), 'B right', r, y)

        for j in range(1,f):
            x,y,z = u[j-1:j+2]
            b,w = u[l+j-1:l+j+1]
            if k[y] > 1 and red[e[y]]:
                require(a[r] > pivot[y], 'hot barrier', r, y)
            if f >= 3:
                require(red[y] == red[child(b,w)], 'image colour', r, y)
            if not red[z]:
                require(q[w] == b, 'blue gap', r, y)
            else:
                require(b in m[r], 'unmarked red', r, b)
            if b not in m[r]:
                continue
            tr = traces[r,b]
            for v,t in zip(tr, tr[1:-1]):
                if e[v] >= v or not marks_parent(e[v],t,x):
                    require(not red[z], 'P', r, v, t)
                    broken.append(('P',r,b,v,t,e[v]))
            for c in children[b]:
                if c > r:
                    break
                if not marks_parent(c,b,x):
                    require(not red[z], 'Q', r, b, c)
                    broken.append(('Q',r,b,c))

    return dict(height=n, origin=origin, q=q, pivot=pivot, e=e, H=h, owner=owner,
                red=red, seal=seal, hidden=hidden, hot=hot, broken=broken, traces=traces)
