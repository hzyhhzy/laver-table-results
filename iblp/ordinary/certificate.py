"""IBLP. Check the sufficient two-colour condition on a fixed, concrete pattern.

The condition concerns all single expansions and all their cuts. Failure of this
checker is NOT a bad pattern. A bad pattern must be checked by the original code.
"""
from collections import defaultdict, deque


def certificate(p):
    n = len(p.rows) - 1
    s = p.rows
    k = [0] + list(s[0])
    m = p.mask
    if len(k) != n+1 or len(m) != n+1:
        raise ValueError('row and step counts')
    q = [0]*(n+1)
    d = [0]*(n+1)
    pivot = [0]*(n+1)
    e = [0]*(n+1)
    stars = {}
    red, blue = {}, {}
    graph = defaultdict(list)
    broken = []

    def require(ok, *why):
        if not ok:
            raise ValueError(why)

    def child(a, r):
        require(a < r, 'strict ancestry', a, r)
        while q[r] > a:
            r = q[r]
        require(q[r] == a, 'ancestry', a, r)
        return r

    for r in range(1, n+1):
        u = s[r]
        d[r] = h = len(u)-k[r]
        require((k[r] == 1 and h in (1, 2)) or
                (k[r] >= 2 and h == k[r]) or
                (k[r] >= 3 and h == k[r]-1), 'shape', r)
        require(u[-1] == r and u[0] >= 0 and sorted(set(u)) == u, 'order', r)
        require(m[r].issubset(set(u[k[r]+1:-1])), 'star window', r)
        q[r], pivot[r], e[r] = u[-2], u[h-1], u[h]
        if q[r] < r-1:
            child(q[r], r-1)
        for j in range(1, len(u)):
            if j <= h:
                require(q[u[j]] == u[j-1], 'D or central gap', r, j)
            else:
                child(u[j-1], u[j])
        for b in sorted(m[r]):
            j = u.index(b)-k[r]
            x, y = u[j], u[j+1]
            tr = [b]
            while tr[-1] > x:
                tr.append(pivot[tr[-1]])
            require(len(tr) >= 2 and tr[-1] == x, 'trace', r, b)
            t = tr[-2]
            require(k[t] >= 2 and e[t] == y, 'alignment', r, b)
            stars[r,b] = (x, y, tr)

    for r in range(1, n+1):
        u, a, h, l = s[r], s[r][0], d[r], k[r]
        if k[q[r]] > 1:
            graph[r].append((e[q[r]], 'parent', r))
        if h == 1:
            continue
        red.setdefault(u[1], ('first edge', r))
        for j in range(1, h):
            x, y, z, b = u[j-1], u[j], u[j+1], u[l+j-1]
            if k[y] > 1 and a <= pivot[y]:
                blue.setdefault(e[y], ('min reaches pivot', r, y))
            if b not in m[r]:
                blue.setdefault(z, ('unmarked', r, b))
            else:
                tr = stars[r,b][2]
                fail = []
                for v, w in zip(tr, tr[1:-1]):
                    c = e[v]
                    if c >= v or q[c] != w or (c,w) not in stars or stars[c,w][0] < x:
                        fail.append(('p',r,b,v,w,c))
                for c in range(b+1, r+1):
                    if q[c] == b and ((c,b) not in stars or stars[c,b][0] < x):
                        fail.append(('q',r,b,c))
                if fail:
                    broken.extend(fail)
                    blue.setdefault(z, fail[0])
            if j < h-1:
                fy, fz = u[l+j], u[l+j+1]
                if q[fy] != b:
                    red.setdefault(z, ('image gap',r,j))
                graph[z].append((child(fy,fz),'image',r))

    todo = deque(blue)
    conflict = None
    while todo:
        v = todo.popleft()
        if v in red:
            conflict = (v,red[v],blue[v])
            break
        for w, kind, r in graph[v]:
            if w not in blue:
                blue[w] = ('from',v,kind,r)
                todo.append(w)
    return dict(ok=conflict is None, conflict=conflict, broken=broken,
                red=red, blue=blue, q=q, pivot=pivot, e=e, stars=stars)
