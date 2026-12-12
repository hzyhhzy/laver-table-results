"""Falsification tests only. No bounds from here enter the argument."""
from argparse import ArgumentParser
from collections import Counter
from random import Random
from pathlib import Path

from verify65 import DEFAULT, check, load, need, prefix, size, step, witness


def audit_step(m, s, k, info, counts):
    """Check the actual scan, the inherited labels and B behaviour in ordinary blocks."""
    n = size(s)
    v = step(m, s, k)
    labels = info['g']
    if not n or not k or s.is_succ():
        return v, labels[:max(1,n)]
    P = info['p'][n]
    if k == 1:
        return v, labels[:n] + [labels[P]]
    is_j = labels[n] == 6
    counts['J controls' if is_j else 'ordinary controls'] += 1
    result = labels[:n]
    t = s
    for _ in range(k-1):
        t = m._copy_full(t)
    t.cut()
    r, records = n, {}
    for j in range(1, k):
        for i in range(P, n):
            l = t.rows[0][r-1]
            m._mark_completion(t, r, records)
            add = t.rows[0][r-1]-l
            g = m._native_completion(t, r, records)
            if labels[i] in (4, 5, 6) and not is_j:
                need(not (add or g), 'ordinary B changed', j, i, add, g)
            counts['native'] += g
            counts['marked'] += add
            if is_j:
                counts['J native'] += g
                counts['J marked'] += add
                if add and labels[i] == 5:
                    counts['J marked B'] += add
            result.extend([labels[i]] * (g+1))
            r += g+1
    need(m._pattern_equal(t, v) and r == size(v)+1, 'scan mismatch')
    return v, result


def examine(m, p, counts, labels=None):
    data = check(p, labels, detail=True)
    counts['checked'] += 1
    counts['rows'] += size(p)
    counts['max height'] = max(counts['max height'], size(p))
    counts['max active'] = max(counts['max active'], len(data['active']))
    counts['views'] += len(data['views'])
    counts['exceptions'] += len(data['exceptions'])
    if not (p.is_succ() or p.is_zero()):
        m._copy_full(p)
    return data


def orbits(m, u, counts):
    for r in range(6, 65):
        p = prefix(m, u, r)
        while not p.is_succ():
            data = examine(m, p, counts)
            w, labels = audit_step(m, p, 2, data, counts)
            examine(m, w, counts, labels)
            p = step(m, p, 1)
            counts['orbit positions'] += 1


def jump(m, p, rng):
    # Move to ancestor controllers already present on this path. We still
    # execute every actual [1], and test the result before any expansion.
    n = size(p)
    pos = p.rows[-1][-2]
    candidates = set()
    while pos > 0:
        if p.rows[0][pos-1] == 1 and len(p.rows[pos]) == 3:
            candidates.add((p.rows[pos][0], p.rows[pos][1]))
        pos = p.rows[pos][-2]
    if not candidates:
        return p, 0
    goal = rng.choice(sorted(candidates))
    for j in range(1, 257):
        if p.is_succ():
            return p, j-1
        p = step(m, p, 1)
        if p.rows[0][-1] == 1 and p.rows[-1] == [*goal, n]:
            return p, j
    return p, 256


def random_paths(m, u, counts, trials, seed, h):
    rng = Random(seed)
    for i in range(trials):
        r = rng.randint(6,64)
        p = prefix(m, u, r)
        history = []
        try:
            data = examine(m, p, counts)
            for _ in range(rng.randint(4,16)):
                n = size(p)
                if p.is_zero() or p.is_succ() or n > h:
                    break
                if rng.randrange(12) == 0:
                    p, length = jump(m, p, rng)
                    history.append((1,length))
                    if p.is_succ():
                        break
                    data = examine(m, p, counts)
                k = rng.choice((1,1,2,2,2,3,3,4,5) if n < h//3 else (1,1,2,2,3))
                history.append((k,1))
                w, labels = audit_step(m, p, k, data, counts)
                data = examine(m, w, counts, labels)
                p = w
                if size(w) > n and rng.randrange(6):
                    end = rng.randint(n,min(h, size(w)))
                    if end < size(w):
                        p = prefix(m, w, end)
                        history.append((0,size(w)-end))
                        data = examine(m, p, counts, labels[:end+1])
        except Exception:
            print('failure',i,seed,r,history)
            raise


if __name__ == '__main__':
    ap = ArgumentParser()
    ap.add_argument('--module', type=Path, default=DEFAULT)
    ap.add_argument('--seed', type=int, default=65031)
    ap.add_argument('--trials', type=int, default=0)
    ap.add_argument('--height', type=int, default=140)
    ap.add_argument('--orbits', action='store_true')
    a = ap.parse_args()
    lib = load(a.module)
    u, _, _ = witness(lib)
    if a.orbits:
        totals = Counter()
        orbits(lib, u, totals)
        print('orbits', dict(totals), flush=True)
    if a.trials:
        totals = Counter()
        random_paths(lib, u, totals, a.trials, a.seed, a.height)
        print('trials', a.trials, a.seed, a.height, dict(totals), flush=True)
