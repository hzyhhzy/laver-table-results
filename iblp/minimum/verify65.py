"""Finite part of the proposed proof. Run with Python 3; no packages needed."""
from argparse import ArgumentParser
from collections import Counter
from hashlib import sha256
from importlib.util import spec_from_file_location, module_from_spec
from pathlib import Path

from criterion import Invalid, need, check


HERE = Path(__file__).resolve().parent
DEFAULT = HERE.parent / "code" / "iblp_original.py"
SHA = 'b8ffa27818ba6104dbb8fd110581c9898930ebf29e00b2c50065b0bbf7a137a3'
ROUTE = [(0,1),(3,1),(1,1),(2,1),(0,3),(2,1),(0,4),(3,1),(1,3),
         (2,1),(0,17),(2,1),(1,2),(2,1),(0,26),(1,109),(2,1)]


def load(path=DEFAULT):
    digest = sha256(path.read_bytes()).hexdigest()
    need(digest == SHA, 'unknown original module', digest)
    spec = spec_from_file_location('original_iblp', path)
    m = module_from_spec(spec)
    spec.loader.exec_module(m)
    return m


def size(u):
    return len(u.rows)-1


def prefix(m, u, r):
    need(0 <= r <= size(u), 'prefix size', r)
    return m.Pattern([u.rows[0][:r]] + u.rows[1:r+1], u.mask[:r+1])


def eqrow(u, v, r):
    return (u.rows[0][r-1] == v.rows[0][r-1] and
            u.rows[r] == v.rows[r] and u.mask[r] == v.mask[r])


def proper(m, p, u):
    return size(p) < size(u) and m._pattern_equal(p, prefix(m, u, size(p)))


def step(m, p, k):
    v, actual = m._apply_number(p, k, True)
    need(actual == (0 if p.is_succ() or p.is_zero() else k), 'fallback', k)
    need(size(v) < 200000, 'test outside trace bound')
    return v


def witness(m):
    word = [k for k, count in ROUTE for _ in range(count)]
    done, hist, _ = m.reconstruct_pattern_list(word, True)
    need(word == done and len(word) == 174, 'bad route')
    u = hist[-1]
    expected = ''.join((HERE/'U.txt').read_text(encoding='utf-8').split())
    need(size(u) == 65 and u.to_string() == expected, 'wrong witness')
    need(max(map(size, hist)) < 200000, 'trace safety')
    f, _, _, _, _, p, a = m._f(u)
    need((a, p) == (0, 5) and 4 in u.rows[5] and f(4) is None, 'wrong missing point')
    for fn in (m._copy_full, m._copy_one_top_row_replace_last):
        try:
            fn(u)
        except RuntimeError as ex:
            need(str(ex) == 'copy undefined', 'unexpected exception', ex)
        else:
            raise Invalid('copy succeeded')
    return u, word, hist


def route_check(m, u, word, hist):
    data = []
    small = []
    for j, (p, k) in enumerate(zip(hist, word)):
        n = size(p)
        i = next((i for i in range(1, min(n, 65)+1) if not eqrow(p, u, i)), None)
        need(i is not None and m._row_key(p, i) > m._row_key(u, i),
             'prefix or key tie', j, n, i)
        need(m.compare_patterns(p, u) > 0, 'order', j)
        need(not p.is_zero() and not p.is_succ(), 'nonlimit', j)
        need((i < n if k == 0 else i == n), 'wrong direction', j, k, i, n)
        need(size(m._copy_full(p)) >= n, 'undefined history', j)
        if not k:
            need(m._pattern_equal(hist[j+1], prefix(m, p, n-1)), 'cut step')
        else:
            for b in range(k):
                v = step(m, p, b)
                need(proper(m, v, u), 'side branch', j, b)
                if b:
                    small.append((j, b, size(v)))
        data.append((j, n, i, k))
    print('route', len(data), 'cuts', word.count(0), 'peak', max(map(size, hist)),
          'positive alternatives (steps already taken, choice, prefix length)', small)
    return data


def prefixes_check(m, u):
    views = Counter()
    exceptions = []
    labels = check(prefix(m, u, 64))['g']
    for r in range(65):
        p = prefix(m, u, r)
        d = check(p, labels[:r+1], detail=True)
        if r and not p.is_succ():
            m._copy_full(p)
        views[d['active']] += 1
        exceptions.extend(d['exceptions'])
    need(views == {():8, (5,):25, (31,):32}, 'active sets', views)
    need(exceptions == [(5, 30, 4, 29)], 'exception list', exceptions)
    print('strict prefixes', sum(views.values()), 'active hosts', dict(views),
          'exceptions (host,row,pair,head)', exceptions)
    print('labels in order', ''.join(map(str, labels[1:])))
    try:
        check(u)
    except Invalid as ex:
        need(ex.args[0] == ('gap', 65, 3, 5), 'other failure', ex)
        print('U', ex.args[0], 'copy undefined on row 5 point 4')
    else:
        raise Invalid('unexpectedly accepted U')


def main():
    ap = ArgumentParser()
    ap.add_argument('--module', type=Path, default=DEFAULT)
    ap.add_argument('--table', action='store_true')
    args = ap.parse_args()
    m = load(args.module)
    print('sha256', SHA)
    u, word, hist = witness(m)
    table = route_check(m, u, word, hist)
    prefixes_check(m, u)
    if args.table:
        print('step-before, height, first-different-row, next-operation')
        for record in table:
            print(*record, sep=',')
    print('OK finite checks only')


if __name__ == '__main__':
    main()
