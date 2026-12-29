"""Branching Laver Table Yarn. A mathematical definition for n >= 0.

BLTY(n, x) starts at mark n and position x. BLTY(n) takes x = n.
The arguments are natural numbers. Row and column indices in f
use representatives 0,...,m-1. Use check.py for bounded computations.
"""

from itertools import count


def BLTY(n, x=None):
    if x is None:
        x = n

    def f(a, b):
        if a == 0 or b == 0:
            return b
        return f(f(a, b - 1), (a + 1) % m)

    for s in count(x + 1):
        m = 2**s
        w, y = [(1, n)], 2**x
        while y and y % 2 == 0:
            w = [(a, k) for a, d in w for k in range(max(0, d - 1), d + 1)]
            for i, (a, _) in enumerate(w):
                r = f(a, (f(a, a) - 1) % m)
                w[i:] = [(f(r, u), k) for u, k in w[i:]]
                y = f(r, y)
            y //= 2
        if y:
            return s
