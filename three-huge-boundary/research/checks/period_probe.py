"""Check the one-level test in note 49 on A_2 through A_17.

Use positive row numbers with the last row represented by 0.
This is a bounded experiment. It does not assume that q(5) exists.
"""
from small import table, v


def profile(mul, s):
    """Compute i -> a(i), i < s, and the log period, in A_s."""
    n = 1 << s
    images = [[min(s, v(mul(a, 1 << i) % n)) for i in range(s)]
              for a in range(n)]
    log_period = [next((i for i, y in enumerate(row) if y == s), s)
                  for row in images]
    return images, log_period


def test(mul, s):
    n = 1 << s
    images, log_period = profile(mul, s)
    # D[p] = (b,i) with 0 < b < 2^p, b(i) = p in A_(p+1).
    edges = [[(b, i) for b in range(1, 1 << p) for i in range(p)
              if images[b][i] == p] for p in range(s)]
    predicted = set()
    actual = set()
    switch_errors = []
    for a in range(n - 1, 0, -1):
        p = log_period[a]
        # Uses no bit at position s or higher.
        if all((c := mul(a, b) % n) in predicted and
               log_period[c] == images[a][i] for b, i in edges[p]):
            predicted.add(a)
        if mul(a, 1 << p) % (2*n) == n:
            actual.add(a)
        else:
            # In a non-doubling row, k is the last index before the upper half.
            k = next(i for i in range(1, 1 << p)
                     if not 0 < mul(a, i+1) % (2*n) < n)
            if not any(b == k for b, _ in edges[p]):
                switch_errors.append((a, p, k))
    if actual != predicted or switch_errors:
        raise RuntimeError((s, sorted(actual ^ predicted)[:5], switch_errors[:5]))
    print(f"A_{s} -> A_{s+1}    tested {n-1}    doubled {len(actual)}")
    return n-1, len(actual)


def main():
    mul = table(17, 1)
    totals = [test(mul, s) for s in range(1, 17)]
    print("Total rows, doublings:", *map(sum, zip(*totals)))
    for p in (5, 6, 7):
        first = next((b, i) for b in range(1, 1 << p)
                     for i in range(p) if v(mul(b, 1 << i)) == p)
        print(f"p = {p}, first (b,i) = {first}")


if __name__ == "__main__":
    main()
