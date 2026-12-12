"""Small, bounded checks used at the bottom of the proof. No large tables."""
from array import array
from time import monotonic


def compact_rows(level):
    if not 1 <= level <= 17:
        raise ValueError("This check only needs levels 9 and 17.")
    n = 1 << level
    table = [None] * n
    entries = 0
    start = monotonic()
    for row in range(n - 1, 0, -1):
        if (row & 1023) == 0 and monotonic() - start > 45:
            raise TimeoutError("row construction")
        values = array('I', [0])
        current = (row + 1) % n
        while current:
            assert row < current < n and current > values[-1]
            values.append(current)
            entries += 1
            if entries > 20_000_000:
                raise ArithmeticError("size limit")
            target = table[current]
            current = target[(row + 1) % len(target)]
        assert n % len(values) == 0
        table[row] = values
    table[0] = range(n)
    print(f"A_{level}: {entries} positive entries, {monotonic()-start:.3f} seconds")
    return lambda a, b: table[a % n][b % len(table[a % n])]


def valuation(p, cap):
    return (p & -p).bit_length() - 1 if p else cap


def main():
    if not __debug__:
        raise RuntimeError('Run this check without -O so that all assertions are active.')
    mul = compact_rows(9)
    # (row, input exponent): output exponent, 9 = capped.
    required = {
        (1, 0): 1, (1, 1): 2, (1, 2): 4, (1, 3): 8, (1, 4): 9,
        (2, 1): 2, (2, 2): 4,
        (3, 0): 2, (3, 1): 3, (3, 2): 4, (3, 3): 5,
        (4, 2): 3, (5, 1): 3, (6, 1): 3,
        (7, 0): 3, (7, 1): 4, (7, 2): 9, (8, 2): 2, (8, 3): 4,
        (9, 1): 2, (10, 1): 2, (11, 0): 2, (11, 1): 4, (12, 2): 4,
        (13, 0): 1, (13, 1): 4, (14, 1): 4,
    }
    for (row, arg), want in required.items():
        y = mul(row, 2**arg)
        assert valuation(y, 9) == want, (row, arg, y, want)
    assert mul(1, 2) == 12
    print('A_9: all', len(required), 'point images checked, 3*8 =', mul(3, 8))
    mul17 = compact_rows(17)
    assert mul17(13, 4) == 2**16
    print("A_17: 13*4 =", mul17(13, 4), "so J_13(2)=16.")


if __name__ == "__main__":
    main()
