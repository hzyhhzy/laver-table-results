"""Low projections in note 89. No construction beyond A_17."""
def make_table(n):
    size = 1 << n
    rows = [None] * size
    rows[0] = range(size)
    for i in range(size - 1, 0, -1):
        x = (i + 1) % size
        row = [0]
        while x:
            assert i < x and x > row[-1] and len(row) < size
            row.append(x)
            x = rows[x][(i + 1) % len(rows[x])]
        assert size % len(row) == 0
        rows[i] = row
    return rows


n = 17
rows = make_table(n)


def mul(i, k):
    return rows[i][k % len(rows[i])]


def J(i, t):
    x = mul(i, 1 << t)
    return (x & -x).bit_length() - 1 if x else n


for i, values in {
    1: [1, 2, 4, 8], 2: [0, 2, 4, 6], 3: [2, 3, 4, 5],
    4: [0, 1, 3, 4], 5: [1, 3], 6: [0, 3], 7: [3, 4, 17],
    8: [0, 1, 2, 4], 9: [1, 2], 10: [0, 2], 11: [2, 4],
    12: [0, 1, 4, 5], 13: [1, 4, 16], 14: [0, 4, 8, 12, 16],
    15: [4, 5, 6, 7, 8, 9, 10, 11, 16], 16: [0, 1, 2, 3, 5, 6, 8, 16],
}.items():
    assert [J(i, t) for t in range(len(values))] == values

assert mul(1, 2) % (1 << 16) == 12
assert mul(14, 3) % (1 << 16) == 255
assert J(mul(14, 3), 7) == J(255, 7) == 15
print("A_17 projections verified. No saturated entry used as an exact value.")
