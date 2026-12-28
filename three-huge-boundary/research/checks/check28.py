"""Checks only the bounded base cases of 28-eighth-entry, through A_17."""
from small import table, v

mul = table(17, 1)


def read(i, t):
    return min(17, v(mul(i, 1 << t)))


def check():
    assert [i for i in range(1, 256) if read(i, 4) == 8] == [15, 240]
    assert [read(1, t) for t in [2, 3, 4]] == [4, 8, 17]
    assert [read(2, t) for t in [1, 2]] == [2, 4]
    assert [read(14, t) for t in [1, 2]] == [4, 8]
    assert [read(254, t) for t in [1, 2]] == [8, 16]
    assert [read(8, 3), read(12, 2)] == [4, 4]
    assert [mul(1, i) % 65536 for i in range(1, 5)] == [2, 12, 14, 240]
    assert [mul(8, i) % 64 for i in range(1, 5)] == [9, 10, 11, 12]
    assert [mul(12, i) % 64 for i in range(1, 4)] == [13, 14, 15]
    print("All bounded inputs for 28 checked.")


if __name__ == "__main__":
    check()
