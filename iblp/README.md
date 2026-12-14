# IBLP research · [中文版](README.zh-CN.md)

[Back to Laver Table Results](../README.md) · [Original implementation](code/iblp_original.py) · [Verification](#verification)

**Lean proves that the standard patterns through $I[0][3][0]$ form a well-order without any large-cardinal hypothesis.** A [separate paper](030/paper/IBLP-030-Z3-equality.zh-CN.pdf) identifies the order type of the strict initial segment with the proof-theoretic ordinal of third-order arithmetic $Z_3$. The equality has not been formalized. [Proof guide and Lean verification](030/README.md)

Two further questions concern the first bad pattern and the growth of the number of rows. A paper proof identifies a 65-row pattern as the first bad standard pattern. For cubic, quartic and exponential growth, we know the first branches containing examples. The least witness within each branch remains open. The minimality and growth arguments have finite checks but no full formalization.

## Conventions

A standard pattern is obtained from the initial pattern $I$ by finitely many standard operations. Write $A[n]$ for one expansion at index $n$ and $[j]^k$ for $k$ repetitions. The original `compare_patterns` compares row keys in order, using length only after all common rows tie. A 65-row pattern can therefore precede a 64-row pattern.

Put $R=I[0][3][0]$ and $T=R[2]$. The height $h_A(n)=|A[n]|$ excludes the row that stores step lengths. The mathematical traceback has no fixed cap. Reaching the implementation's 200,000-entry limit or falling back to a cut does not by itself show that a pattern is bad. See the [long traceback example](ordinary/deep-case.zh-CN.md).

## The first bad pattern

A nonzero, nonsuccessor pattern is bad when its first full copy needs a point whose image is undefined. In the [65-row pattern $U$](minimum/U.txt) the pivot is 5. Row 5 must be copied and references point 4, but the last row supplies no image for 4. The following 174 steps reach $U$.

~~~text
I[0][3][1][2][0]^3[2][0]^4[3][1]^3[2][0]^17[2][1]^2[2][0]^26[1]^109[2]
~~~

1. The [ordinary-pattern argument](ordinary/README.zh-CN.md) explains why $R$ is the first exception to the ordinary invariant. It still expands safely. The [boundary argument](ordinary/boundary.zh-CN.md) rules out bad patterns through $I[0][3][1][1]$.
2. The [proof of minimality](minimum/README.zh-CN.md) reduces every earlier branch to a proper prefix of $U$ and proves preservation under further expansions and cuts. The [collected proof](minimum/proof.zh-CN.md) includes the pattern. The [audit](minimum/audit.zh-CN.md) addresses ties of the comparison key.
3. The [finite checks](minimum/checks.zh-CN.md) replay the route with the original and uncapped implementations, check the prefix reduction and locate the undefined image.

## Row growth in one expansion

For each row in the table, the stated upper bound applies to the left endpoint and every earlier standard pattern. A smaller witness would have to lie strictly between that endpoint and the listed example.

| Growth | Left endpoint and bound | Earliest known witness | Exact height for $n\ge2$ |
|---|---|---|---|
| Cubic | $T[2][0][1][2][0]^6$, at most quadratic | [C · 27 rows](growth/C27.txt) | $26+21(n-1)+10\binom n2+2\binom n3$ |
| Quartic | $T[3][0][1]^3$, at most cubic | [Q · 47 rows](growth/Q.txt) | $46+38(n-1)+46\binom n2+17\binom n3+2\binom n4$ |
| Exponential | $T$, polynomial for each fixed pattern | [E · 27 rows](growth/E.txt) | $12\cdot2^n+7n-5$ |

Each witness loses one row at index 0 and retains its height at index 1. The [operations and recurrences](growth/README.zh-CN.md) explain the difference between the two 27-row examples. In C one gap accumulates the width of another. In E one gap reads its own width twice per block. There are already examples of [arbitrarily high polynomial degree](growth/family.zh-CN.md) below $T$.

- The [rank bounds](growth/bounds.zh-CN.md) and [earlier constructions](growth/sharper.zh-CN.md) locate the first branches. A [subtree argument](search/cubic.zh-CN.md) extends the cubic exclusion from the first eight rows of C to the first eleven.
- A [path argument](search/one.zh-CN.md) covers 1,703 starting states. Expand at any positive index and cut back to any new row. The resulting pattern has at most quadratic growth in its next expansion.
- The [bounded search](search/README.zh-CN.md) covers up to three net height increases through 29 rows and up to two through 52 rows, with unrestricted height-preserving steps. A [62-row example](search/back62.txt) shows that dependence on a lower-numbered gap is possible without exponential growth.

## Connections to Laver table bounds

The earlier lower-bound papers form initial values with the original expansion, then count marked short operations and cuts under a separate rule. See [the modify and cut bound](03-iblp-modify.md), [IBLP and pIBLP manuscripts](proofs/README.md) and the [dependency map](../laver_table_lower_bounds/PROOF_DEPENDENCIES.md).

## Verification

Run these commands from the repository root with Python 3 and its standard library. The first check verifies the SHA-256 digest of the original implementation.

~~~sh
python -B -X utf8 iblp/ordinary/verify.py
python -B -X utf8 iblp/minimum/verify65.py
python -B -X utf8 iblp/minimum/uncapped65.py --against
python -B -X utf8 iblp/growth/verify.py
python -B -X utf8 iblp/search/audit.py
python -B -X utf8 iblp/search/back.py
~~~

The [ordinary-pattern experiments](ordinary/experiments.zh-CN.md) and [growth search](search/README.zh-CN.md#复核方法) include separate C++ programs, reproduction commands and records of the search limits.
