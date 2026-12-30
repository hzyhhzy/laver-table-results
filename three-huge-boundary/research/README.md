# Locating the 3-huge boundary · [中文版](README.zh-CN.md)

[New joint theorem](../doubling/EightNine.lean) · [Published proofs](../README.md) · [Research index](INDEX.md) · [Lean sources](lean/README.md) · [Finite checks](checks/README.md)

**Historical notes.** The [three doublings](../doubling/README.md) now give periods 64, 128 and 256 from the period-32 theorem under almost 3-huge. The lower bound on proof length starts at 512. The notes below record the earlier search and retain its original assumptions and open questions.

## 1. The three established comparisons

Let $q(k)$ be the first order at which the least positive first-row period equals $2^k$. Write $T_3$ for ZFC plus the existence of a 3-huge cardinal. These are the three parts of [Q5Bounds.Boundary.comparison](../lean/Boundary.lean).

| Question | Result | Proof |
| --- | --- | --- |
| $q(9)$ and $T_3$ | Assuming a 3-huge cardinal in the background universe or a finite occurrence of period 512, the designated assertion that $q(k)$ exists exceeds both short-proof budgets in $T_3$ for every fixed $k\ge9$. | [Finite tables and proof lengths](../NINE.md) · [Lean](../lean/FinalNine.lean) |
| The two large cardinals | Below each 3-huge cardinal there are unboundedly many almost 3-huge cardinals. The least almost 3-huge cardinal is therefore strictly smaller than the least 3-huge cardinal, provided the latter exists. | [Reflection](../DESCENT.md) · [Lean](../lean/Boundary/Minima.lean) |
| Almost 3-huge and $q(5)$ | One almost 3-huge cardinal suffices to prove that a finite table reaches first-row period 32. | [Towers and trees](../ALMOST.md) · [Lean](../lean/Almost.lean) |

Only the middle row compares cardinal numbers. The first uses a specified pure-membership Hilbert calculus. Tree proofs cost more than $f_{\varepsilon_0}(120)$ and proofs reusing earlier lines cost more than $f_{\varepsilon_0}(119)$. Longer proofs remain possible. The last row is an existence implication. Its symbol cost in that calculus has not been computed. See the [verification scope](../VERIFICATION.md) for the hypotheses and dependency audit.

**A separate strengthening.** Put $a=q(8)$. If period 512 occurs, or if $a$ is given and the background universe has a 3-huge cardinal, the same sentences for $k\ge9$ require tree cost greater than $2^{f_{\varepsilon_0}(a)}$ and written cost greater than $f_{\varepsilon_0}(a)$. See [note 45](notes/45-wide-cross.zh-CN.md), the [Lean entry](lean/roof/JumpEnd.lean) and the [kernel replay record](records/replayJumpEnd.log). Here $a$ is an argument of the budget function. The theorem gives no lower bound on the cost of proving the existence of $q(8)$ itself. The published fixed budgets remain unchanged.

## 2. Approaching $q(6)$ from the existence side

1. **What would suffice.** Let $r$ denote projection in the [3-huge tree algebra](../../three-huge/proof.md), $w$ its generator and $\gamma_i$ its zero-based sequence of critical points. When the projection height goes from $\gamma_5$ to $\gamma_5+1$, the left-power length goes from 32 to 64. Finding $b$ at height $\gamma_5$ with $b\ast b=r_{\gamma_5}w$ would give $q(6)$ by [note 6](notes/06-last-step-root.zh-CN.md).
2. **Where roots are available.** Put $\lambda=\gamma_4=\kappa_3$. [Note 10](notes/10-cardinal-tree-extension.zh-CN.md) extends the roots to $\lambda^+$. [Note 23](notes/23-first-four-cuts.zh-CN.md) places the required stabilization height above this point and gives extra closure assumptions sufficient for periods 64, 128 and 256. Deriving the necessary additional data from 3-huge alone remains open.
3. **Where the earlier experiment stops.** For $K=q(5)-1$, let $B$ be the largest power of two at most $K$. [Note 37](notes/37-first-cut.zh-CN.md) extends the external-generator experiment of [note 2](notes/02-external.zh-CN.md) to order $K+B+1$ and pinpoints the first demand for a higher input. The first-row period can stay constant while the order increases.
4. **The next compatibility question.** [Note 44](notes/44-weak-tests.zh-CN.md) reduces the equations to preserving powers along one orbit. [Note 46](notes/46-local-roots.zh-CN.md) gives a common low root and any finite number of rounds of extensions, with at most $\kappa_2$ new parameters per round. Higher rows must still accept that root as a right argument and agree on overlapping orbits. Taking the union of the local choices has no justification yet.

[Note 42](notes/42-bounded-square.zh-CN.md) gives a separate paper argument weakening the closure needed for $q(5)$. It does not reach $q(6)$ and is outside the joint Lean theorem.

## 3. Approaching $q(8)$ from the proof-length side

In $A_m$, let $v_m$ denote the binary valuation with $v_m(0)=m$, and put $a(i)=v_m(a\ast2^i)$. Write $\sigma a$ for the first index moved by $a$. Let $j=1$, $K=j(4)$ and $L=j(5)$. Whenever $j(i)<m$, we have $q(i+1)=j(i)+1$. Indeed, $1\ast 2^i$ first becomes nonzero at order $j(i)+1$.

- **The successful construction.** [Note 30](notes/30-split-relay.zh-CN.md) separates two requirements on an auxiliary row. [Note 39](notes/39-five-guard.zh-CN.md) locates the rows using 4-huge. [Note 40](notes/40-pure-nine.zh-CN.md) gives the finite argument for the ninth threshold.
- **What to search for.** For $h=7,6,5$ the corresponding targets are $q(8),q(7),q(6)$. In a finite table with $m\ge17$ and $j(h)<m$, first look for rows $C,Y=C\ast1,G$ and indices $r,D$ satisfying

$$
 C(4)<r<D,\qquad \sigma G=r,\qquad Y(r)\le D\le G(r),\qquad G(D)\le j(h).
$$

The public window and interpolation grid of note 30 still have to be supplied once these inequalities hold.

- **A necessary condition.** [Note 47](notes/47-normalize.zh-CN.md) shows that if $C(4)\le9(3)$ or some $C(t)$ with $t\le4$ lies in $[5,9(3)]$, then there is a row $U$ with $\sigma U=5$, $U(5)\ge D>K$ and $U(K)\le j(h)$. With $C(5)\le r$ one also gets $L\le D$ and $U(L)\le j(h)$. The extra hypothesis matters.
- **Excluded families.** [Note 43](notes/43-five-barrier.zh-CN.md) rules out several families obtained by left multiplication by the first row. [Note 48](notes/48-translate.zh-CN.md) gives further tests on $U+16,U+30,U+31$. Some use ordinal actions supplied by 4-huge. These tests neither exclude arbitrary $G$ nor give a short existence proof.

## 4. The last finite-table question

[Note 49](notes/49-one-level.zh-CN.md) separates doubling into a critical-point test on an old row and one high-bit condition in the new table. When the old first-row period is 32, put $c=1\ast_s3$. Reaching 64 at the next order is equivalent to both conditions in $A_{s+1}$ below.

$$
         1\ast_{s+1}3<2^s,\qquad v_{s+1}(c\ast_{s+1}2^8)=s.
$$

A recursive test predicting doubling from the old table agrees with all 131,054 old-row instances across the 16 transitions from $A_1$ through $A_{17}$. Its general sufficiency is conjectural. These tests do not reach a first-row period of 32. Run the following at the repository root.

~~~sh
python -B three-huge-boundary/research/checks/period_probe.py
~~~

## 5. Using the archive

The [bilingual index](INDEX.md) covers 48 numbered working notes, two early proofs about $q(17)$ and 19 background documents. The underlying drafts are in Chinese. Their notation and statements of what remained open reflect the time of writing. Lean links lead to the relevant version of each file, sometimes shared with the release. Use the [source guide](lean/README.md) to reconstruct an earlier project in isolation. Verification records apply to the named entry points. Individual drafts can also contain unformalized arguments.
