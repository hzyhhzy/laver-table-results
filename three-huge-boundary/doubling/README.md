# Three doublings and the boundary at $q(8)$ and $q(9)$ · [中文版](README.zh-CN.md)

**An almost 3-huge cardinal suffices for period 256. At period 512, ZFC plus a 3-huge cardinal faces the [proof-length lower bound](../NINE.md).** The finite step between the earlier period-32 theorem and period 256 comes from AstraMath's `AstraDoubling.lean`, shared [on Discord](https://discord.com/channels/960643023006490684/1587253080695509295/1587940418195038420).

[Joint theorem](EightNine.lean) · [Comparison of finite tables](EightBridge.lean) · [Dependency audit](Audit.lean) · [Check log](verification.txt) · [Overview](../README.md)

## The three comparisons

Write $q(k)$ for the first order at which the first row of a classical Laver table attains period $2^k$, whenever that order exists. [`boundary_eight`](EightNine.lean) records the hypotheses separately. [`comparison_eight`](EightNine.lean) packages the three statements under one ambient 3-huge hypothesis.

| Statement | Lean proof |
| --- | --- |
| Given an almost 3-huge tower, there is a first order of period 256. The very same witness $s$ for period 32 determines the least orders for periods 64, 128 and 256. | `four_of_almost`, `eight_of_almost` |
| If a 3-huge cardinal exists, the least almost 3-huge cardinal is strictly below the least 3-huge cardinal. | [`ThreeHuge.least_points`](../lean/Boundary/Minima.lean) |
| With a 3-huge cardinal in the ambient universe, the period-512 sentence has no short proof in the specified calculus for ZFC plus a 3-huge cardinal. No occurrence of period 512 is assumed here. | [`q9_threehuge_barrier`](../lean/FinalNine.lean) |

The last bound is $f_{\varepsilon_0}(120)$ for proof trees and $f_{\varepsilon_0}(119)$ for written proofs reusing lines. Every such proof costs strictly more than its bound. An [alternative finite hypothesis](../lean/Boundary.lean) for the same conclusion is the occurrence of period 512. The bound permits longer proofs. The positive result for 256 is a Lean implication from a coherent tower, with no estimate of its cost in the Hilbert calculus. Only the middle comparison is a literal inequality of cardinals.

`both_ends_eight` obtains the tower and the period-256 witness from the full hypothesis alongside the obstruction. `adjacent_ranges` covers all indices $k\le8$ on the existence side and all $k\ge9$ on the proof-length side. `encoded_through_eight` verifies the meaning of the same encoded assertion `Cert.reach k` for $1\le k\le8$.

## What the attachment proves

If $q(5)=s$, then

$$
q(6)=2s-1,\qquad q(7)=4s-3,\qquad q(8)=8s-7.
$$

Thus $q(k)-1$ doubles at each step. The starting witness is the only hypothesis of `Laver.inverse_doublings`. The proof uses neither an infinite table nor existence of every inverse period.

To check minimality, put $L=s-1$. The attachment's `act` at order $m$ and input $i$ is the largest $r\le m$ for which $2^r$ divides the entry in row 1, column $2^i$. Projection identifies that valuation with a threshold for smaller orders. In particular `isQ_iff_act` gives the value $L$ at order $L+1$, input 4. The lemmas `fifth_selfPower` and `inverse_lower` give $L$ in the sequence $x_0=2$, $x_{n+1}=x_n^{x_n}$ and $L\ge256$. The main finite calculation, `Laver.Doubling.readings`, gives $2L,4L,8L$ at inputs 5, 6, 7 at order $256L$. All three values lie strictly below that order. `firstAt` therefore gives least orders $2L+1,4L+1,8L+1$. The file also proves a classification of Fermat numbers among defined inverse periods. The joint theorem only needs the three doublings.

## Matching the definitions

[`EightBridge.lean`](EightBridge.lean) checks the two independently constructed tables. It uses left distributivity, the common successor column and the uniqueness of the finite operation to prove equality of every entry at every order (`astra_entries`). The first positive zero then gives the same period in every row (`astra_period`).

There are two differences in the thresholds. `Laver.IsQ` takes the first **positive** order with period at least $2^k$. The repository's `FirstAt` starts at order zero and requires equality at the chosen order. Order zero has period 1, and the period can only stay fixed or double, so a first crossing hits the power of two exactly. Hence `astra_iff` proves equivalence for every $k>0$. At $k=0$ the conventions give 1 and 0 respectively.

`first_six_seven_eight` transports the full minimality statements. `five_iff_eight` proves the two existence assertions equivalent with no large-cardinal hypothesis. Applying the forward implication to [`five_of_almost`](../lean/Boundary/Periods.lean) completes the upper bound.

## Reproducing the audit

Save the original [Discord attachment](https://discord.com/channels/960643023006490684/1587253080695509295/1587940418195038420) without editing it. The file credits AstraMath and [Rogerhu12's finite-table development](https://github.com/Rogerhu12/laver-reflection/tree/90b46bfe40481994ea73a3d79de9dd3b9ff8423b/LT). It makes no grant of redistribution permission here. This directory contains our proofs and checker. Supply the attachment locally. The checker makes no network requests.

Use Python 3.9 or later and the indicated Lean distributions. From the repository root, with Lean 4.34.1 selected, check the unmodified attachment alone.

~~~sh
elan run leanprover/lean4:v4.34.1 python three-huge-boundary/doubling/check.py /path/to/AstraDoubling.lean --original
~~~

For the joint result, use the [pinned Lean 4.33.1 project](../VERIFICATION.md). Starting at the repository root, the following commands include the base build and replay. Skip the first two Lake commands if that serial build is already verified.

~~~sh
cd three-huge-boundary/lean
lake exe cache get
lake env python ../audit/check.py --build --deps --replay
lake env python ../doubling/check.py /path/to/AstraDoubling.lean --objects .lake/serial-check
~~~

After a standard `lake build Boundary`, omit `--objects .lake/serial-check`. The script checks the original SHA-256 before compilation. For Lean 4.33.1 it replaces nine uses of `ite_eq_left` with `if_pos` and fifteen uses of `ite_eq_right` with `if_neg` in a temporary copy. All replacements are in proofs. A second digest pins that copy.

Both runs replay `AstraDoubling` with `leanchecker --fresh`. The joint run also replays each new module against its imports and inspects all 700 local modules. Add `--fresh-all` for a further fresh replay of the whole joint import graph, which may take hours. The [recorded checks](verification.txt) use modular replay.

[`Audit.lean`](Audit.lean) traverses theorem types and bodies in the kernel environment. It rejects local axioms, unsafe or partial dependencies and axioms outside `propext`, `Classical.choice` and `Quot.sound`. It requires the upper theorem to depend on both the finite doublings and the almost 3-huge proof and checks that the full measure and earlier full-measure upper theorem are absent from that dependency closure. It also checks that the joint theorem uses all three comparisons.
