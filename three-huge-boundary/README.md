# $q(5)$, almost 3-huge, 3-huge and $q(9)$ · [中文版](README.zh-CN.md)

An **almost 3-huge** cardinal suffices to prove that the first row of a classical Laver table attains period **32**. Even **3-huge** faces a proof-length barrier at period **512**.

Write $p_d$ for the least positive period of the first row in the table of size $2^d$, and $q(k)$ for the least $d$ with $p_d=2^k$, when it exists. The [joint Lean theorem](lean/Boundary.lean) separates three comparisons.

| Result | Lean entry |
| --- | --- |
| In a universe with a 3-huge cardinal, every proof of the specified assertion that $q(9)$ exists in ZFC plus a 3-huge cardinal exceeds the budgets below. The same conclusion follows from the finite occurrence of period 512 alone. | [FinalNine](lean/FinalNine.lean) |
| Below each 3-huge cardinal there are unboundedly many almost 3-huge cardinals. In particular the least almost 3-huge cardinal is strictly smaller than the least 3-huge cardinal, assuming the latter exists. | [Descent](lean/Boundary/Descent.lean) · [Minima](lean/Boundary/Minima.lean) |
| ZFC plus an almost 3-huge cardinal proves that $q(5)$ exists. | [Almost](lean/Almost.lean) · [Period comparison](lean/Boundary/Periods.lean) |

It remains open here whether 3-huge admits short existence proofs for $q(6)$, $q(7)$ or $q(8)$. The [research notes](research/README.md) summarize the two approaches, the additional hypotheses each needs and the remaining gaps. The [index](research/INDEX.md) links to the intermediate arguments and their Lean sources.

## What the length bound says

Fix $T_3=\mathrm{ZFC}+\text{“there is a 3-huge cardinal”}$ and the [pure membership Hilbert calculus](lean/CertMembershipTheory.lean). Under either hypothesis in the first row of the table above, for **every** $k\ge9$ the sentence asserting that $q(k)$ exists requires

- proof-tree cost greater than $f_{\varepsilon_0}(120)$,
- written cost with reuse of earlier lines greater than $f_{\varepsilon_0}(119)>2\uparrow\uparrow10$.

At $k=9$ the [statement itself costs less than $2^{64}$](lean/CertMembershipResult.lean). The [exact reading](lean/Boundary.lean) proves that the encoded crossing and the first occurrence of the exact period agree. The [tree cost](lean/CertMembershipCost.lean) and [line cost](lean/CertMembershipLines.lean) count the prescribed symbols. The [hierarchy](lean/Q5Bounds/Q5/Lower/Cantor.lean) uses $f_0(n)=n+1$, $n+1$ iterations at successors, $\omega[n]=n+1$ and $\varepsilon_0[n]=t_n$ where $t_0=1$ and $t_{n+1}=\omega^{t_n}$. The conclusion permits longer proofs. The 3-huge hypothesis suffices for the proof-length result even if the existence of $q(9)$ is left open.

There is also a numerical bound. For a budget $L$, take the largest least natural-number witness among the allowed bounded-matrix existence claims proved within that budget, including zero as a fallback. Write $W_t$ for trees and $W_l$ for proofs with reusable lines. [The theorem on maxima](lean/FinalNine.lean) proves that if $q(9)$ exists, then

$$
\max\bigl\{W_t(f_{\varepsilon_0}(120)),W_l(f_{\varepsilon_0}(119))\bigr\}<q(9).
$$

## Proofs and verification

- [Period 512 and the finite diagram](NINE.md) gives the finite calculation, its use in witness extraction and the two hypotheses for the proof-length theorem.
- [How the full measure yields smaller towers](DESCENT.md) proves the strict comparison. All four parameters of a reflected tower lie below an inaccessible cardinal. The final passage to a transitive model using the rank hierarchy is explained there.
- [Period 32 from the tower](ALMOST.md) constructs the two extra elements and includes the tree algebra and finite-table argument. The [earlier full-measure proof](../three-huge/README.md) remains available.
- [Verification](VERIFICATION.md) gives the pinned toolchain, build, dependency audit and kernel replay.

The Lean project uses [one normal fine measure](lean/ThreeHuge/Standard.lean) for 3-huge and [a coherent tower](lean/Almost/Measure.lean) for almost 3-huge. The paper explains their embedding interpretations. Lean proves the set-sized statements and does not assign a Hilbert proof length to the positive theorem.

[Back to Laver Table Results](../README.md)
