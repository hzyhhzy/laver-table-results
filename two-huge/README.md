# Laver tables between the 2-huge witness bound and 3-huge existence

[中文](README.zh-CN.md) · [Lean entry point](lean/Combined.lean) · [Guide to the proof](PROOF.md) · [Verification](VERIFICATION.md)

Let $T$ be ZFC plus the existence of a 2-huge cardinal. Consider arithmetic sentences $\exists n\,\delta(n)$ with $\delta$ bounded and with a $T$-proof of cost at most $L$. Write $W_T(L)$ for the maximum of their least natural-number witnesses, with zero for the empty set.

**If the first row of a classical binary Laver table ever reaches period 32, then**

$$
W_T(d_4)<d_{64}-1<d_{64}<q_{13}(17)<q_{11}(5)<q(5).
$$

The budget itself comes from finite tables. Write $B_d=((13\ast_d14)\ast_d12)\ast_d7$ and let $d_j$ be the least order at which $B_d\ast_d j$ is nonzero. Below, $i=d_{64}$. Both proof trees and lists of lines can use the same budget $d_4$. Take the greater of their two maxima for $W_T$ here. Every eligible sentence has a standard witness. **A single 3-huge cardinal ensures that all five thresholds exist.**

[`table_only`, `table_barrier` and `high_barrier`](lean/CertNatural.lean) give the intrinsic budget, three explicit barriers, and a numerical bound for the first-row sentence. The theorem `table_and_hierarchy` simultaneously allows $d_4$ and $f_{\varepsilon_0}(2^{2046})$ as budgets with no comparison required between them. By `proof_to_table`, if $q(5)$ exists and the first-row sentence has a proof of cost $k$, then $B_{k-1}\ast_{k-1}4\ne0$.

The [full inequality with the earlier budgets](lean/Combined.lean) appears as `pure_ordered_crossings`. Both maxima are below the same $c<i-1$. The existence theorem is in [ThreeHuge](lean/ThreeHuge.lean). [CombinedBase](lean/CombinedBase.lean) verifies agreement of the two Laver table definitions.

## The smaller endpoint

The table $A_d$ has $2^d$ elements, with zero representing the last element. Write $q_a(k)$ for the first order $d$ at which row $a$ has period at least $2^k$, so $q(5)=q_1(5)$. The index $i$ is the first order at which the following left-associated word is nonzero. Every product is evaluated in the same table.

$$
w_d=\bigl(\bigl((13 \ast_d 14) \ast_d 12\bigr) \ast_d 7\bigr) \ast_d 64.
$$

[`Membership.table_and_hierarchy`](lean/CertNatural.lean) in pure syntax and [`entry_twohuge`](lean/Two/SmallResult.lean) in the working signature need only a single $w_d\ne 0$. They give one $c$ independent of the proof, with $W_T(f_{\varepsilon_0}(120))<c<d-1$, and provide witnesses below $c$ for all proofs within the budget. The row-13 result [`q13_17_bound`](lean/Two/SmallResult.lean) can also start directly from a period of at least $2^{17}$ in that row.

In $A_{q(5)}$, let $J_a(t)$ be the 2-adic valuation of $a\ast 2^t$, capped at the order of the table for a zero entry. The exact index shifts are

$$
i-1=J_{((13\ast 14)\ast 12)\ast 7}(6),\quad
q_{13}(17)-1=J_{13}(16),\quad
q_{11}(5)-1=J_{11}(4),\quad
q(5)-1=J_1(4).
$$

See [`first_actions`](lean/CertEndpoints.lean). A separate [kernel-checked certificate](lean/Two/A17.lean) for $13\ast_{17}4=65536$ links row 13 to the first row.

## How long must a proof be?

[Three explicit bounded arithmetic formulas](lean/CertCases.lean) express that the first row reaches period 32, row 13 reaches period $2^{17}$, and the word is nonzero at some order. Each checks a finite table certificate. An accepted certificate yields an order no larger than its outer witness, and every qualifying table can be encoded. [StandardTranslation](lean/StandardTranslation.lean) proves that each translated set-theoretic sentence is true exactly when its corresponding event occurs.
The following smaller bounds need only the individual event for each sentence.

| Proof convention | Required cost for the specified sentence if its event occurs |
| --- | --- |
| [Hilbert proof tree](lean/Q5Bounds/Q5/Lower/Request.lean) | $>f_{\varepsilon_0}(120)$ |
| [Lines with free reuse](lean/CertShared.lean) | $>f_{\varepsilon_0}(119)>2\uparrow\uparrow10$ |

The [hierarchy](lean/Q5Bounds/Q5/Lower/Cantor.lean) has $f_0(n)=n+1$, uses $n+1$ iterations at successors, and takes $\omega[n]=n+1$, $\varepsilon_0[0]=1$, $\varepsilon_0[n+1]=\omega^{\varepsilon_0[n]}$.

A line costs only once and references to earlier lines are free. A proof of line cost $k$ expands into a proof tree of cost strictly below $2^k$. [CertGrowth](lean/CertGrowth.lean) proves $2^{f_{\varepsilon_0}(x)}\le f_{\varepsilon_0}(x+1)$ for $x\ge 2$. Each translated sentence itself costs [less than $2^{64}$ symbols](lean/CertCosts.lean) in fully expanded set-theoretic syntax.

The working language $T^+$ permits one extra unary function symbol in derivations, with no axiom about it. Both the axioms and the conclusions use only membership and equality. Write $W_{T^+}^{\mathrm{line}}$ for the corresponding maximum with line sharing. [CertMaxima](lean/CertMaxima.lean) and `maxima_at_word` verify the conversions in both directions. All three maxima are attained after adjoining zero.

$$
W_{T^+}(f_{\varepsilon_0}(119))\le W_{T^+}^{\mathrm{line}}(f_{\varepsilon_0}(119))\le W_{T^+}(f_{\varepsilon_0}(120))<i-1.
$$

Each node or line pays for the context length, the rule, the full conclusion and specified annotation data. Variable indices are unary de Bruijn indices. The bounds apply to this calculus, these formulas and this cost convention. Longer proofs remain possible.

The [pure-language results](lean/CertMembershipResult.lean) come in two versions. [CertResults](lean/CertResults.lean) gives the corresponding statements for the working signature.

- `Membership.first`, `Membership.thirteen` and `Membership.closed_word` each require only their own finite event.
- `Membership.no_short_proofs` assumes the existence of one 2-huge cardinal in the ambient universe. Soundness then turns any proposed proof into the corresponding finite event, so this version needs no separate hypothesis that $q(5)$ exists.

## Identifying the theory

- The [pure signature](lean/CertMembership.lean) has `Empty` as its type of function symbols. [`Theory2`](lean/CertMembershipTheory.lean) lists the six core axioms, the separation and collection schemes, choice and the 2-huge axiom. Theorem `theory_image` identifies its image with the entire axiom set in the working language. The translations of [proof trees](lean/CertMembershipCost.lean) and [line proofs](lean/CertMembershipLines.lean) preserve the cost exactly. [`theory_in_sets`](lean/CertMembershipSemantics.lean) shows that the standard set universe satisfies this theory exactly when it has a 2-huge cardinal. See `three_huge_pure` for the combined result.
- [Two.Theory](lean/Two/Theory.lean) gives the object-language axiom. It requires uncountable cardinals $\kappa<\tau$ and a normal fine $\kappa$-complete ultrafilter on the sets $s\subseteq\tau$ for which there are $\lambda\in s$ and an increasing bijection $e:\lambda\to s$ with $e(\kappa)=\lambda$.
- [StandardMeasure](lean/StandardMeasure.lean) and [MeasurePresentation](lean/MeasurePresentation.lean) prove equivalence in Lean's set universe to the usual two order-type equations. For some $\kappa<\mu<\tau$, a normal fine $\kappa$-complete ultrafilter on $\mathcal P(\tau)$ concentrates on sets satisfying $\operatorname{otp}(s\cap\mu)=\kappa$ and $\operatorname{otp}(s)=\mu$.
- [StandardSchemes](lean/StandardSchemes.lean) checks six fixed ZF axioms, separation and collection with arbitrary parameters, and choice. [StandardLogic](lean/StandardLogic.lean) checks soundness for the Hilbert calculus. [StandardProjection](lean/StandardProjection.lean) projects a 3-huge measure to a 2-huge measure.
- [`bounded_reflection`](lean/Q5Bounds/Q5/Lower.lean) is a fixed internal deduction with an explicit cost. `witness_limit_of_funded` connects it to a [finite diagram](lean/Two/Endpoint.lean). The finite premise suffices for `pure_ordered_crossings` and `ordered_crossings`. [Combined](lean/Combined.lean) uses an external large-cardinal hypothesis for the existence and standard-model results.

## Sources

This proof adapts the Hilbert coding, internal reflection, forcing and finite-table arguments of [Adam P. Goucher's q5_bounds](https://github.com/apgoucher/q5_bounds/tree/4997b0cf25f2ae8cf2633c07cab80b379aacd09c). The upstream target is ZFC with a proper class of 1-superhuge cardinals. Here the graph and forcing arguments retain two successive images and the finite premise is lowered to the word above. Files under `Hub` group many short modules and mark each original name in a comment.

The first-order foundation is the YesMetaZFC fragment distributed by [BMS-Well-Ordering-Lean](https://github.com/EgoFakeFantasy/BMS-Well-Ordering-Lean). Its [notice](lean/Q5Bounds/Foundation/NOTICE) and [license](lean/Q5Bounds/Foundation/LICENSE) are included. The 3-huge development comes from [laver-table-results](https://github.com/hzyhhzy/laver-table-results/tree/87ce95c095c13f36979001b8568db7c0a72a6381/three-huge).
