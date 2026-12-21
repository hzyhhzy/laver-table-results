# Lower bounds for Laver tables with a proper class of super-2-huge cardinals

[中文](README.zh-CN.md) · [Main Lean theorem](lean/SuperConclusion.lean) · [Proof guide](PROOF.md) · [Verification](VERIFICATION.md)

Let $T$ be ZFC plus a proper class of super-2-huge cardinals. **If the first row of a classical binary Laver table ever reaches period 32, then**

$$
\max\{W_T(d_4), W_T(f_{\varepsilon_0}(2^{2046}))\}
<d_{64}-1<d_{64}<q_{13}(17)<q_{11}(5)<q(5).
$$

**One 3-huge cardinal suffices for all five thresholds to exist.** [`witness_chain`](lean/SuperConclusion.lean) gives both budgets for trees and for line proofs with free references to earlier lines. The first budget $d_4$ comes from the table itself. [`super_two_and_three_huge`](lean/Combined.lean) combines existence with the bound at budget $d_4$.

## Two columns of one row

Write $A_d$ for the classical binary Laver table on $2^d$ elements, with zero denoting the last element. Every product below is evaluated in that table.

$$
B_d=((13\ast_d 14)\ast_d 12)\ast_d 7,\qquad
d_j=\min\{d:B_d\ast_d j\ne 0\}.
$$

Write $q_a(k)$ for the first order at which row $a$ reaches period $2^k$, so $q(5)=q_1(5)$. All five thresholds can be read from 2-adic valuations in the [same finite table](lean/CertEndpoints.lean). For example, $q_{13}(17)-1$ is the valuation of $13\ast 2^{16}$ in $A_{q(5)}$. A separate [kernel certificate](lean/Two/A17.lean) verifies $13\ast_{17}4=65536$.

For each sentence $\exists n\,\delta(n)$ with a bounded arithmetic matrix $\delta$ with a $T$-proof of cost at most $L$, take the least standard natural number witnessing it. Take the maximum of these least witnesses and zero. Define $W_T(L)$ as the larger of the two maxima obtained by charging trees and lists of lines separately. Lean verifies witness existence and attainment at the indicated budgets. By [`print_pure`, `tree_subset_lines` and `Below.guarantee`](lean/SuperConclusion.lean), a proof tree can always be printed as lines at the same cost, so $W_T$ is exactly the maximum for line proofs.

## Three explicit proof-length barriers

[Three closed sentences](lean/CertCases.lean) express that some $B_d\ast_d64$ is nonzero, that row 13 reaches period $2^{17}$, and that row 1 reaches period 32. Their [standard set-theoretic interpretations](lean/CertMembershipSemantics.lean) are verified individually. **The first event alone** implies both conclusions below by [`at_column64`](lean/SuperConclusion.lean).

- There is a $c$ with $d_4<c<d_{64}-1$ such that both $W_T(d_4)$ and $W_T(f_{\varepsilon_0}(2^{2046}))$ are less than $c$.
- Every $T$-proof of any of the three sentences costs more than $d_4$ and more than $f_{\varepsilon_0}(2^{2046})$. This uses no comparison of the budgets and no existence hypothesis for the last two events.

[`proof_to_table`](lean/CertNatural.lean) gives another way to read the first-row barrier. If $q(5)$ exists and the first-row sentence has a proof of cost $k$, then $B_{k-1}\ast_{k-1}4\ne 0$. With a proper class of super-2-huge cardinals in the ambient universe, `proof_to_table_in_sets` obtains the conclusion by soundness. The theorem `three_in_sets` also gives the numerical barrier for the three sentences.

[Hilbert proof trees](lean/CertMembershipCost.lean) and [lists of lines](lean/CertMembershipLines.lean) are charged in the fully expanded language of membership. The cost includes the rule, context, conclusion and specified substitution data. Variables use unary de Bruijn indices. The three sentences themselves each cost [less than $2^{64}$ symbols](lean/CertCosts.lean). The bounds concern proof length in this calculus and allow longer proofs.

The [hierarchy](lean/Q5Bounds/Q5/Lower/Cantor.lean) starts at $f_0(n)=n+1$, iterates $n+1$ times at successors and uses $\omega[n]=n+1$, $\varepsilon_0[0]=1$, $\varepsilon_0[n+1]=\omega^{\varepsilon_0[n]}$.

## Identifying the large-cardinal axiom

[`Pair`](lean/SuperReading.lean) requires uncountable cardinals $\kappa<\mu<\tau$ and a normal fine $\kappa$-complete ultrafilter on $\mathcal P(\tau)$ concentrating on the two simultaneous equations

$$
\operatorname{otp}(x\cap\mu)=\kappa,\qquad \operatorname{otp}(x)=\mu .
$$

Here $\mu$ is the first image $j(\kappa)$ and $\tau$ the second image $j^2(\kappa)$. The quantifiers in [`ManyFirst`](lean/SuperReading.lean) are

$$
\forall\alpha\ \exists\kappa>\alpha\ \forall\beta\ \exists\mu>\beta\ \exists\tau\;\operatorname{Pair}(\kappa,\mu,\tau).
$$

The critical point $\kappa$ is fixed before $\beta$ is chosen. We use the measure formulation corresponding to [Tsaprounis's super $n$-huge convention](https://myria.math.aegean.gr/~ktsap/ultrahuge_cardinals.pdf#page=2). The Lean objects are ultrafilters and order types. Class embeddings explain the names of the two images.

The [encoded sentence](lean/Two/Theory.lean) directly requires unbounded second images. [`first_iff_last`](lean/SuperTwo.lean) proves equivalence to unbounded first images for the very same $\kappa$. Thus [`theory_in_sets`](lean/CertMembershipSemantics.lean) proves that the standard set universe satisfies the [pure membership theory `Theory2`](lean/CertMembershipTheory.lean) precisely when `ManyFirst` holds. The semantic identification and the numerical lower bound have separate proofs.

| Claim | Lean entry point |
| --- | --- |
| Full inequality in the pure language | [`witness_chain`, `super_two_lower_bound`](lean/SuperConclusion.lean) |
| Three barriers from the column-64 event alone | [`at_column64`](lean/SuperConclusion.lean) |
| Bounded reflection and witness extraction | [`bounded_reflection`, `witness_budget`](lean/Q5Bounds/Q5/Lower.lean) |
| Equivalence of targets and the two unbounded quantifiers | [`Pair.repeatTarget`, `Last.first`, `super_models_iff`](lean/SuperTwo.lean) |
| A 3-huge cardinal gives a first row of period 32 | [`ThreeHuge.three_huge_q5`](lean/ThreeHuge.lean) |
| Agreement of the two table definitions | [`SameThreshold`](lean/CombinedBase.lean) |

## Sources

This proof adapts the Hilbert coding, internal reflection, forcing and finite-table arguments of [Adam P. Goucher's q5_bounds](https://github.com/apgoucher/q5_bounds/tree/4997b0cf25f2ae8cf2633c07cab80b379aacd09c). The upstream target is ZFC with a proper class of 1-superhuge cardinals. Here the graph and forcing arguments retain two successive images and the finite premise is lowered to the word above. Files under `Hub` group many short modules and mark each original name in a comment.

The first-order foundation is the YesMetaZFC fragment distributed by [BMS-Well-Ordering-Lean](https://github.com/EgoFakeFantasy/BMS-Well-Ordering-Lean). Its [notice](lean/Q5Bounds/Foundation/NOTICE) and [license](lean/Q5Bounds/Foundation/LICENSE) are included. The 3-huge development comes from [laver-table-results](https://github.com/hzyhhzy/laver-table-results/tree/87ce95c095c13f36979001b8568db7c0a72a6381/three-huge).
