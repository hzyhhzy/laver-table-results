# First-row periods and finite-order arithmetic · [中文](README.zh-CN.md)

Let $p_m$ be the least positive period of row 1 in the classical binary Laver table of size $2^m$. Then

$$
\boxed{Z_\omega\nvdash\forall x\,\exists m\;(p_m>x).}
$$

[Proof](proof.md) · [中文证明](proof.zh-CN.md) · [Lean entry point](lean/Main.lean) · [Kernel replay log](lean/verification.txt) · [Repository overview](../README.md)

**Stronger result.** The nonprovability persists after adding every true $\Pi^0_1$ sentence of arithmetic. There is a model of that stronger theory in which every order has a table, the defining equations determine its entries uniquely, and a single positive period works for every first row.

$$
 \exists P>0\ \forall m\,\forall b\qquad 1*_m(P+b)=1*_m b.
$$

These quantifiers range over the model. If the standard periods are unbounded, the common period in this model cannot equal any standard numeral. The result leaves open the standard truth of unboundedness and the existence of $q(5)$.

## A fixed target and its proof length

For the same strengthened theory, every proof that $q(5)$ exists needs more than $2\uparrow\uparrow250$ symbols in the calculus specified in the [paper proof](proof-length/README.md). This exceeds $10^{10^{100}}$. The bound already applies to the smaller endpoint carrying the 25-row BLP. The [Lean replay](proof-length/verification.txt) covers the finite-table construction through §4.1. The proof-length argument in §§4.2–9 is on paper.

## Theory

Here $Z_\omega=\bigcup_{n\ge1} Z_n$. The sorts start with numbers, sets of numbers, sets of sets of numbers, and continue through every finite level. Proofs are finite and classical. Comprehension and induction allow arbitrary formulas, including quantifiers and parameters at any finite levels. Extensionality holds at every positive level. There is no extra choice scheme or infinitary rule.

See the [syntax](lean/Language.lean), [derivations](lean/Calculus.lean), and [model axioms independent of the calculus](lean/Model.lean). [FullLanguage](lean/FullLanguage.lean) verifies comprehension and induction also with primitive equality at every level and numerical terms in membership. The true $\Pi^0_1$ axioms use a block of universal number quantifiers followed by a bounded arithmetic matrix. Terms may include exponentiation, division, and remainder.

## From third-order arithmetic to all finite orders

1. Assume there is a proof. Its soundness in the standard model lets us construct strictly increasing maps on the natural numbers from compatible rows of finite tables. For row 1, $j(x)+1$ is the first order at which the entry in column $2^x$ is nonzero.
2. Interpret the proof again on finite paths of columns. **At each successive input sort a membership test keeps five more prefix coordinates.** Two maps align the evidence for a transported input and the legality of the original one. Both transported inputs can then be compared with the original. The defining formula may quantify arbitrarily far above the level of the set being defined.
3. Induction turns an available monotone witness bound $f$ into $D(f)(x)=f^{\circ x}(x)$. Applying this twice to $j$ requires at least $x^2$ iterations. Paths built from the same tables need only linearly many iterations for fixed height and length. A sufficiently large input gives the contradiction.

The argument requires no BMS comparison, proof-theoretic ordinal calculation, or large-cardinal hypothesis. It develops the [third-order argument](../third-order/README.md). The central steps are [stronger edges](lean/Columns.lean), [higher membership](lean/Hierarchy.lean), [uniform comparison cost](lean/Coherence.lean), [two alignments](lean/Aligned.lean), [comprehension](lean/Comprehension.lean), and the [final diagonal](lean/Obstruction.lean).

## Verified results

| Lean theorem | Content |
| --- | --- |
| [ZOmega.firstRow_unprovable](lean/Unprovable.lean#L103) | Direct syntactic nonprovability in $Z_\omega$ |
| [ZOmega.unbounded_iff](lean/Main.lean#L66) | Standard interpretation of the target as unboundedness of [least positive periods](lean/LeastPeriod.lean) |
| [ZOmega.common_period_model](lean/CommonShift.lean#L155) | Existence of all tables, uniqueness of entries, and a common positive period inside a model |
| [ZOmega.LT.nonstandard](lean/StandardCuts.lean#L98) | Under standard unboundedness, no standard numeral can be a common period in the model |
| [ZOmega.firstRow_unprovable_with_truePiOne](lean/Main.lean#L51) | Nonprovability even with all true $\Pi^0_1$ sentences |
| [ZOmega.Model.sound](lean/Soundness.lean#L59) | Soundness of the ordinary calculus in every model of the stated axioms |

## Reproduction

Use Python 3.9 or later and Lean 4.33.1. From the repository root run

~~~sh
cd finite-order/lean
python -X utf8 check.py --replay
~~~

The [verification script](lean/check.py) uses Elan by default. Alternatively, pass `--lean-bin PATH` to specify a directory containing `lean` and `leanchecker`. It builds 55 local modules and [eight shared finite-table modules](../laver_table_lower_bounds/lean/LaverLowerBounds) one at a time in a fresh directory, then runs `leanchecker --fresh Main`. The only library dependency is Lean's standard distribution.

The [check log](lean/verification.txt) ends in `Verified Main`. The main results use only `propext`, `Classical.choice`, and `Quot.sound` in the Lean metatheory.
