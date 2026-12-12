# First-row periods and Zermelo set theory · [中文](README.zh-CN.md)

[Proof](proof.md) · [中文证明](proof.zh-CN.md) · [Lean theorems](lean/ZConclusion.lean) · [Kernel replay](lean/verification.txt) · [Repository overview](../README.md)

Write $p_m$ for the least positive period of row 1 of the classical binary Laver table of size $2^m$. The main theorem is

$$
 \boxed{Z+\mathrm{Th}_{\Pi^0_1}(\mathbb N)\nvdash\forall x\,\exists m\;(p_m>x).}
$$

There is a model of the theory on the left in which **a single positive period works for the first rows of all the tables**. In its own arithmetic,

$$
 \exists P>0\ \forall m\,\forall b\quad 1*_m(P+b)=1*_m b.
$$

The proof requires no assumption about whether the standard periods are bounded. It leaves open the existence of $q(5)$.

## Theory

$Z$ includes Extensionality, Empty Set, Pairing, Union, Infinity, Power Set, Foundation, and full Separation with parameters. The extra arithmetic axioms are the true universal closures of bounded formulas in a language with exponentiation, truncated subtraction, quotient and remainder.

In consistency strength, $Z>Z_\omega>Z_2$. Every proof in finite-order arithmetic uses finitely many types. Full Separation lets $Z$ induct on the maximum type, build the required finite sequence of iterated power sets, and verify soundness for the proof. Thus $Z$ proves the consistency of $Z_\omega$ without needing a set collecting all those finite sequences. Higher types in $Z_\omega$ likewise suffice to prove the consistency of $Z_2$. See [McLarty](https://arxiv.org/abs/1102.1773) for background. The Lean argument proves nonprovability in $Z$ directly, independently of the strength comparison.

## What Lean proves

| Theorem in [ZConclusion](lean/ZConclusion.lean) | Statement |
| --- | --- |
| `Zerm.Z_not_proves` | No deduction of unboundedness from the axioms of $Z$ |
| `Zerm.Z_truePiOne_not_proves` | The same with the true arithmetic axioms enabled |
| `Zerm.countermodel` | A first-order structure satisfying the stronger theory and the negation of unboundedness |
| `Zerm.full_witness` | The least inductive set, its arithmetic, the internal tables, and their common first-row period, in one model |
| `Zerm.standard_periods` | The original arithmetic sentence means precisely unboundedness of the least positive periods over the standard natural numbers |

The [arithmetic sentence](../finite-order/lean/Unprovable.lean) codes a table of size $d=2^m$ by $d^2$ base-$d$ digits. It checks the successor rule and left self-distributivity and tests for the absence of zero among the first $x$ positive entries of row 1. Compare the [finite-table structure](../laver_table_lower_bounds/lean/LaverLowerBounds/FiniteTable.lean).

The [set-theoretic translation](lean/ZArithmeticSentence.lean) is a closed formula in a [language](lean/ZLang.lean) with just equality, membership, negation, conjunction and existential quantification. [ZAxioms](lean/ZAxioms.lean) verifies both directions between the axiom schemas and their structural meanings. [ZDeduction](lean/ZDeduction.lean) proves soundness for classical natural deduction with equality, with an optional rule for true bounded arithmetic on natural numbers. The countermodel theorem does not mention a proof system.

## Reading the proof

1. [ZSeed](lean/ZSeed.lean) uses the diagonal argument from finite tables to obtain an initial condition that already rules out unboundedness. If standard periods are bounded, [ZStandard](lean/ZStandard.lean) supplies an ordinary full hierarchy of finite levels.
2. [ZCells](lean/ZCells.lean) through [ZCertify](lean/ZCertify.lean) give a fixed-width test for labels at variable levels. A comprehension formula may quantify over the entire label domain. [ZRoad](lean/ZRoad.lean) builds the sequence of decisions and witnesses. [ZTruth](lean/ZTruth.lean) and [ZLabels](lean/ZLabels.lean) give the truth lemma and the quotient.
3. [ZTransfer](lean/ZTransfer.lean) transfers bounded arithmetic formulas in both directions. [ZRepresent](lean/ZRepresent.lean) represents the six arithmetic operations. [ZDeck](lean/ZDeck.lean) packages the common properties of the two cases.
4. [ZPair](lean/ZPair.lean) through [ZCopy](lean/ZCopy.lean) build sets from internally well-founded graphs modulo coded bisimulation. [ZOmegaGraph](lean/ZOmegaGraph.lean) constructs the least inductive set. [ZSeparation](lean/ZSeparation.lean) translates arbitrary set-theoretic formulas to prove Separation.
5. [ZRelations](lean/ZRelations.lean) represents definable numerical relations by sets of Kuratowski pairs. [ZLoop](lean/ZLoop.lean) defines recursion by quantification over closed relations. [ZOps](lean/ZOps.lean), [ZTerm](lean/ZTerm.lean), and [ZArithmeticSentence](lean/ZArithmeticSentence.lean) prove correctness for operations, terms, and first-order arithmetic formulas.
6. [ZConclusion](lean/ZConclusion.lean) combines the countermodel, arithmetic translation, and soundness. The final theorems have no large-cardinal or other conjectural hypotheses.

## Reproduction

Use Python 3.9 or later and Lean 4.33.1. From the repository root run

~~~sh
cd zermelo/lean
python -X utf8 check.py --replay
~~~

The [script](lean/check.py) uses the [pinned toolchain](lean/lean-toolchain) through Elan by default. Alternatively, pass `--lean-bin PATH` to specify a directory containing both Lean executables. It compiles 51 new modules and 58 shared dependencies in a fresh directory, one module at a time, then runs `leanchecker --fresh ZConclusion`. The repository includes all project sources. Only the Lean standard distribution is needed.

The [verification log](lean/verification.txt) ends with `Verified ZConclusion (109 modules)`. The final results use only `propext`, `Classical.choice`, and `Quot.sound` in Lean's metatheory.

## Where Replacement enters

Power Set uses all the labels at a single level above the old graph. Replacement would require a common size bound for witnesses to a definable function on a whole small domain. A common upper bound for finitely many levels does not supply this.

## Related proofs

[Finite-order arithmetic](../finite-order/README.md) · [Proof-length bounds in finite-order arithmetic](../finite-order/proof-length/README.md) · [Third-order arithmetic](../third-order/README.md) · [Second-order arithmetic via BMS](../first-row-unprovability/README.md)
