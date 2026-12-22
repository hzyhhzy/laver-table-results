# A 3-huge cardinal suffices for the existence of $q(5)$ · [中文](README.zh-CN.md)

**Update.** [An almost 3-huge cardinal suffices](../three-huge-boundary/ALMOST.md). The [joint theorem](../three-huge-boundary/README.md) also compares the two kinds of cardinals and bounds proof length at period 512.

Let $A_m$ be the ordinary binary Laver table of size $2^m$, with zero as the last residue. Write $p_m$ for the **least positive period** of its first row.

$$
\boxed{H(3)\ \Longrightarrow\ \exists!\,n\in\mathbb N\,
       \bigl(p_n=32\ \land\ \forall m<n,\ p_m<32\bigr).}
$$

This unique $n$ is $q(5)$. The [Lean theorem](lean/ThreeHuge.lean) also identifies it with the first order for which $A_n(1,16)\ne0$.

## What is assumed?

[H3](lean/ThreeHuge/Standard.lean) uses [Definition 14.1 of *Classical Laver tables and the Wholeness Axiom*](https://hexagonmath.org/pdf/2612.03816v1#page=39). There are uncountable cardinals $\kappa<\mu<\nu<\tau$ and a proper normal fine $\kappa$-complete ultrafilter $U$ on $\mathcal P(\tau)$. For $U$-almost every $x$,

$$
\operatorname{otp}(x\cap\mu)=\kappa,\qquad
\operatorname{otp}(x\cap\nu)=\mu,\qquad
\operatorname{otp}(x)=\nu .
$$

The proof starts with this measure. It constructs the algebra and its generator, then obtains an ordinary finite table. No I3 hypothesis is used. This is a sufficient condition for one threshold. It leaves open whether a weaker theory suffices and gives no bound on the length of proofs in a particular calculus.

## Why four moves suffice

The increasing enumeration of a suitable $x$, extended by one position, moves a point $r$ through $\kappa,\mu,\nu,\tau$. A lift of that map acts on a well-founded algebra of trees. Its fourth right-nested product still moves a point. A finite argument transfers that fact to a table in which $A_m(1,16)\ne0$. The first-row period can only stay constant or double.

[Proof with a map to the Lean sources](proof.md) · [Verification record](lean/verification.txt)

| Entry point | Statement |
| --- | --- |
| [ThreeHuge.q5_of_H3](lean/ThreeHuge/Standard.lean) | The canonical family has a first occurrence of exact period 32. |
| [ThreeHuge.three_huge_q5](lean/ThreeHuge.lean) | All binary table families have the same least order. The conclusion uses both the repository's `Q5At` and explicit shifts. |
| [ThreeHuge.three_huge_entry](lean/ThreeHuge.lean) | The first nonzero entry in row 1, column 16 exists. |

## Check the proof

Use Lean 4.33.1 and keep the repository layout. Lake loads the existing [finite tables](../laver_table_lower_bounds/lean/LaverLowerBounds/FiniteTable.lean) and [period lemmas](../laver_table_lower_bounds/lean/LaverLowerBounds/FinitePeriods.lean) by a relative dependency. Mathlib is pinned in [lake-manifest.json](lean/lake-manifest.json).

```sh
cd three-huge/lean
lake build ThreeHuge
lake env leanchecker --fresh ThreeHuge
```

The first build may have to compile Mathlib from source. The last command replays the declarations, including imports, in a fresh Lean kernel environment. The theorem is an implication in Lean's mathematics. The 3-huge measure is its explicit premise, and the printed axiom dependencies are `propext`, `Classical.choice` and `Quot.sound`.

[Back to the repository](../README.md)
