# LTY_1 and the proof-theoretic ordinal of ZFC + I3 · [中文版](README.zh-CN.md)

**Paper proof by [Zhiqiu Cao (曹知秋)](https://github.com/ZhiqiuCao).**

**Lean 4 formalization by Zhiqiu Cao (曹知秋) and [hzyhhzy](https://github.com/hzyhhzy).**

纸面证明由曹知秋完成，Lean 4 形式化由曹知秋与 hzyhhzy 共同完成。

[Main theorems](bridge/YarnBridge/Conclusion.lean) · [Standalone check](bridge/VerifyLTY.lean) · [Lean output](reports/VerifyLTY.txt) · [Dependencies and audits](docs/verification.md)

Assume that the first-order trace scheme $T_1$ is sound for primitive recursive well-order claims, as in Section 1 of [Cao's manuscript 2230](https://github.com/ZhiqiuCao/AI-for-googology/blob/main/googology-related-en/02_Yarn_Order_Types_and_Trace_Chain_Ordinals.pdf). Then

$$
\mathrm{LTY}_1 > \mathrm{PTO}(\mathrm{ZFC}+I3), \qquad
\mathrm{LTY}_1 = \lambda_1 = |T_1| = |T_{\rm seg}|.
$$

Both schemes extend ZF by one axiom per standard positive width. Soundness means that every primitive recursive presentation the scheme proves to be a well-order really is a well-order. The formalization uses primitive recursive subdomains of the natural numbers.

[Conclusion.lean](bridge/YarnBridge/Conclusion.lean) states the comparison with the assumption and the existence witnesses exposed.

```lean
theorem LTY₁_gt_PTO_ZFC_I3
    (sound_T₁ : ∀ D : Presentation, Traces.Proves D → D.sound) :
    ∃ (H : Periods) (wf : WellFounded (yarn H).lt) (S : Sound),
      LTY H wf > PTO S
```

Here `H` says that first-row periods are unbounded. The proof derives well-foundedness of the direct limit (`wf`) and soundness for the ZFC + I3 well-order claims (`S`). **The existence of LTY_1 remains conditional.** Once `H` and `wf` are given, [`LTY_gt_PTO`](bridge/YarnBridge/Comparison.lean) establishes the strict comparison directly.

## Reproduce the check

Use Lean 4.34.1, Lake and Python 3.10 or later. From this directory run

```sh
python -X utf8 verify.py
```

The repository includes all 420 Lean modules needed from F1Segments v30. The first run downloads the pinned [laver-reflection source](https://github.com/Rogerhu12/laver-reflection/tree/90b46bfe40481994ea73a3d79de9dd3b9ff8423b), verifies its SHA-256, builds the main theorem and checks its type and axioms. To work offline, add `--hu /path/to/upstream.tar.gz` with the [pinned tarball](https://codeload.github.com/Rogerhu12/laver-reflection/tar.gz/90b46bfe40481994ea73a3d79de9dd3b9ff8423b). A short checkout path helps on Windows.

For all three projects, their declaration audits and a fresh kernel replay, run

```sh
python -X utf8 verify.py --full --fresh
```

Once dependencies are in place, the shortest manual check is

```sh
cd bridge
lake build YarnBridge.Conclusion
lake env lean VerifyLTY.lean
```

## What makes the comparison strict?

The [ordinal definition](YarnI3/Comparison.lean) takes the supremum over all primitive recursive presentations with a checked ZFC + I3 proof. Bounding each order separately below $\mathrm{LTY}_1$ would still allow equality at the supremum. The proof gives **one proper initial segment containing copies of every order in the family**.

1. [Finite trials](YarnI3/UniformTrials.lean) turn failure of a uniform bound into finite counterexamples with arbitrarily strong growth requirements.
2. [Model construction](YarnI3/SegReduction.lean) turns these into a width-one witness and a real recording a counterexample, with the checks valid over the model's entire natural number domain.
3. [Forcing and I3](bridge/YarnBridge/ChoiceI3.lean) produce a rank segment satisfying ZFC + I3 that can read this real. This contradicts the checked proof. [Comparison](bridge/YarnBridge/Comparison.lean) derives soundness and the common bound.
4. [The trace scheme](YarnI3/TraceEquality.lean) and [the segment scheme](YarnI3/SegmentEquality.lean) yield the two equalities. [Manuscript](bridge/YarnBridge/Manuscript.lean) uses pointwise stable table actions and the version of I3 with a cofinal critical sequence.

## Related statements

| File | Theorem or consequence |
|---|---|
| [Conclusion](bridge/YarnBridge/Conclusion.lean) | Including the existence of both ordinals, the target is equivalent to soundness of $T_1$ for the specified claims. |
| [Ordinary](bridge/YarnBridge/Ordinary.lean) | Using the usual primitive recursive syntax and the least-element definition of well-order gives the same supremum. |
| [FiniteWidths](bridge/YarnBridge/FiniteWidths.lean) | At every sufficiently large fixed width, a single primitive recursive record order strictly exceeds the ZFC + I3 ordinal and lies strictly below $\mathrm{LTY}_1$. |
| [OneOrder](bridge/YarnBridge/OneOrder.lean) | A single explicit primitive recursive linear order captures the existence premise. This also separates the axiom schemes from their internally universally quantified versions. |

## Sources and scope

- Zhiqiu Cao's [manuscript 2230](https://github.com/ZhiqiuCao/AI-for-googology/blob/main/googology-related-en/02_Yarn_Order_Types_and_Trace_Chain_Ordinals.pdf) studies $\mathrm{LTY}_1$ and trace ordinals. [Manuscript 2237](https://github.com/ZhiqiuCao/AI-for-googology/blob/main/googology-related-en/10_Proof_Theoretic_Strength_of_Tseg_and_Tm.pdf) studies the comparison of theories. The formal proof constructs the extension needed for the width-one argument directly. It leaves the general condition in Appendix B of 2237 open.
- The [selected v30 sources](inputs/v30) come from Cao's F1Segments project, associated with [manuscript 2234](https://github.com/ZhiqiuCao/AI-for-googology/blob/main/googology-related-en/07_F1_Totality_and_Segment_Iteration_Reflection.pdf). Its separate PA reflection equivalence is outside the present theorem.
- Roger Hu's [laver-reflection](https://github.com/Rogerhu12/laver-reflection/tree/90b46bfe40481994ea73a3d79de9dd3b9ff8423b) supplies foundational and forcing results. The [linking script](bridge/prepare.py) checks overlapping definitions before generating additional imports.
- The [Chinese guide](README.zh-CN.md) indexes the proof by module. It includes [definitions](docs/definitions.zh-CN.md), [strictness](docs/comparison.zh-CN.md), [finite ranks and forcing](docs/finite-ranks.zh-CN.md), [trace chains](docs/trace.zh-CN.md) and [the single test order](docs/single-order.zh-CN.md).
