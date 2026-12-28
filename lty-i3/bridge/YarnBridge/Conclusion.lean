import YarnBridge.OneOrder

/-!
纸面证明由曹知秋完成，Lean 4 形式化由曹知秋与 hzyhhzy 共同完成。
Paper proof by Zhiqiu Cao (曹知秋).
Lean 4 formalization by Zhiqiu Cao (曹知秋) and hzyhhzy.
The proof uses F1Segments v30 and Roger Hu's laver-reflection.

The second theorem derives both ordinal existence claims and the strict
comparison from PR well-order soundness of the first-order trace scheme T₁. -/
namespace YarnBridge
open YarnI3 YarnI3.Dyadic

theorem LTY₁_gt_ZFC_I3_of_exists
    (h : ∃ H : Periods, WellFounded (yarn H).lt) :
    ∃ (H : Periods) (wf : WellFounded (yarn H).lt) (S : Sound),
      LTY H wf > PTO S :=
  target_iff.mpr h

theorem LTY₁_gt_PTO_ZFC_I3
    (sound_T₁ : ∀ D : Presentation, Traces.Proves D → D.sound) :
    ∃ (H : Periods) (wf : WellFounded (yarn H).lt) (S : Sound),
      LTY H wf > PTO S :=
  target_of_trace_sound sound_T₁

/-- Both directions hold without an ambient soundness hypothesis. -/
theorem LTY₁_gt_PTO_ZFC_I3_iff :
    (∃ (H : Periods) (wf : WellFounded (yarn H).lt) (S : Sound),
      LTY H wf > PTO S) ↔
    (∀ D : Presentation, Traces.Proves D → D.sound) :=
  target_iff_trace_sound

/-- An equivalent premise using only one concrete linear order on a PR subdomain
of the natural numbers. Neither the hypothesis nor that order mentions proofs. -/
theorem LTY₁_gt_PTO_ZFC_I3_iff_WF :
    (∃ (H : Periods) (wf : WellFounded (yarn H).lt) (S : Sound),
      LTY H wf > PTO S) ↔ WellFounded Bounded.KB.Series.test.lt :=
  target_iff_one

end YarnBridge
