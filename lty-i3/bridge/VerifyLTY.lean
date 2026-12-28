import YarnBridge.Conclusion

/-! 纸面证明由曹知秋完成，Lean 4 形式化由曹知秋与 hzyhhzy 共同完成。
Paper proof by Zhiqiu Cao (曹知秋). Lean 4 formalization by Zhiqiu Cao and hzyhhzy.
Quick standalone check of the LTY_1 comparison. Run after
    lake build YarnBridge.Conclusion
with
    lake env lean VerifyLTY.lean
-/

open YarnI3 YarnI3.Dyadic YarnBridge

#check LTY_gt_PTO
#print axioms LTY_gt_PTO

#check LTY₁_gt_PTO_ZFC_I3
#print axioms LTY₁_gt_PTO_ZFC_I3
#check LTY₁_gt_PTO_ZFC_I3_iff
#print axioms LTY₁_gt_PTO_ZFC_I3_iff
#check LTY₁_gt_PTO_ZFC_I3_iff_WF
#print axioms LTY₁_gt_PTO_ZFC_I3_iff_WF

#check manuscript
#print axioms manuscript

example (R : ∀ D : Presentation, Traces.Proves D → D.sound) :
    ∃ (H : Periods) (wf : WellFounded (yarn H).lt) (S : Sound),
      LTY H wf > PTO S :=
  LTY₁_gt_PTO_ZFC_I3 R

example (H : Periods) (wf : WellFounded (yarn H).lt) :
    LTY H wf > PTO (YarnBridge.sound wf) :=
  LTY_gt_PTO H wf

example :
    (∃ (H : Periods) (wf : WellFounded (yarn H).lt) (S : Sound),
      LTY H wf > PTO S) ↔ WellFounded Bounded.KB.Series.test.lt :=
  LTY₁_gt_PTO_ZFC_I3_iff_WF
