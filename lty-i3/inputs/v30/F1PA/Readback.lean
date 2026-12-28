import F1PA.Compiler

/-! Five free number variables, in the order b,a,d,u,q. Expose every
premise of the §23 witness extraction, then discharge the existential
substitution, translation and proof binders in the PA calculus. -/
namespace F1PA
open Laver.Arith
noncomputable section

def TrueAt : Form 5 := Eval.lift.lift.lift
def TotalAt : Form 5 := Tot.lift.lift.lift.lift.lift
def Bad (k : Kind) : Form 5 :=
  InstD.lift.and (Translated.and ((Document k).and TrueAt.neg))

def Refute (k : Kind) : Prop := Proof [TotalAt] (Bad k).neg

theorem witness_of_refutation {k : Kind} (h : Refute k) :
    Proof [verified k,Tot.lift.lift] Eval := by
  let Γ := [verified k,Tot.lift.lift]
  let Δ := (Check k)::raiseCtx Γ
  let Θ := (InstD.and (Body k))::raiseCtx Δ
  let Λ := (Translated.and (Document k))::raiseCtx Θ
  apply Proof.exE (firstHyp [Tot.lift.lift] (verified k))
  apply Proof.exE (firstHyp (raiseCtx Γ) (Check k))
  have i : Proof Θ (InstD.and (Body k)) := firstHyp _ _
  apply Proof.exE (Proof.snd i)
  have d : Proof Λ (Translated.and (Document k)) := firstHyp _ _
  have t : Proof Λ TotalAt :=
    .hyp (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
  have neg : Proof Λ (Bad k).neg :=
    .mp (.weak (.intro h) (fun _ w => (List.not_mem_nil w).elim)) t
  apply Proof.reductio (q := Bad k) (p := TrueAt)
  · have s : Proof Λ InstD.lift := addHyp (liftProof (.fst i)) _
    exact .pair (addHyp s _) (.pair (addHyp (.fst d) _)
      (.pair (addHyp (.snd d) _) (firstHyp Λ TrueAt.neg)))
  · exact addHyp neg _

/-- In the direct path one may check Seg rows in the work model. -/
theorem direct (h : Refute .seg) (C : RunCode) : Target := by
  have e : PA (Tot.imp (simple .seg)) :=
    .intro (.gen (.gen (.intro (witness_of_refutation h))))
  exact Proof.pair (compose e (.snd (simplify_reflection .seg))) (upper C)

/-- The route actually stated in the manuscript goes via Cone. -/
theorem via_cone (h : Refute .cone) (f : TapeMap) (C : RunCode) : Target :=
  target_of_tapes (witness_of_refutation h) f C

end
end F1PA
