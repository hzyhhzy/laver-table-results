import F1PA.Reduction

/-! Abstract away the instance and arithmetic translation when replacing
the proof tape. This uses the object PA rules for arbitrary codes. -/
namespace F1PA
open Laver.Arith
noncomputable section
variable {n m : Nat} {Γ : Context n}

def consSub (t : Term n) (s : Sub m n) : Sub (m+1) n := Fin.cases t s

theorem witness_sub {P : Form (m+1)} {s : Sub m n} (t : Term n)
    (h : Proof Γ (P.sub (consSub t s))) : Proof Γ ((Form.ex P).sub s) := by
  change Proof Γ (Form.ex (P.sub s.up))
  apply Proof.exI t
  rw [Form.inst,sub_trans]
  have e : (fun i => (s.up i).sub (Sub.plug t)) = consSub t s := by
    funext i; cases i using Fin.cases with
    | zero => rfl
    | succ i => exact lift_drop _ _
  rw [e]; exact h

/-- Slot order is newest first. At depth 6, e,q,u,d,a,b are available.
We re-use the old q,u,a,b while selecting e as the replacement proof. -/
def sBA : Sub 2 6 := fun i => .var ⟨i.val+4,by omega⟩
def sBAD : Sub 3 6 := consSub (.var 0) sBA
def sBADU : Sub 4 6 := consSub (.var 2) sBAD
def changeTape : Sub 5 6 := consSub (.var 1) sBADU

def InstD : Form 4 := Instance.sub (Sub.shift 2).up

theorem same_instance : InstD.lift.lift = InstD.sub sBADU := by
  unfold InstD Form.lift
  rw [sub_trans,sub_trans,sub_trans]
  apply congrArg (fun s => Instance.sub s)
  funext i
  cases i using Fin.cases with
  | zero => rfl
  | succ j =>
    cases j using Fin.cases with
    | zero => rfl
    | succ k =>
      cases k using Fin.cases with
      | zero => rfl
      | succ l => exact Fin.elim0 l

theorem same_translation : Translated.lift = Translated.sub changeTape := by
  unfold Translated Form.lift
  rw [sub_trans,sub_trans]
  apply congrArg (fun s => Translation.sub s)
  funext i
  cases i using Fin.cases with
  | zero => rfl
  | succ j =>
    cases j using Fin.cases with
    | zero => rfl
    | succ k => exact Fin.elim0 k

theorem lift_four (P : Form 2) : P.lift.lift.lift.lift = P.sub sBA := by
  unfold Form.lift
  rw [sub_trans,sub_trans,sub_trans]
  apply congrArg (fun s => P.sub s)
  funext i; rfl

theorem reassemble {Γ : Context 6} {k : Kind}
    (i : Proof Γ InstD.lift.lift) (t : Proof Γ Translated.lift)
    (d : Proof Γ ((Document k).sub changeTape)) :
    Proof Γ (verified k).lift.lift.lift.lift := by
  rw [lift_four]
  apply witness_sub (P := Check k) (.var 0)
  apply witness_sub (P := InstD.and (Body k)) (.var 2)
  rw [same_instance] at i
  apply Proof.pair i
  apply witness_sub (P := Translated.and (Document k)) (.var 1)
  rw [same_translation] at t
  exact .pair t d

/-- Pure input to the remaining arithmetic proof compiler. No formula
legality, no truth predicate and no reflection hypothesis occur here. -/
def TapeMap : Prop :=
  Proof [] ((Document .seg).imp (.ex ((Document .cone).sub changeTape)))

theorem map_instance (f : TapeMap) : ReplaceScheme := by
  apply Proof.intro
  let Γ := [verified .seg]
  let Δ := (Check .seg)::raiseCtx Γ
  let Θ := (InstD.and (Body .seg))::raiseCtx Δ
  let Λ := (Translated.and (Document .seg))::raiseCtx Θ
  apply Proof.exE (firstHyp [] (verified .seg))
  apply Proof.exE (firstHyp (raiseCtx Γ) (Check .seg))
  have i : Proof Θ (InstD.and (Body .seg)) := firstHyp _ _
  apply Proof.exE (Proof.snd i)
  have t : Proof Λ (Translated.and (Document .seg)) := firstHyp _ _
  have g : Proof Λ ((Document .seg).imp (.ex ((Document .cone).sub changeTape))) :=
    .weak f (fun _ e => (List.not_mem_nil e).elim)
  apply Proof.exE (Proof.mp g (Proof.snd t))
  exact reassemble (k := .cone)
    (addHyp (liftProof (addHyp (liftProof (Proof.fst i)) _)) _)
    (addHyp (liftProof (Proof.fst t)) _) (firstHyp _ _)

theorem target_of_tapes (e : Extract) (c : TapeMap) (r : RunCode) : Target :=
  reduceTarget e (map_instance c) r

end
end F1PA
