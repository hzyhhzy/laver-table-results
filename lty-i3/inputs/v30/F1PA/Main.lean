import F1PA.Readback
import F1PA.Interpret
import F1PA.Schemes

/-! Assembly of the PA target and independent semantic tests. -/
namespace F1PA
open Laver.Arith
noncomputable section

/-- Replacing d by e in the two-variable predicate Prf(q,d). -/
def qe : Sub 2 3 := Fin.cases (.var 0) (fun _ => .var 2)

/-- ∀ q d (Prf_seg(d,q) → ∃ e Prf_cone(e,q)). -/
def ProofTranslation : Form 0 :=
  .all (.all ((Prf .seg).imp (.ex ((Prf .cone).sub qe))))

theorem closed_sub {n : Nat} {p : Form 0} (h : PA p) (s : Sub 0 n) :
    Proof [] (p.sub s) := by
  induction n with
  | zero =>
    have e : s = Term.var := funext fun i => Fin.elim0 i
    rw [e,sub_identity]; exact h
  | succ n ih =>
    let t : Sub 0 n := fun i => Fin.elim0 i
    have g : Proof [] ((p.sub t).sub (Sub.shift n)) := liftProof (ih t)
    have e : (fun i => (t i).sub (Sub.shift n)) = s := funext fun i => Fin.elim0 i
    rwa [sub_trans,e] at g

theorem binary {n : Nat} {p : Form 2} (h : PA (.all (.all p))) (s : Sub 2 n) :
    Proof [] (p.sub s) := by
  let t : Sub 0 n := fun i => Fin.elim0 i
  have a : Proof [] (.all (.all (p.sub t.up.up))) := closed_sub h t
  have b : Proof [] (((p.sub t.up.up).sub (Sub.plug (s 1)).up).inst (s 0)) :=
    .spec (.spec a (s 1)) (s 0)
  rw [Form.inst,sub_trans,sub_trans] at b
  have e : (fun i => (t.up.up i).sub (fun j => ((Sub.plug (s 1)).up j).sub (Sub.plug (s 0)))) = s := by
    funext i
    cases i using Fin.cases with
    | zero => rfl
    | succ j =>
      cases j using Fin.cases with
      | zero => exact lift_drop (s 1) (s 0)
      | succ k => exact Fin.elim0 k
  rwa [e] at b

theorem transfer_indices (p : Form 2) :
    (p.sub qe).sub qd.up = (p.sub qd).sub changeTape := by
  rw [sub_trans,sub_trans]
  apply congrArg (fun t => p.sub t)
  funext i
  cases i using Fin.cases with
  | zero => rfl
  | succ j =>
    cases j using Fin.cases with
    | zero => rfl
    | succ k => exact Fin.elim0 k

theorem tape_map (h : PA ProofTranslation) : TapeMap := by
  have g : Proof [] (((Prf .seg).sub qd).imp (.ex (((Prf .cone).sub qe).sub qd.up))) :=
    binary (p := (Prf .seg).imp (.ex ((Prf .cone).sub qe))) h qd
  rw [transfer_indices] at g
  exact g

/-- This theorem really constructs a derivation in the object calculus.
Its three inputs have NOT been discharged in this project. -/
theorem assemble (refute : Refute .cone) (convert : PA ProofTranslation) (run : RunCode) :
    PA (Form.iff Tot (RF .seg)) :=
  via_cone refute (tape_map convert) run

namespace StdN

def values (a b : Nat) := push (push empty a) b
def receives (k : Kind) (b a d u q : Nat) : Prop :=
  sat (push (values b a) u) Instance ∧ sat (values u q) Translation ∧ sat (values q d) (Prf k)

theorem check_iff (k : Kind) (b a d : Nat) :
    sat (push (values b a) d) (Check k) ↔ ∃ u q, receives k b a d u q := by
  rw [Check,sat_ex]
  apply exists_congr
  intro u
  have ei : (fun i => val (push (push (values b a) d) u) ((Sub.shift 2).up i)) =
      push (values b a) u := by
    funext i
    cases i using Fin.cases with
    | zero => rfl
    | succ j => rfl
  rw [sat_and,sat_sub,ei,Body,sat_ex,← exists_and_left]
  apply exists_congr
  intro q
  let ρ := push (push (push (values b a) d) u) q
  have et : (fun i => val ρ (keepTwo i)) = values u q := by
    funext i
    cases i using Fin.cases with
    | zero => rfl
    | succ j => cases j using Fin.cases with
      | zero => rfl
      | succ k => exact Fin.elim0 k
  have ep : (fun i => val ρ (qd i)) = values q d := by
    funext i
    cases i using Fin.cases with
    | zero => rfl
    | succ j => cases j using Fin.cases with
      | zero => rfl
      | succ k => exact Fin.elim0 k
  change _ ∧ sat ρ _ ↔ _
  rw [sat_and,Translated,Document,sat_sub,sat_sub,et,ep]
  rfl

theorem rf_correct (k : Kind) : sat empty (RF k) ↔
    ∀ b a d u q, receives k b a d u q → sat (values b a) Eval := by
  have h := (sat_iff ..).mp (sound_PA (simplify_reflection k))
  rw [h]
  change (∀ b a, sat (values b a) (verified k) → sat (values b a) Eval) ↔ _
  simp only [verified,sat_ex,check_iff]
  constructor
  · exact fun f b a d u q g => f b a ⟨d,u,q,g⟩
  · rintro f b a ⟨d,u,q,g⟩; exact f b a d u q g

theorem consequence (h : Target) :
    F1.Total ↔ ∀ b a d u q, receives .seg b a d u q → sat (values b a) Eval :=
  tot_correct.symm.trans (((sat_iff ..).mp (sound_PA h)).trans (rf_correct .seg))

end StdN
end
end F1PA
