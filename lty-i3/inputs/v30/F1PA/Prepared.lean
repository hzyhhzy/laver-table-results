import F1PA.Produce
import F1PA.Collection

/-! Two simultaneous outputs precede the actual ZF proof. This file
separates those outputs from the obligation to prove the translated formula. -/
namespace F1PA
open Laver.Arith (Term Form Proof PA Sub)
open LTF.A.Model
noncomputable section

/-- Free slots b, a. Bound slots u, q. -/
def Prepared : Form 2 :=
  .ex (Instance.and (.ex (Translation.sub
    (fun i => .var ⟨i.val, Nat.lt_trans i.isLt (by decide)⟩ : Sub 2 4))))

namespace Internal
variable {M : Type} [Ops M]
theorem prepared_iff (b a : M) : sat (values b a) Prepared ↔
    ∃ u q, sat (push (values b a) u) Instance ∧ sat (values u q) Translation := by
  rw [Prepared,sat_ex]
  apply exists_congr; intro u
  rw [sat_and,sat_ex,← exists_and_left]
  apply exists_congr; intro q
  rw [sat_sub]
  have e : (fun i : Fin 2 => val (ext q (ext u (values b a)))
      (.var ⟨i.val,Nat.lt_trans i.isLt (by decide : 2 < 4)⟩)) = values u q := by
    funext i
    cases i using Fin.cases with
    | zero => rfl
    | succ j =>
      cases j using Fin.cases with
      | zero => rfl
      | succ k => exact Fin.elim0 k
  rw [e]

def receives (k : Kind) (b a d u q : M) : Prop :=
  sat (push (values b a) u) Instance ∧ sat (values u q) Translation ∧ sat (values q d) (Prf k)

theorem check_iff (k : Kind) (b a d : M) :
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
  change sat (push (push (values b a) d) u) _ ↔ _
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

variable [IsPA M]
theorem rf_correct (k : Kind) : sat (empty (M:=M)) (RF k) ↔
    ∀ b a d u q : M, receives k b a d u q → sat (values b a) Eval := by
  have h := (sat_iff ..).mp (sound (simplify_reflection k) (empty (M:=M)))
  rw [h]
  change (∀ b a : M, sat (values b a) (verified k) → sat (values b a) Eval) ↔ _
  simp only [verified,sat_ex,check_iff]
  constructor
  · exact fun f b a d u q g => f b a ⟨d,u,q,g⟩
  · rintro f b a ⟨d,u,q,g⟩; exact f b a d u q g

end Internal

theorem prepared_quote (p : Matrix 2) :
    Proof [] (specialize2 Prepared (Matrix.quote1 p).lift args) := by
  apply Internal.complete₁
  intro M _ _ x
  rw [Internal.specialization,Internal.val_push,Internal.prepared_iff]
  exact Tr.produce p x

theorem calculation_prepared :
    PA (.all (specialize2 Prepared calculationCode.lift args)) :=
  .gen (prepared_quote calculationMatrix)

/-- Remaining ZF task on an already substituted and translated calculation. -/
def ZFRun : Prop :=
  ∀ (M : Type) [Ops M] [IsPA M] (x u q : M),
    Internal.Written x u → Tr.Numeral u →
    sat (Internal.values (Internal.filled u calculationMatrix) q) Translation →
    ∃ d, sat (Internal.values q d) (Prf .seg)

theorem generate_of_zf (h : ZFRun) : generated := by
  apply Internal.complete₁ (p := specialize2 (verified .seg) calculationCode.lift args)
  intro M _ _ x
  rw [Internal.specialization,Internal.val_push,verified,sat_ex]
  obtain ⟨u,w,g⟩ := Tr.synchronized x
  obtain ⟨q,t⟩ := Tr.one_block calculationMatrix g
  obtain ⟨d,r⟩ := h M x u q w g t
  exact ⟨d,(Internal.check_iff ..).mpr ⟨_,q,Internal.fill_instance calculationMatrix w,t,r⟩⟩

theorem upper_of_zf (h : ZFRun) : PA ((RF .seg).imp Tot) :=
  upper (concreteRun (generate_of_zf h) proof_decoded)

def ReadBack (k : Kind) : Prop :=
  ∀ (M : Type) [Ops M] [IsPA M], sat (Internal.empty (M:=M)) Tot →
    ∀ b a d u q : M, Internal.receives k b a d u q → sat (Internal.values b a) Eval

theorem lower_iff (k : Kind) : PA (Tot.imp (RF k)) ↔ ReadBack k := by
  constructor
  · intro p M _ _ h
    exact (Internal.rf_correct k).mp (sound p (Internal.empty (M:=M)) h)
  · intro h
    apply completeness
    intro M _ _ ht
    exact (Internal.rf_correct k).mpr (h M ht)

theorem finish_direct (s : ReadBack .seg) (z : ZFRun) : Target :=
  Proof.pair ((lower_iff .seg).mpr s) (upper_of_zf z)

end
end F1PA
