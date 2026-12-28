import F1PA.InternalDecode
import LTF.A.HoldsCollection

/-! A single bound for all existential choices in a positive formula.
Collection is used only after establishing definability of the family.
In particular the bounded universal may have nonstandard length. -/
namespace F1PA.Internal
open Laver.Arith (Form Term Sub Proof)
open LTF.A.Model LTF.A.Model.Cutoff
noncomputable section
variable {M : Type} [Ops M] {n m : Nat}

def bounded : {n : Nat} → Positive n → Env M n → M → Prop
  | _,.eq t u,ρ,_ => val ρ t = val ρ u
  | _,.lt t u,ρ,_ => lt (val ρ t) (val ρ u)
  | _,.both p q,ρ,b => bounded p ρ b ∧ bounded q ρ b
  | _,.either p q,ρ,b => bounded p ρ b ∨ bounded q ρ b
  | _,.ex p,ρ,b => ∃ x, lt x b ∧ bounded p (push ρ x) b
  | _,.every t p,ρ,b => ∀ x, lt x (val ρ t) → bounded p (push ρ x) b

theorem push_sub (s : Sub n m) (ρ : Env M m) (x : M) :
    (fun i => val (push ρ x) (s.up i)) = push (fun i => val ρ (s i)) x := by
  funext i; cases i using Fin.cases with
  | zero => rfl
  | succ i => exact val_lift ρ x (s i)

theorem either_iff (p q : Form n) (ρ : Env M n) :
    sat ρ (p.neg.imp q) ↔ sat ρ p ∨ sat ρ q := Classical.or_iff_not_imp_left.symm

theorem bounded_iff (p : Positive n) (s : Sub n m) (ρ : Env M m) (w : Term m) :
    sat ρ (p.bound s w).form ↔ bounded p (fun i => val ρ (s i)) (val ρ w) := by
  induction p generalizing m with
  | eq | lt => simp only [Positive.bound,Matrix.form,bounded,sat,val_sub]
  | both _ _ h g =>
    rw [Positive.bound,Matrix.form,sat_and,bounded,h,g]
  | either _ _ h g =>
    rw [Positive.bound,Matrix.form,either_iff,bounded,h,g]
  | ex p h =>
    rw [Positive.bound,Matrix.form,sat_ex,bounded]
    apply exists_congr; intro x
    change sat (push ρ x) _ ↔ _
    rw [sat_and,sat,val,val_push,h,push_sub,val_push]
    exact Iff.rfl
  | every t p h =>
    rw [Positive.bound,Matrix.form,every_iff,bounded,val_sub]
    apply forall_congr'; intro x
    rw [h,push_sub,val_push]

theorem bounded_fixed (p : Positive n) (ρ : Env M n) (b : M) :
    sat (push ρ b) (p.bound (Sub.shift n) (.var 0)).form ↔ bounded p ρ b :=
  bounded_iff _ _ _ _

theorem family_def (p : Positive (n+1)) (v : Env M n) :
    Definable₂ (fun x b => bounded p (push v x) b) := by
  unfold Definable₂
  have hp := dp_sat (p.bound (Sub.shift (n+1)) (.var 0)).form
    (fun e : Env M 2 => push (push v (e 0)) (e 1)) (by
      intro i
      cases i using Fin.cases with
      | zero => exact dt_var 1
      | succ j =>
        cases j using Fin.cases with
        | zero => exact dt_var 0
        | succ k => exact dt_const (v k))
  simp only [bounded_fixed] at hp
  exact hp

variable [IsPA M]
theorem enough (p : Positive n) (v : Env M n) (g : sat v p.formula) :
    Large (bounded p v) := by
  induction p with
  | eq | lt => exact ⟨num 0,fun _ _ => g⟩
  | both p q h k =>
    obtain ⟨a,b⟩ := (sat_and ..).mp g
    exact (h v a).both (k v b)
  | either p q h k =>
    rcases (either_iff ..).mp g with a|b
    · exact (h v a).map (fun _ t => Or.inl t)
    · exact (k v b).map (fun _ t => Or.inr t)
  | ex p h =>
    obtain ⟨x,hx⟩ := (sat_ex ..).mp g
    exact ((Large.bound x).both (h _ hx)).map (fun _ t => ⟨x,t⟩)
  | every t p h =>
    have a := (every_iff t p.formula v).mp g
    have d : Definable₂ (fun x b => lt x (val v t) → bounded p (push v x) b) :=
      dp_imp (dp_lt (dt_var 0) (dt_const _)) (family_def p v)
    have z := collect (val v t) _ d (by
      intro x
      by_cases e : lt x (val v t)
      · exact (h _ (a x e)).map (fun _ b _ => b)
      · exact ⟨num 0,fun _ _ u => False.elim (e u)⟩)
    exact z.map (fun _ u x hx => u x hx hx)

theorem bind (p : Positive n) (v : Env M n) (g : sat v p.formula) :
    sat v (.ex (p.bound (Sub.shift n) (.var 0)).form) := by
  obtain ⟨a,h⟩ := enough p v g
  exact (sat_ex ..).mpr ⟨S a,(bounded_fixed ..).mpr (h _ (lt_succ_self a))⟩

end
end F1PA.Internal

namespace F1PA
open Laver.Arith (Form Proof PA)
open LTF.A.Model
noncomputable section

theorem bind_certificate : Proof [] (Halt.imp certificate) := by
  apply Internal.complete₁
  intro M _ _ x
  rw [sat,← Positive.program_exact]
  exact Internal.bind Positive.program _

theorem certificate_pa : PA (.all (Form.iff Halt certificate)) :=
  .gen (.pair bind_certificate forget_bound)

end
end F1PA
