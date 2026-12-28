import YarnI3.PRQuantifiers

/-! Compile v30 bounded matrices to the primitive recursive language used by the ordinal comparison. -/
namespace YarnI3
open F1PA.Sets
open LTF.HUGE.Standard (PureZF)
open LTF.HUGE.Standard.Template
open LTF.B LTF.B.Fm
open LaverReflection (N T Z)
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 9800
variable {X Y U : Type} {r : X → X → Prop} {s : Y → Y → Prop} {t : U → U → Prop}

namespace Bounded
open LTF.A.Model (Ops IsPA num S le lt zero_le lt_succ_self le_refl lt_of_le_of_lt
  lt_of_lt_of_le lt_trans le_trans le_of_lt lt_irrefl add mul pow DP DT Definable Definable₂
  dt_var dt_const dt_add dt_mul dt_pow dp_eq dp_lt dp_and dp_or dp_imp dp_all dp_ex dp_not)
open scoped F1PA.Sets.World LTF.HUGE.Finite
attribute [local instance] World.pa
variable {M : Type} [Ops M] [IsPA M] {n k : Nat}

open LTF.A.Model (numeral add_zero add_succ mul_zero mul_succ pow_zero pow_succ zero_or_succ
  succ_ne_zero succ_inj not_lt_zero lt_succ)
variable {E : Engine M} {x : Fin n → M} {a b c i j : M} {p q g : PR n}

open F1PA (Matrix)
open LTF.A.Model (sat val sat_ex sat_and val_lift)
open LTF.A.Model.Cutoff (dp_sat)
open Laver.Arith (Term Form)
open F1PA.Internal (every_iff either_iff)

def test : {n : Nat} → Matrix n → PR n
  | _,.eq a b => testEq (termPR a) (termPR b)
  | _,.lt a b => testLt (termPR a) (termPR b)
  | _,.both p q => conj (test p) (test q)
  | _,.either p q => disj (test p) (test q)
  | _,.some t p => somePR (termPR t) (test p)
  | _,.every t p => allPR (termPR t) (test p)

omit [IsPA M] in
theorem body_def (x : Fin n → M) (φ : Form (n+1)) :
    Definable (fun i => sat (cons i x) φ) := by
  refine dp_sat φ (fun e : Fin 1 → M => cons (e 0) x) ?_
  intro j
  cases j using Fin.cases with
  | zero => exact dt_var 0
  | succ j => exact dt_const (x j)

omit [IsPA M] in
theorem sat_some (x : Fin n → M) (t : Term n) (φ : Matrix (n+1)) :
    sat x (Matrix.some t φ).form ↔ ∃ i, lt i (val x t) ∧ sat (cons i x) φ.form := by
  rw [Matrix.form,sat_ex]
  apply exists_congr
  intro i
  rw [sat_and,sat,val,val_lift]
  exact Iff.rfl

omit [IsPA M] in
theorem sat_every (x : Fin n → M) (t : Term n) (φ : Matrix (n+1)) :
    sat x (Matrix.every t φ).form ↔ ∀ i, lt i (val x t) → sat (cons i x) φ.form :=
  every_iff t φ.form x

theorem run_test (E : Engine M) (x : Fin n → M) (φ : Matrix n) :
    E.run (test φ) x (flag (sat x φ.form)) := by
  induction φ with
  | eq a b => exact eq_run (term_run E x a) (term_run E x b)
  | lt a b => exact lt_run (term_run E x a) (term_run E x b)
  | both a b h u =>
    rw [Matrix.form,sat_and]
    exact conj_run (h x) (u x)
  | either a b h u =>
    rw [Matrix.form,either_iff]
    exact disj_run (h x) (u x)
  | some t q h =>
    rw [sat_some]
    exact some_run (term_run E x t) (body_def x q.form) (fun i => h _)
  | every t q h =>
    rw [sat_every]
    exact all_run (term_run E x t) (body_def x q.form) (fun i => h _)

theorem natural_test (x : Fin n → Nat) (φ : Matrix n) :
    (test φ).eval x = 0 ↔ sat x φ.form := by
  have e : (test φ).eval x = flag (sat x φ.form) := run_test natural x φ
  rw [e]
  exact flag_zero

theorem world_test (A : World X) (x : Fin n → A.NatIn) (φ : Matrix n) :
    (test φ).Accepts A.rel (fun j => (x j).val) ↔ sat x φ.form := by
  have d : Actual A (test φ) x (flag (sat x φ.form)) := run_test (world A) x φ
  unfold Actual at d
  unfold PR.Accepts
  simp only [d,exists_eq_right]
  exact ⟨fun h => flag_zero.mp (Subtype.ext (h.unique A.U A.zero_ok)),
    fun h => by rw [flag_zero.mpr h]; exact A.zero_ok⟩

end Bounded

end
end YarnI3
