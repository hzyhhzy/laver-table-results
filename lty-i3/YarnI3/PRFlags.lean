import YarnI3.PRMinus

/-! Tests use zero for true, in accordance with Presentation.member and Presentation.before. -/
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

open Classical
open LTF.A.Model (le_antisymm succ_le_of_lt)

def flag (P : Prop) : M := if P then num 0 else num 1
def branch (p t f : PR n) : PR n := .loop p t (wk (wk f))
def conj (p q : PR n) := branch p q (numeralPR 1)
def disj (p q : PR n) := branch p .zero q
def inv (p : PR n) := branch p (numeralPR 1) .zero
def testLe (p q : PR n) := branch (minus p q) .zero (numeralPR 1)
def testEq (p q : PR n) := conj (testLe p q) (testLe q p)
def testLt (p q : PR n) := testLe (.succ p) q

theorem one_ne : (num 1 : M) ≠ num 0 := by rw [LTF.A.Model.numeral 0]; exact succ_ne_zero _

theorem flag_zero {P : Prop} : (flag P : M) = num 0 ↔ P := by
  by_cases h : P <;> simp [flag,h,one_ne]

theorem branch_run (h : E.run p x a) (u : E.run q x b) (v : E.run g x c) :
    E.run (branch p q g) x (if a = num 0 then b else c) := by
  refine E.loop (fun i => if i = num 0 then b else c) ?_ h ?_ ?_
  · have e : (fun i y : M => (if i = num 0 then b else c) = y) =
        (fun i y => (i = num 0 ∧ b = y) ∨ (i ≠ num 0 ∧ c = y)) := by
      funext i y
      by_cases k : i = num 0 <;> simp [k]
    rw [e]
    exact dp_or (dp_and (dp_eq (dt_var 0) (dt_const _)) (dp_eq (dt_const _) (dt_var 1)))
      (dp_and (dp_not (dp_eq (dt_var 0) (dt_const _))) (dp_eq (dt_const _) (dt_var 1)))
  · rwa [ite_eq_left rfl]
  intro i
  rw [ite_eq_right (succ_ne_zero i)]
  exact lift_run (lift_run v _) _

variable {P Q : Prop}

theorem conj_run (h : E.run p x (flag P)) (u : E.run q x (flag Q)) :
    E.run (conj p q) x (flag (P ∧ Q)) := by
  have e := branch_run h u (numeral_run E x 1)
  simp only [flag_zero] at e
  by_cases c : P <;> simpa [conj,flag,c] using e

theorem disj_run (h : E.run p x (flag P)) (u : E.run q x (flag Q)) :
    E.run (disj p q) x (flag (P ∨ Q)) := by
  have e := branch_run h (E.zero _) u
  simp only [flag_zero] at e
  by_cases c : P <;> simpa [disj,flag,c] using e

theorem inv_run (h : E.run p x (flag P)) : E.run (inv p) x (flag (¬ P)) := by
  have e := branch_run h (numeral_run E x 1) (E.zero _)
  simp only [flag_zero] at e
  by_cases c : P <;> simpa [inv,flag,c] using e

theorem le_run (h : E.run p x a) (u : E.run q x b) :
    E.run (testLe p q) x (flag (le a b)) := by
  have e := branch_run (minus_run h u) (E.zero _) (numeral_run E x 1)
  simp only [remain_zero] at e
  exact e

theorem eq_run (h : E.run p x a) (u : E.run q x b) :
    E.run (testEq p q) x (flag (a = b)) := by
  have e : le a b ∧ le b a ↔ a = b :=
    ⟨fun t => le_antisymm t.1 t.2,fun t => ⟨.inr t,.inr t.symm⟩⟩
  rw [← e]
  exact conj_run (le_run h u) (le_run u h)

theorem lt_run (h : E.run p x a) (u : E.run q x b) :
    E.run (testLt p q) x (flag (lt a b)) := by
  have e : le (S a) b ↔ lt a b :=
    ⟨lt_of_lt_of_le (lt_succ_self a),succ_le_of_lt⟩
  rw [← e]
  exact le_run (E.succ h) u

end Bounded

end
end YarnI3
