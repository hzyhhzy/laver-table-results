import YarnI3.PRHistory

/-! Primitive-recursive terms for the full arithmetic language, with uniform computation laws for both interpretations. -/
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

def numeralPR : Nat → PR n
  | 0 => .zero
  | j+1 => .succ (numeralPR j)

def wk (p : PR n) : PR (n+1) := p.rename Fin.succ
def plus (p q : PR n) : PR n := .loop q p (.succ (.arg 1))
def times (p q : PR n) : PR n := .loop q .zero (plus (.arg 1) (wk (wk p)))
def expn (p q : PR n) : PR n := .loop q (numeralPR 1) (times (.arg 1) (wk (wk p)))

omit [IsPA M] in
theorem lift_run (h : E.run p x a) (b : M) : E.run (wk p) (cons b x) a :=
  E.rename Fin.succ h

theorem numeral_run (E : Engine M) (x : Fin n → M) (i : Nat) : E.run (numeralPR i) x (num i) := by
  induction i with
  | zero => exact E.zero x
  | succ i ih => rw [LTF.A.Model.numeral i]; exact E.succ ih

theorem plus_run (u : E.run p x a) (v : E.run q x b) : E.run (plus p q) x (add a b) := by
  refine E.loop (fun i => add a i) ?_ v ?_ ?_
  · exact dp_eq (dt_add (dt_const _) (dt_var 0)) (dt_var 1)
  · rwa [add_zero]
  intro i
  rw [add_succ]
  exact E.succ (E.arg _ _)

theorem times_run (u : E.run p x a) (v : E.run q x b) : E.run (times p q) x (mul a b) := by
  refine E.loop (fun i => mul a i) ?_ v ?_ ?_
  · exact dp_eq (dt_mul (dt_const _) (dt_var 0)) (dt_var 1)
  · rw [mul_zero]; exact E.zero _
  intro i
  rw [mul_succ]
  exact plus_run (E.arg _ _) (lift_run (lift_run u _) _)

theorem expn_run (u : E.run p x a) (v : E.run q x b) : E.run (expn p q) x (pow a b) := by
  refine E.loop (fun i => pow a i) ?_ v ?_ ?_
  · exact dp_eq (dt_pow (dt_const _) (dt_var 0)) (dt_var 1)
  · rw [pow_zero]; exact numeral_run E x 1
  intro i
  rw [pow_succ]
  exact times_run (E.arg _ _) (lift_run (lift_run u _) _)

def termPR : Laver.Arith.Term n → PR n
  | .var i => .arg i
  | .num i => numeralPR i
  | .add p q => plus (termPR p) (termPR q)
  | .mul p q => times (termPR p) (termPR q)
  | .pow p q => expn (termPR p) (termPR q)

theorem term_run (E : Engine M) (x : Fin n → M) (t : Laver.Arith.Term n) :
    E.run (termPR t) x (LTF.A.Model.val x t) := by
  induction t with
  | var i => exact E.arg x i
  | num i => exact numeral_run E x i
  | add _ _ h u => exact plus_run h u
  | mul _ _ h u => exact times_run h u
  | pow _ _ h u => exact expn_run h u

end Bounded

end
end YarnI3
