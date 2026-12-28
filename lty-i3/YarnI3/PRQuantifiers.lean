import YarnI3.PRFlags
import F1PA.Collection

/-! A bounded search is a primitive recursion over flags. Both its truth condition and the internal arithmetic definition of its partial results are needed. -/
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

open LTF.A.Model (app₁)
open Classical

def somePR (p : PR n) (q : PR (n+1)) : PR n :=
  .loop p (numeralPR 1) (disj (.arg 1) (q.rename (PR.up Fin.succ)))
def allPR (p : PR n) (q : PR (n+1)) : PR n := inv (somePR p (inv q))

omit [IsPA M] in
theorem flag_def {P : M → Prop} (h : Definable P) :
    Definable₂ (fun i y => flag (P i) = y) := by
  have e : (fun i y : M => flag (P i) = y) =
      (fun i y => (P i ∧ num 0 = y) ∨ (¬ P i ∧ num 1 = y)) := by
    funext i y
    by_cases k : P i <;> simp [flag,k]
  rw [e]
  exact dp_or (dp_and (app₁ h (dt_var 0)) (dp_eq (dt_const _) (dt_var 1)))
    (dp_and (dp_not (app₁ h (dt_var 0))) (dp_eq (dt_const _) (dt_var 1)))

omit [IsPA M] in
theorem enter {q : PR (n+1)} (h : E.run q (cons i x) a) (b : M) :
    E.run (q.rename (PR.up Fin.succ)) (cons i (cons b x)) a := by
  apply E.rename
  have e : (fun j => cons i (cons b x) (PR.up Fin.succ j)) = cons i x := by
    funext j
    cases j using Fin.cases <;> rfl
  rwa [e]

theorem some_run {q : PR (n+1)} {P : M → Prop} (h : E.run p x a)
    (d : Definable P) (u : ∀ i, E.run q (cons i x) (flag (P i))) :
    E.run (somePR p q) x (flag (∃ i, lt i a ∧ P i)) := by
  let Q := fun j => ∃ i, lt i j ∧ P i
  have D : Definable Q := by
    unfold Definable Q
    apply dp_ex
    exact dp_and (dp_lt (dt_var 0) (dt_var 1)) (app₁ d (dt_var 0))
  refine E.loop (fun j => flag (Q j)) (flag_def D) h ?_ ?_
  · have no : ¬ Q (num 0) := fun ⟨_,k,_⟩ => not_lt_zero _ k
    rw [flag,ite_eq_right no]
    exact numeral_run E x 1
  intro j
  have e : Q (S j) ↔ Q j ∨ P j := by
    constructor
    · rintro ⟨i,g,t⟩
      rcases lt_succ.mp g with l|rfl
      · exact .inl ⟨i,l,t⟩
      exact .inr t
    rintro (⟨i,g,t⟩|t)
    · exact ⟨i,lt_succ.mpr (.inl g),t⟩
    exact ⟨j,lt_succ_self _,t⟩
  rw [e]
  exact disj_run (E.arg _ 1) (enter (u j) _)

theorem all_run {q : PR (n+1)} {P : M → Prop} (h : E.run p x a)
    (d : Definable P) (u : ∀ i, E.run q (cons i x) (flag (P i))) :
    E.run (allPR p q) x (flag (∀ i, lt i a → P i)) := by
  have e : (∀ i, lt i a → P i) ↔ ¬ ∃ i, lt i a ∧ ¬ P i :=
    ⟨fun f ⟨i,l,g⟩ => g (f i l),fun f i l => byContradiction fun g => f ⟨i,l,g⟩⟩
  rw [e]
  exact inv_run (some_run h (P:=fun i => ¬P i) (dp_not d) (fun i => inv_run (u i)))

end Bounded

end
end YarnI3
