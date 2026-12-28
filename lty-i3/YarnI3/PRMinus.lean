import YarnI3.PRRing

/-! Truncated subtraction, uniformly in the ambient arithmetic. Its defining graph suffices for the internal induction on the recursion counter. -/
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

open LTF.A.Model (lt_iff_add lt_trichotomy le_add_right not_lt_of_le add_left_cancel succ_add
  zero_add le_antisymm zero_lt_succ)

def Diff (a b c : M) := (lt a b ∧ c = num 0) ∨ a = add b c

theorem diff_total (a b : M) : ∃ c, Diff a b c := by
  rcases lt_trichotomy a b with h|e|h
  · exact ⟨_,.inl ⟨h,rfl⟩⟩
  · exact ⟨num 0,.inr (e.trans (add_zero _).symm)⟩
  obtain ⟨z,d⟩ := lt_iff_add.mp h
  exact ⟨_,.inr d⟩

theorem diff_unique {d : M} (h : Diff a b c) (u : Diff a b d) : c = d := by
  rcases h with ⟨h,rfl⟩|rfl <;> rcases u with ⟨t,rfl⟩|e
  · rfl
  · rw [e] at h; exact (not_lt_of_le (le_add_right ..) h).elim
  · exact (not_lt_of_le (le_add_right ..) t).elim
  exact add_left_cancel e

def remain (a b : M) := Classical.choose (diff_total a b)

theorem remain_iff : remain a b = c ↔ Diff a b c :=
  ⟨fun e => e ▸ Classical.choose_spec (diff_total a b),diff_unique (Classical.choose_spec (diff_total a b))⟩

theorem remain_def (a : M) : Definable₂ (fun i c => remain a i = c) := by
  have e : (fun i c => remain a i = c) = (fun i c => Diff a i c) :=
    funext fun i => funext fun c => propext remain_iff
  rw [e]
  exact dp_or (dp_and (dp_lt (dt_const _) (dt_var 0)) (dp_eq (dt_var 1) (dt_const _)))
    (dp_eq (dt_const _) (dt_add (dt_var 0) (dt_var 1)))

theorem remain_zero : remain a b = num 0 ↔ le a b := by
  rw [remain_iff,Diff,add_zero]
  exact or_congr (and_iff_left rfl) Iff.rfl

theorem remain_start (a : M) : remain a (num 0) = a :=
  remain_iff.mpr (.inr (zero_add _).symm)

theorem remain_succ (a b : M) :
    remain a (S b) = remain (remain a b) (num 1) := by
  rcases zero_or_succ (remain a b) with h|⟨t,h⟩
  · rw [h,remain_zero.mpr (zero_le _)]
    exact remain_zero.mpr (le_of_lt (lt_succ.mpr (remain_zero.mp h)))
  have e := (remain_iff.mp h).resolve_left fun p => succ_ne_zero _ p.2
  have d : remain (S t) (num 1) = t := by
    apply remain_iff.mpr; right
    rw [LTF.A.Model.numeral 0,succ_add,zero_add]
  rw [h,d]
  apply remain_iff.mpr; right
  rwa [succ_add,← add_succ]

def previous (p : PR n) := PR.loop p .zero (.arg 0)
def minus (p q : PR n) := PR.loop q p (previous (.arg 1))

theorem previous_run (h : E.run p x a) : E.run (previous p) x (remain a (num 1)) := by
  refine E.loop (fun i => remain i (num 1)) ?_ h ?_ ?_
  · have e : (fun i c : M => remain i (num 1) = c) = (fun i c => Diff i (num 1) c) :=
      funext fun i => funext fun c => propext remain_iff
    rw [e]
    exact dp_or (dp_and (dp_lt (dt_var 0) (dt_const _)) (dp_eq (dt_var 1) (dt_const _)))
      (dp_eq (dt_var 0) (dt_add (dt_const _) (dt_var 1)))
  · rw [remain_zero.mpr (zero_le _)]; exact E.zero _
  intro i
  have e : remain (S i) (num 1) = i := by
    apply remain_iff.mpr; right
    rw [LTF.A.Model.numeral 0,succ_add,zero_add]
  rw [e]
  exact E.arg _ 0

theorem minus_run (h : E.run p x a) (u : E.run q x b) :
    E.run (minus p q) x (remain a b) := by
  refine E.loop (remain a) (remain_def a) u ?_ ?_
  · rwa [remain_start]
  intro i
  rw [remain_succ]
  exact previous_run (E.arg _ 1)

end Bounded

end
end YarnI3
