import YarnI3.WideNames

/-! The complete internal recursion K_i of the next generator follows the i-th column of the row array, including at nonstandard i. -/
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

open YarnI3.Dyadic Scene Label Concrete SortOf
open LTF.A.Model (S le lt add lt_succ_self le_refl le_add_left le_add_right add_succ succ_add
  add_zero zero_add lt_of_le_of_lt lt_of_lt_of_le le_of_lt le_trans zero_le lt_succ zero_lt_succ
  succ_lt_succ lt_irrefl lt_trans lt_trichotomy)
open scoped F1PA.Sets.World LTF.HUGE.Finite
attribute [local instance] World.pa
namespace ArrayRows.Model
variable {H : Periods} (M : Model H) {n m : Nat}
variable {a b i j k : M.arith.X} {f g h : NumArg (names H)}

abbrev generator (n : Nat) (l : n ≤ M.extra+1) (i : M.arith.X) :=
  M.wTrace (n+1) (by omega) (M.column i)

abbrev diagonal (n : Nat) (l : n ≤ M.extra+1) (i : M.arith.X) :=
  M.wTrace (n+1) (by omega) (M.code i (S i))

theorem power_diagonal (l : n ≤ M.extra+1) (i : M.arith.X) :
    Traces.RightPower (M.R (n+4)) (M.wθ (n+1)) (M.wV (n+1))
      (M.generator n l (S i)) (M.bar (n+4) i) (M.diagonal n l i) := by
  obtain ⟨_,q,t⟩ := Wide.Listed.collect (A:=M.numbers (n+4))
    (p:=fun j => M.wTrace (n+1) (by omega) (M.code j (S i)))
    (fun x y => M.trace_row_listed (by omega) (S i) x y)
    (M.whole_frame (n+3)) (fun _ => M.in_whole _ _)
  unfold generator diagonal
  rw [M.column_succ]
  apply Wide.record (M.numbers (n+4)) q t i rfl
  intro j h
  exact M.w_compose l (M.inner_row (zero_le _) (succ_lt_succ h))
    (M.protected_row (zero_lt_succ _) _)

theorem power_link (l : n ≤ M.extra+1) (i : M.arith.X) :
    Compose (M.R (n+4)) (M.wθ (n+1)) (M.wV (n+1))
      (M.diagonal n l i) (M.generator n l (S i)) (M.generator n l i) := by
  unfold generator diagonal
  rw [M.column_succ]
  rcases zero_le i with h|h
  · rw [M.column_ne (fun e => lt_irrefl _ (e ▸ h))]
    exact M.w_compose l (M.back_row h) (M.protected_row (lt_succ_self _) _)
  subst i
  rw [M.column_zero]
  exact M.w_compose l (M.top_row (le_refl _)) (M.protected_row (lt_succ_self _) _)

theorem trace_chain (l : n ≤ M.extra+1)
    (ok : ∀ i, Traces.Allowed (M.R (n+4)) (M.wθ (n+1)) (M.wV (n+1))
      (M.wη (n+1)) (M.generator n l i)) :
    ∃ s, Traces.ChainOf (M.R (n+4)) (M.world (n+4)).w (M.wθ (n+1)) (M.wV (n+1))
      (M.wη (n+1)) s ∧ ∀ i, At (M.R (n+4)) s (M.bar (n+4) i) (M.generator n l i) := by
  obtain ⟨s,q,t⟩ := Wide.Listed.collect (A:=M.numbers (n+4))
    (p:=M.generator n l) (fun x y => M.column_listed (by omega) x y)
    (M.whole_frame (n+3)) (fun _ => M.in_whole _ _)
  refine ⟨s,⟨q,?_,?_⟩,t⟩
  · intro a h y p
    obtain ⟨i,rfl⟩ := (M.omega_exact (n+4) a).mp h
    rw [q.unique p (t i)]
    exact ok i
  intro a h
  obtain ⟨i,rfl⟩ := (M.omega_exact (n+4) a).mp h
  exact ⟨_,_,_,_,M.bar_succ _ i,t i,t (S i),M.power_diagonal l i,M.power_link l i⟩

end ArrayRows.Model

end
end YarnI3
