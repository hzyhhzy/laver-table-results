import YarnI3.WideHeights

/-! Exact action on the upper staircase and the lower critical sequence, all in the common set model. -/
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

theorem band_below {k : Nat} (d : k < m) (p : m ≤ n) :
    M.R (n+1) (M.band n k) (M.band n m) := by
  change k+1 ≤ m at d
  induction d with
  | refl => exact M.band_next p
  | @step t q ih =>
    exact (M.band_rank p).1.1.1 _ (M.band_next p) _ (ih (by omega))

theorem wθ_eq (n : Nat) : M.wθ n = M.band (n+2) n := by
  rw [← M.band_up (Nat.le_succ n),← M.band_up (Nat.le_refl n),M.band_last]

theorem wV_eq (n : Nat) : M.wV n = M.bandV (n+2) n := by
  rw [← M.bandV_up (Nat.le_succ n),← M.bandV_up (Nat.le_refl n),M.bandV_last]

theorem band_under (p : m ≤ n) :
    M.R (n+4) (M.band (n+3) m) (M.wθ (n+1)) := by
  rw [M.wθ_eq]
  exact M.band_below (by omega) (by omega)

theorem w_on_band (l : n ≤ M.extra+1) (f : NumArg (names H)) (p : m ≤ n) :
    At (M.R (n+4)) (M.raisedGraph (n+1) (by omega) f)
      (M.band (n+3) m) (M.band (n+3) (m+1)) := by
  have t := M.w_on_old l f (M.band n m)
  unfold twice at t
  rw [M.band_move f _ p,M.band_up p,M.band_up (by omega),M.band_up (by omega),
    M.band_up (by omega),M.band_up (by omega)] at t
  exact t

theorem w_on_critical (l : n ≤ M.extra+2) (f : NumArg (names H)) (i : M.arith.X) :
    At (M.R (n+3)) (M.raisedGraph n l f) (M.κ (n+3) i)
      (M.twice (n+1) (M.J f (by omega : n+1 < M.extra+6) (M.κ n i))) := by
  have t := M.up_atPair _ ((M.full l f).hit (M.κ n i))
  unfold twice at t
  rw [M.critical_up,M.critical_up,M.critical_up] at t
  exact t

theorem w_exit (l : n ≤ M.extra+2) (p : le a i) :
    At (M.R (n+3)) (M.raisedGraph n l (M.code a (S i))) (M.κ (n+3) i) (M.band (n+2) 0) := by
  have t := M.w_on_critical l (M.code a (S i)) i
  unfold twice at t
  rw [M.band_exit _ p,M.band_up (Nat.zero_le _),M.band_up (Nat.zero_le _)] at t
  exact t

theorem w_bump (l : n ≤ M.extra+2) (p : le a i) (q : lt (S i) b) :
    At (M.R (n+3)) (M.raisedGraph n l (M.code a b)) (M.κ (n+3) i) (M.κ (n+3) (S i)) := by
  have t := M.w_on_critical l (M.code a b) i
  unfold twice at t
  rw [M.critical_move _ p q,M.critical_up,M.critical_up] at t
  exact t

end ArrayRows.Model

end
end YarnI3
