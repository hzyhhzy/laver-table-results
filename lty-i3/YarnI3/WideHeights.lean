import YarnI3.WideApplication

/-! All earlier upper ranks viewed in one ambient structure. A row advances each of their heights by exactly one. -/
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

def band : (n i : Nat) → M.N (n+1)
  | 0, _ => M.Λ 0
  | n+1, i => if i = n+1 then M.Λ (n+1) else M.liftTo (n+1) (band n i)

def bandV : (n i : Nat) → M.N (n+1)
  | 0, _ => M.pilot.whole 0
  | n+1, i => if i = n+1 then M.pilot.whole (n+1) else M.liftTo (n+1) (bandV n i)

theorem band_last (n : Nat) : M.band n n = M.Λ n := by cases n <;> simp [band]
theorem bandV_last (n : Nat) : M.bandV n n = M.pilot.whole n := by cases n <;> simp [bandV]

theorem band_up (p : m ≤ n) : M.liftTo (n+1) (M.band n m) = M.band (n+1) m := by
  simp only [band,ite_eq_right (show m ≠ n+1 by omega)]

theorem bandV_up (p : m ≤ n) : M.liftTo (n+1) (M.bandV n m) = M.bandV (n+1) m := by
  simp only [bandV,ite_eq_right (show m ≠ n+1 by omega)]

theorem band_rank (p : m ≤ n) :
    Limit (M.R (n+1)) (M.band n m) ∧ Level (M.R (n+1)) (M.band n m) (M.bandV n m) := by
  induction p with
  | refl =>
    rw [M.band_last,M.bandV_last]
    exact ⟨M.high_limit _,M.high_level _⟩
  | step p ih =>
    rw [← M.band_up (Nat.le_trans p (Nat.le_refl _)),← M.bandV_up p]
    exact ⟨((M.includeOne _).limit _).mp ih.1,((M.includeOne _).level _ _).mp ih.2⟩

theorem band_next (p : m+1 ≤ n) : M.R (n+1) (M.band n m) (M.band n (m+1)) := by
  induction p with
  | refl =>
    rw [← M.band_up (Nat.le_refl m),M.band_last,M.band_last]
    exact M.upper_gap m
  | step p ih =>
    rw [← M.band_up (Nat.le_trans (Nat.le_succ m) p),← M.band_up p]
    exact ((M.includeOne _).mem _ _).mp ih

theorem band_move (f : NumArg (names H)) (l : n+2 < M.extra+6) (p : m ≤ n) :
    M.J f l (M.band n m) = M.band (n+1) (m+1) := by
  induction p with
  | refl => rw [M.band_last,M.band_last,M.high_move]
  | step p ih =>
    rw [← M.band_up p,← M.band_up (Nat.succ_le_succ p),M.J_up,ih (by omega)]

theorem band_exit (l : n+1 < M.extra+6) (p : le a i) :
    M.J (M.code a (S i)) l (M.κ n i) = M.band n 0 := by
  induction n with
  | zero => exact M.critical_exit p
  | succ n ih =>
    rw [← M.critical_up n,M.J_up,ih (by omega),M.band_up (Nat.zero_le _)]

theorem band_low (n : Nat) (i : M.arith.X) :
    M.R (n+1) (M.κ (n+1) i) (M.band n 0) := by
  induction n with
  | zero => exact M.low_gap _
  | succ n ih =>
    rw [← M.critical_up,← M.band_up (Nat.zero_le _)]
    exact ((M.includeOne _).mem _ _).mp ih

end ArrayRows.Model

end
end YarnI3
