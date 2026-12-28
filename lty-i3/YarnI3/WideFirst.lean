import YarnI3.WideCritical
import YarnI3.WideDiags

/-! First diagonals of all generators, including the transition where the very first lower point exits. -/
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

theorem first_top (l : n ≤ M.extra+1) :
    FirstDiagonal (M.R (n+4)) (M.wθ (n+1)) (M.wTrace (n+1) (by omega) (rowZero _))
      (M.band (n+3) 0) := by
  have e := M.rank_pair (by omega : n+1 ≤ M.extra+2)
  apply Wide.diagonal (A:=M.numbers (n+4)) e.1 e.2.1 (M.wMaps (by omega) _).1
    (M.w_trace (by omega) _) (M.band_under (Nat.zero_le _)) (M.w_on_band l _ (Nat.zero_le _))
    (M.band_next (by omega))
  intro x p
  have b := M.band_rank (show 0 ≤ n+3 by omega)
  exact M.w_fix_top l (b.2.contains (M.pilot.pure _) b.1.1.1 _ p)

theorem first_low_moves (l : n ≤ M.extra+2) (i : M.arith.X) :
    ∃ y, At (M.R (n+3)) (M.raisedGraph n l (M.code (LTF.A.Model.num 0) (S i)))
      (M.κ (n+3) (LTF.A.Model.num 0)) y ∧ M.R (n+3) (M.κ (n+3) (LTF.A.Model.num 0)) y := by
  rcases zero_le i with h|h
  · exact ⟨_,M.w_bump l (le_refl _) (succ_lt_succ h),M.critical_order _ (lt_succ_self _)⟩
  subst i
  exact ⟨_,M.w_exit l (le_refl _),M.band_low _ _⟩

theorem first_low (l : n ≤ M.extra+1) (i : M.arith.X) :
    FirstDiagonal (M.R (n+4)) (M.wθ (n+1))
      (M.wTrace (n+1) (by omega) (M.code (LTF.A.Model.num 0) (S i))) (M.κ (n+4) (LTF.A.Model.num 0)) := by
  have e := M.rank_pair (by omega : n+1 ≤ M.extra+2)
  obtain ⟨y,t,q⟩ := M.first_low_moves (by omega : n+1 ≤ M.extra+2) i
  have u := e.1.1.1 _ (M.band_under (Nat.zero_le n)) _ (M.band_low _ (LTF.A.Model.num 0))
  apply Wide.diagonal (A:=M.numbers (n+4)) e.1 e.2.1 (M.wMaps (by omega) _).1
    (M.w_trace (by omega) _) u t q
  intro x p
  exact M.w_fix_low (by omega) (zero_lt_succ _) ((M.low_level _ _).contains
    (M.pilot.pure _) (M.low_limit _ _).1.1 _ p)

end ArrayRows.Model

end
end YarnI3
