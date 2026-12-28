import YarnI3.WidthOne

/-! Inclusions into one common model. The three successive upper ordinals, the graph source and graph target are all actual sets there. -/
namespace YarnI3
open YarnI3.Dyadic F1PA.Machine Scene LTF.HUGE.Finite Label
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 9000
variable {H : Periods} {P Q T : Domain H} {W : Scene H} {i j k : W.Ix}
  {n m a q : Nat} {C : Nat → Nat → Nat} {D : W.Route i j} {E : W.Route j k}

namespace ArrayRows
variable {G : Matrix H} {b : Bool} {U V : Col}

open Concrete SortOf
variable {u : Coordinated (names H)}

namespace Model
variable (M : Model H)

open LTF.A.Model (S le lt pair mul)

open F1PA.Sets
open LTF.A.Model (add pow lt_succ_self le_refl le_add_left le_add_right add_succ succ_add
  add_zero zero_add lt_of_le_of_lt lt_of_lt_of_le le_of_lt le_trans zero_le lt_succ)
open LTF.A.Model (succ_lt_succ)
variable {a b c i t o : M.arith.X} {f g h : NumArg (names H)}

abbrev post4 := M.includeOne 4
abbrev post3 := (M.includeOne 3).comp M.post4
abbrev post2 := (M.includeOne 2).comp M.post3
abbrev post1 := (M.includeOne 1).comp M.post2
abbrev post0 := (M.includeOne 0).comp M.post1

abbrev a5 := M.post1.fn (M.Λ 0)
abbrev b5 := M.post2.fn (M.Λ 1)
abbrev c5 := M.post3.fn (M.Λ 2)
abbrev old5 := M.post1.fn (M.pilot.whole 0)
abbrev src5 := M.post3.fn (M.pilot.whole 2)
abbrev dst5 := M.post4.fn (M.pilot.whole 3)
abbrev e5 (f : NumArg (names H)) := M.raisedGraph 2 (by omega) f

theorem upper_gap (n : Nat) : M.R (n+2) (M.liftTo (n+1) (M.Λ n)) (M.Λ (n+1)) :=
  (M.high_level (n+1)).ord_height (M.pilot.pure _) (M.high_limit _).1
    (((M.includeOne (n+1)).ordinal _).mp (M.high_limit n).1) (M.in_whole _ _)

theorem low_gap (i : M.arith.X) : M.R 1 (M.κ 1 i) (M.Λ 0) := by
  rw [← M.critical_up 0]
  exact (M.high_level 0).ord_height (M.pilot.pure _) (M.high_limit _).1
    (((M.includeOne 0).ordinal _).mp (M.low_limit _ i).1) (M.in_whole _ _)

theorem gap01 : M.R 5 M.a5 M.b5 := (M.post2.mem _ _).mp (M.upper_gap 0)
theorem gap12 : M.R 5 M.b5 M.c5 := (M.post3.mem _ _).mp (M.upper_gap 1)

theorem post0_crit (i : M.arith.X) : M.post0.fn (M.κ 0 i) = M.κ 5 i := by
  change M.liftTo 4 (M.liftTo 3 (M.liftTo 2 (M.liftTo 1 (M.liftTo 0 (M.κ 0 i))))) = _
  rw [M.critical_up,M.critical_up,M.critical_up,M.critical_up,M.critical_up]

theorem gap_critical (i : M.arith.X) : M.R 5 (M.κ 5 i) M.a5 := by
  rw [← M.post0_crit i]
  apply (M.post1.mem _ _).mp
  change M.R 1 (M.liftTo 0 (M.κ 0 i)) (M.Λ 0)
  rw [M.critical_up]
  exact M.low_gap i

theorem post0_below (i : M.arith.X) : M.post0.fn (M.belowSet 0 i) = M.belowSet 5 i := by
  change M.liftTo 4 (M.liftTo 3 (M.liftTo 2 (M.liftTo 1 (M.liftTo 0 (M.belowSet 0 i))))) = _
  rw [M.below_up,M.below_up,M.below_up,M.below_up,M.below_up]

theorem post2_crit (i : M.arith.X) : M.post2.fn (M.κ 2 i) = M.κ 5 i := by
  change M.liftTo 4 (M.liftTo 3 (M.liftTo 2 (M.κ 2 i))) = _
  rw [M.critical_up,M.critical_up,M.critical_up]

theorem post2_below (i : M.arith.X) : M.post2.fn (M.belowSet 2 i) = M.belowSet 5 i := by
  change M.liftTo 4 (M.liftTo 3 (M.liftTo 2 (M.belowSet 2 i))) = _
  rw [M.below_up,M.below_up,M.below_up]

end Model

end ArrayRows

end
end YarnI3
