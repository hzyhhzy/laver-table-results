import YarnI3.FifthApp

/-! Realization of the v30 width-one geometry by the synchronizing rows in the common fifth universe. -/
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

theorem scheme : Nonempty (Interval.Scheme (M.numbers 5)) := by
  obtain ⟨t,e⟩ := M.fifth_read
  refine ⟨{
    base := M.old5
    src := M.src5
    dst := M.dst5
    a := M.a5
    b := M.b5
    c := M.c5
    second := M.c5
    κ := M.κ 5
    part := M.belowSet 5
    row := M.row5
    table := t
    baseRank := (M.post1.level _ _).mp (M.high_level 0)
    sourceRank := (M.post3.level _ _).mp (M.high_level 2)
    la := (M.post1.limit _).mp (M.high_limit 0)
    lb := (M.post2.limit _).mp (M.high_limit 1)
    lc := (M.post3.limit _).mp (M.high_limit 2)
    ab := M.gap01
    bc := M.gap12
    target := M.post4.frame (M.pilot.pure _) (M.whole_frame 3)
    low := M.gap_critical
    asc := fun i => M.critical_order 5 (lt_succ_self i)
    rank := M.low_level 5
    frame := M.low_frame 5
    read := e
    elem := fun i n => M.e5_elem (M.offset_gt i n)
    jump := fun i n => M.e5_upper _
    exit := ?_
    fixed := fun i n x h => M.e5_fixed (M.offset_gt i n) h
    move := fun i n t l => M.e5_move (le_add_right ..) (M.offset_bound i l)
    square := M.rows_square
    application := M.rows_application
  }⟩
  intro i x
  unfold row5
  rw [add_zero]
  exact M.e5_exit i x

theorem width_one : HasSeg (M.R 5) (M.bar 5 (LTF.A.Model.num 1)) := by
  obtain ⟨D⟩ := M.scheme
  exact D.has_seg

end Model

end ArrayRows

end
end YarnI3
