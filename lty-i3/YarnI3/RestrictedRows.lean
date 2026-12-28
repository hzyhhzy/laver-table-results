import YarnI3.FifthSquare

/-! Raising a bounded restriction through the nested graphs in the tower. There is no need to push the original bound back through an embedding. -/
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

theorem restriction_step (l : n ≤ M.extra+1) {d u : M.N (n+2)}
    (h : Restricted (M.R (n+2)) (M.fullGraph n (by omega) f) d u) :
    Restricted (M.R (n+3)) (M.fullGraph (n+1) (by omega) f)
      (M.liftTo (n+2) d) (M.liftTo (n+2) u) := by
  have q : Restricted (M.R (n+3)) (M.liftTo (n+2) (M.fullGraph n (by omega) f))
      (M.liftTo (n+2) d) (M.liftTo (n+2) u) := ((M.includeOne (n+2)).restriction _ _ _).mp h
  have k := (M.full (by omega : n ≤ M.extra+2) f).nested (M.full (by omega : n+1 ≤ M.extra+2) f)
  exact ⟨q.1,fun x y p => k.2 _ _ (q.2 x y p)⟩

theorem restriction3 {u : M.N 3}
    (h : Restricted (M.R 3) (M.fullGraph 1 (by omega) f) (M.belowSet 3 i) u) :
    Restricted (M.R 5) (M.e5 f) (M.belowSet 5 i) (M.post3.fn u) := by
  have z := M.restriction_step (by omega : 1 ≤ M.extra+1) h
  rw [M.below_up] at z
  rw [← M.below_up 4 i]
  exact (M.post4.restriction _ _ _).mp z

theorem restriction2 {u : M.N 2}
    (h : Restricted (M.R 2) (M.fullGraph 0 (by omega) f) (M.belowSet 2 i) u) :
    Restricted (M.R 5) (M.e5 f) (M.belowSet 5 i) (M.post2.fn u) := by
  have z := M.restriction_step (by omega : 0 ≤ M.extra+1) h
  rw [M.below_up] at z
  exact M.restriction3 z

theorem below_origin (i : M.arith.X) : Sub (M.R 2) (M.belowSet 2 i) (M.origin 0) := by
  rw [← M.below_up 1,← M.below_up 0]
  exact ((M.includeOne 1).sub _ _).mp ((M.whole_frame 0).trans _ (M.in_whole 0 (M.belowSet 0 i)))

theorem e5_application (s : M.Raises f g h)
    (p : M.J f (by omega : 2+1<M.extra+6) (M.belowSet 2 a) = M.belowSet 3 b) :
    ∃ u z, Restricted (M.R 5) (M.e5 g) (M.belowSet 5 a) u ∧
      Restricted (M.R 5) (M.e5 h) (M.belowSet 5 b) z ∧ At (M.R 5) (M.e5 f) u z := by
  obtain ⟨u,q,t⟩ := M.graph_on_subset (by omega : 0 ≤ M.extra+1) s (M.below_origin a)
  rw [p] at t
  exact ⟨_,_,M.restriction2 q,M.restriction3 t,M.e5_at2 f u⟩

end Model

end ArrayRows

end
end YarnI3
