import YarnI3.FifthAction

/-! Checking critical points and both successive upper images in the common universe. -/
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

theorem e5_upper (f : NumArg (names H)) :
    At (M.R 5) (M.e5 f) M.a5 M.b5 ∧ At (M.R 5) (M.e5 f) M.b5 M.c5 := by
  have p := M.e5_at1 f (M.Λ 0)
  have q := M.e5_at2 f (M.Λ 1)
  rw [M.high_move f] at p q
  exact ⟨p,q⟩

theorem e5_exit (i : M.arith.X) (x : M.N 5) :
    At (M.R 5) (M.e5 (M.code i (S i))) x M.a5 ↔ x = M.κ 5 i := by
  have p := M.e5_at0 (M.code i (S i)) (M.κ 0 i)
  rw [M.post0_crit,M.critical_exit (le_refl _)] at p
  exact ⟨fun e => M.e5_inj _ e p,fun h => h.symm ▸ p⟩

theorem e5_move (l : le a i) (t : lt (S i) b) :
    At (M.R 5) (M.e5 (M.code a b)) (M.κ 5 i) (M.κ 5 (S i)) := by
  have p := M.e5_at2 (M.code a b) (M.κ 2 i)
  rw [M.post2_crit,M.critical_move _ l t,← M.critical_up 2] at p
  rw [← M.post2_crit (S i)]
  exact p

theorem e5_fixed (l : lt a b) {x : M.N 5} (t : M.R 5 x (M.belowSet 5 a)) :
    At (M.R 5) (M.e5 (M.code a b)) x x := by
  rw [← M.below_up 4] at t
  obtain ⟨y,u,rfl⟩ := M.under_old t
  rw [← M.below_up 3] at u
  obtain ⟨z,v,rfl⟩ := M.under_old u
  rw [← M.below_up 2] at v
  obtain ⟨d,h,rfl⟩ := M.under_old v
  have p := M.e5_at2 (M.code a b) d
  rw [M.J_still _ l h] at p
  exact p

def row5 (i o : M.arith.X) := M.e5 (M.code i (S (add i o)))

theorem fifth_read : ∃ t, Interval.Tabulates (M.numbers 5) t M.row5 := by
  obtain ⟨g,k,r⟩ := M.graph_family (by omega : 2 ≤ M.extra+2)
  apply Interval.regroup (M.numbers 5) (M.whole_frame 4) _ k
  · exact fun i o => r (Interval.index i o)
  exact fun i => (M.whole_frame 4).nat_mem (((M.world 5).W _).mp (M.nat 5 i))

theorem offset_gt (i o : M.arith.X) : lt i (S (add i o)) :=
  lt_of_le_of_lt (le_add_right ..) (lt_succ_self _)

theorem offset_bound (i : M.arith.X) (e : le t o) :
    lt (S (add i t)) (S (add i (S o))) :=
  succ_lt_succ (LTF.A.Model.add_lt_add_left (lt_of_le_of_lt e (lt_succ_self _)) i)

end Model

end ArrayRows

end
end YarnI3
