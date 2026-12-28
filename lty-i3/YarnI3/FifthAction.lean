import YarnI3.Fifth

/-! The actual graphs act on each earlier universe as the appropriate row. Every input in their domain has a representative at stage two. -/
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

theorem e5_maps (f : NumArg (names H)) : Maps (M.R 5) (M.e5 f) M.src5 M.dst5 :=
  M.up_maps 4 (M.full (by omega : 2 ≤ M.extra+2) f).maps

theorem e5_elem (l : lt a b) : Elem (M.R 5) (M.e5 (M.code a b)) M.src5 M.dst5 :=
  (M.post4.elementary _ _ _).mp
    ((M.full (by omega : 2 ≤ M.extra+2) _).elementary (by omega) (M.protected_row l _))

theorem e5_at2 (f : NumArg (names H)) (x : M.N 2) :
    At (M.R 5) (M.e5 f) (M.post2.fn x) (M.post3.fn (M.J f (by omega : 2+1<M.extra+6) x)) :=
  M.up_atPair 4 ((M.full (by omega : 2 ≤ M.extra+2) f).hit x)

theorem e5_at1 (f : NumArg (names H)) (x : M.N 1) :
    At (M.R 5) (M.e5 f) (M.post1.fn x) (M.post2.fn (M.J f (by omega : 1+1<M.extra+6) x)) := by
  have h := M.e5_at2 f (M.liftTo 1 x)
  rw [M.J_up] at h
  exact h

theorem e5_at0 (f : NumArg (names H)) (x : M.N 0) :
    At (M.R 5) (M.e5 f) (M.post0.fn x) (M.post1.fn (M.J f (by omega : 0+1<M.extra+6) x)) := by
  have h := M.e5_at1 f (M.liftTo 0 x)
  rw [M.J_up] at h
  exact h

theorem unpack_src {x : M.N 5} (h : M.R 5 x M.src5) : ∃ a, M.post2.fn a = x := by
  obtain ⟨b,j,rfl⟩ := M.under_old (n := 4) h
  obtain ⟨c,k,rfl⟩ := M.under_old (n := 3) j
  obtain ⟨a,rfl⟩ := (M.pilot.image 2 c).mp k
  exact ⟨a,rfl⟩

theorem unpack_base {x : M.N 5} (h : M.R 5 x M.old5) : ∃ a, M.post0.fn a = x := by
  obtain ⟨b,j,rfl⟩ := M.under_old (n := 4) h
  obtain ⟨c,k,rfl⟩ := M.under_old (n := 3) j
  obtain ⟨e,u,rfl⟩ := M.under_old (n := 2) k
  obtain ⟨d,m,rfl⟩ := M.under_old (n := 1) u
  obtain ⟨a,rfl⟩ := (M.pilot.image 0 d).mp m
  exact ⟨a,rfl⟩

theorem e5_inj (f : NumArg (names H)) {x y z : M.N 5}
    (p : At (M.R 5) (M.e5 f) x z) (q : At (M.R 5) (M.e5 f) y z) : x = y := by
  have F := (M.e5_maps f).1
  obtain ⟨a,rfl⟩ := M.unpack_src (F.dom p)
  obtain ⟨b,rfl⟩ := M.unpack_src (F.dom q)
  have e := (F.unique (M.e5_at2 f a) p).trans (F.unique q (M.e5_at2 f b))
  exact congrArg M.post2.fn ((M.mover f (by omega : 2+1<M.extra+6)).injective (M.post3.injective e))

end Model

end ArrayRows

end
end YarnI3
