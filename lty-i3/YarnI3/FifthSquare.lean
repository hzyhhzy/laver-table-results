import YarnI3.FifthRanks

/-! Lifting the square to genuine functions on the low universe, using the entire input domain of the transported chart. -/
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

theorem J_square (s : M.Raises f g h) (x : M.N 0) :
    M.J h (by omega : 1+1<M.extra+6) (M.J f (by omega : 0+1<M.extra+6) x) =
      M.J f (by omega : 1+1<M.extra+6) (M.J g (by omega : 0+1<M.extra+6) x) := by
  obtain ⟨a,w,rfl⟩ := (M.pilot.row 0).represent x
  have k (q : NumArg (names H)) :=
    ((M.map_labels q (by omega : 0+1<M.extra+6)).well _).mp w
  rw [M.J_at f _ w,M.J_at g _ w,M.J_at h _ (k f),M.J_at f _ (k g)]
  exact congrArg (M.pilot.row 2).val (Subtype.ext
    (s.wide_square (M.grow_to (by omega : 0 ≤ M.extra+2) a.property)))

theorem fifth_square (s : M.Raises f g h) {x y z u v : M.N 5}
    (d : M.R 5 x M.old5) (p : At (M.R 5) (M.e5 f) x y)
    (q : At (M.R 5) (M.e5 g) x z) (a : At (M.R 5) (M.e5 h) y u)
    (b : At (M.R 5) (M.e5 f) z v) : u = v := by
  obtain ⟨t,rfl⟩ := M.unpack_base d
  have ey := (M.e5_maps f).1.unique p (M.e5_at0 f t)
  have ez := (M.e5_maps g).1.unique q (M.e5_at0 g t)
  subst y z
  exact ((M.e5_maps h).1.unique a (M.e5_at1 h _)).trans
    ((congrArg M.post2.fn (M.J_square s t)).trans ((M.e5_maps f).1.unique (M.e5_at1 f _) b))

theorem rows_square (i o : M.arith.X) (x y z u v : M.N 5) (d : M.R 5 x M.old5)
    (p : At (M.R 5) (M.row5 (add i (S o)) (LTF.A.Model.num 0)) x y)
    (q : At (M.R 5) (M.row5 i (S o)) x z) (a : At (M.R 5) (M.row5 i o) y u)
    (b : At (M.R 5) (M.row5 (add i (S o)) (LTF.A.Model.num 0)) z v) : u = v := by
  unfold row5 at p q a b
  rw [add_zero] at p b
  have k := M.back_row (M.offset_gt i o)
  rw [add_succ] at p q b
  exact M.fifth_square k d p q a b

end Model

end ArrayRows

end
end YarnI3
