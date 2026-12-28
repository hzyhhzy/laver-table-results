import YarnI3.WideStill
import YarnI3.FifthApp

/-! Exchange on all lower ranks of a finite staircase. -/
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

theorem wide_J_square (l : n ≤ M.extra+2) (s : M.Raises f g h) (x : M.N n) :
    M.J h (by omega : n+2 < M.extra+6) (M.J f (by omega : n+1 < M.extra+6) x) =
      M.J f (by omega : n+2 < M.extra+6) (M.J g (by omega : n+1 < M.extra+6) x) := by
  obtain ⟨a,w,rfl⟩ := (M.pilot.row n).represent x
  have k (q : NumArg (names H)) := ((M.map_labels q (by omega : n+1 < M.extra+6)).well _).mp w
  rw [M.J_at f _ w,M.J_at g _ w,M.J_at h _ (k f),M.J_at f _ (k g)]
  exact congrArg (M.pilot.row (n+2)).val (Subtype.ext (s.wide_square (M.grow_to l a.property)))

abbrev tripleUp (n : Nat) (x : M.N n) := M.liftTo (n+2) (M.twice n x)

theorem w_on_lower (l : n ≤ M.extra+1) (f : NumArg (names H)) (x : M.N n) :
    At (M.R (n+4)) (M.raisedGraph (n+1) (by omega) f)
      (M.tripleUp (n+1) (M.liftTo n x))
      (M.tripleUp (n+1) (M.J f (by omega : n+1 < M.extra+6) x)) := by
  have h := M.w_on_old l f (M.liftTo n x)
  rw [M.J_up] at h
  exact h

theorem unpack_band {x : M.N (n+4)} (d : M.R (n+4) x (M.bandV (n+3) n)) :
    ∃ t, M.tripleUp (n+1) (M.liftTo n t) = x := by
  rw [← M.bandV_up (show n ≤ n+2 by omega),← M.bandV_up (show n ≤ n+1 by omega),
    ← M.bandV_up (Nat.le_refl n),M.bandV_last] at d
  obtain ⟨_,p,rfl⟩ := M.under_old d
  obtain ⟨_,q,rfl⟩ := M.under_old p
  obtain ⟨_,r,rfl⟩ := M.under_old q
  obtain ⟨t,rfl⟩ := M.from_old r
  exact ⟨t,rfl⟩

theorem w_square (l : n ≤ M.extra+1) (s : M.Raises f g h) {x y z u v : M.N (n+4)}
    (d : M.R (n+4) x (M.bandV (n+3) n))
    (p : At (M.R (n+4)) (M.raisedGraph (n+1) (by omega) f) x y)
    (q : At (M.R (n+4)) (M.raisedGraph (n+1) (by omega) g) x z)
    (a : At (M.R (n+4)) (M.raisedGraph (n+1) (by omega) h) y u)
    (b : At (M.R (n+4)) (M.raisedGraph (n+1) (by omega) f) z v) : u = v := by
  obtain ⟨t,rfl⟩ := M.unpack_band d
  have r (j) := (M.wMaps (by omega : n+1 ≤ M.extra+2) j).1
  have ey := (r f).unique p (M.w_on_lower l f t)
  have ez := (r g).unique q (M.w_on_lower l g t)
  subst y z
  exact ((r h).unique a (M.w_on_old l h _)).trans
    ((congrArg (M.twice (n+2)) (M.wide_J_square (by omega) s t)).trans
      ((r f).unique (M.w_on_old l f _) b))

end ArrayRows.Model

end
end YarnI3
