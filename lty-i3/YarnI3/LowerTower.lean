import YarnI3.ArrayCodes

/-! The array of lower cutoffs is strictly increasing and bounded above, with pointwise fixation on the initial segments. -/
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

def low (x : M.arith.X) := (M.entryAt false (M.code x (S x))).point

def Positioned (x : M.arith.X) (r : Run (names H)) :=
  tag (M.digit x r) (M.digit x r + 1) ≤ r.W.d r.i ∧
  ∀ p : Output M.extra r, (M.low x).place.atRun r = young p.path (M.digit x r)

theorem located (x : M.arith.X) : M.u.yes (M.Positioned x) := by
  apply M.u.mono (M.u.and (M.place false (M.code x (S x))) (M.idx_next x))
  rintro r ⟨v,t⟩
  have g : Nat.le ((M.code x (S x)).atRun r) (r.W.d r.i) := (M.code x (S x)).valid r
  rw [t] at g
  refine ⟨g,fun p => (v p).trans ?_⟩
  rw [t]; rfl

variable {x y : M.arith.X}

theorem under (x : M.arith.X) : (M.low x).Lower M.start := by
  apply M.u.mono (M.u.and M.init (M.u.and (M.located x) M.begins))
  rintro r ⟨⟨p⟩,⟨t,f⟩,g⟩
  change Cell.below ((M.low x).place.atRun r) (M.start.place.atRun r)
  rw [f p,g p]
  exact p.room.low_top t (by omega)

theorem ordered (e : lt x y) : (M.low x).Lower (M.low y) := by
  apply M.u.mono (M.u.and M.init (M.u.and (M.located x) (M.u.and (M.located y) (M.digit_lt e))))
  rintro r ⟨⟨p⟩,⟨t,f⟩,⟨a,g⟩,l⟩
  change Cell.below ((M.low x).place.atRun r) ((M.low y).place.atRun r)
  rw [f p,g p]
  exact p.room.low_order l t a

theorem low_positive (x : M.arith.X) : M.base.zero.Lower (M.low x) := by
  apply M.u.mono (M.u.and M.init (M.u.and (M.located x) M.base.base))
  rintro r ⟨⟨p⟩,⟨_,v⟩,g⟩
  have k : M.base.zero.place.atRun r = Cell.bottom := ((Env.bottom_iff _ _).mp g).1
  change Cell.below (M.base.zero.place.atRun r) ((M.low x).place.atRun r)
  rw [k,v p]
  trivial

theorem still (e : lt x y) {v : Obj M.u} (l : v.Lower (M.low x)) :
    M.action (M.code x y) v = v := by
  have g : M.u.yes (fun r => (r.row ((M.code x y).atRun r)).Fixes (v.rep.label r).cell.depth) := by
    apply M.u.mono (M.u.and M.init (M.u.and (M.digit_lt e) (M.u.and (M.idx_digit x y)
      (M.u.and (M.located x) l))))
    rintro r ⟨⟨p⟩,h,s,⟨_,k⟩,b⟩
    change Cell.below (v.place.atRun r) ((M.low x).place.atRun r) at b
    have f : Nat.le ((M.code x y).atRun r) (r.W.d r.i) := (M.code x y).valid r
    rw [k p] at b
    rw [s] at f
    change (r.R.now _).Fixes _
    rw [p.row ((M.code x y).atRun r),s]
    exact fun _ t => p.room.first_fix h f _ (Nat.lt_of_lt_of_le t (Cell.depth_start b))
  have z := Obj.fixed (covers_object H) _ g
  rwa [Obj.point_rep] at z

end Model

end ArrayRows

end
end YarnI3
