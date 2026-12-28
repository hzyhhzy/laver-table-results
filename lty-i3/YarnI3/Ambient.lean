import YarnI3.Geometry
import F1PA.ComprehendAmbient

/-! An ordinary label space in the v30 interface. The row index, cut and bottom zero are separate pieces of data. -/
namespace YarnI3
open YarnI3.Dyadic F1PA.Machine Scene LTF.HUGE.Finite Label
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 9000
variable {H : Periods} {P Q S T : Domain H} {W : Scene H} {i j k : W.Ix}
  {n m a q : Nat}

namespace SortOf
variable {A B C D : SortOf H} {u : Coordinated P}

open F1PA.Labels

structure Ambient (u : Coordinated P) where
  cover : Covered P (obj H)
  e : NumArg P
  zero : Obj u
  base : zero.Num (· = some 0)

namespace Ambient
variable (V : Ambient u)

def create (c : Covered P (obj H)) (e : NumArg P) : Ambient u :=
  let p := Env.zero_exists u c
  ⟨c,e,(Classical.choose p).point,(Obj.num_at _ _).mpr (Classical.choose_spec p)⟩

abbrev h := Obj.act (u := u) V.cover V.e

def space : Cut.Space (Obj u) where
  child := V.zero.child
  read := Obj.R
  below := Obj.Lower
  closed := fun _ _ _ a b => Obj.closed a b
  h := V.h

theorem map_zero : V.h V.zero = V.zero :=
  (Env.Linked.zero V.cover (Obj.image_link V.cover V.e V.zero.rep) V.base).symm.trans
    V.zero.point_rep

theorem lower (x y : Obj u) : x.Lower y ↔ (V.h x).Lower (V.h y) := by
  apply u.local_congr
  apply u.mono (u.and (u.long 1) (u.and (Obj.action_cell V.cover V.e x)
    (Obj.action_cell V.cover V.e y)))
  rintro a ⟨l,p,q⟩
  change Cell.below (x.place.atRun a) (y.place.atRun a) ↔
    Cell.below ((V.h x).place.atRun a) ((V.h y).place.atRun a)
  have s := a.ready.at_slot a.o.block (V.e.valid a) l
  exact (Cell.below_iff (x.rep.valid a).spot (y.rep.valid a).spot s).symm.trans
    (iff_of_eq (congrArg₂ Cell.below p q))

def Fixed (cut : Obj u) := ∀ x, x.Lower cut → V.h x = x

theorem low {cut : Obj u} (p : u.yes (fun r =>
    (r.row (V.e.atRun r)).Fixes (cut.rep.label r).cell.cut)) : V.Fixed cut := by
  intro x l
  have q : u.yes (fun r => (r.row (V.e.atRun r)).Fixes (x.rep.label r).cell.depth) := by
    apply u.mono (u.and p l)
    rintro r ⟨f,k⟩
    intro n h
    exact f _ (Nat.lt_of_lt_of_le h (Label.depth_below (cut.rep.valid r).spot k))
  have z := Obj.fixed V.cover V.e q
  rw [Obj.point_rep] at z
  exact z

end Ambient

end SortOf

end
end YarnI3
