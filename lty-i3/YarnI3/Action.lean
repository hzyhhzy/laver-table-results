import YarnI3.Bottom

/-! Maps on ordinary classes induced by a synchronized row. Pairing gives an image of every name. Equality of classes suffices to determine the image uniquely. -/
namespace YarnI3
open YarnI3.Dyadic F1PA.Machine Scene LTF.HUGE.Finite Label
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 9000
variable {H : Periods} {P Q S T : Domain H} {W : Scene H} {i j k : W.Ix}
  {n m a q : Nat}

namespace SortOf
variable {A B C D : SortOf H} {u : Coordinated P}

namespace Env
variable (e : NumArg P)

theorem image_exists (c : Covered P (obj H)) (x : Raw u) :
    ∃ y : Raw u, x.Linked e y := by
  obtain ⟨g,h⟩ := c
  obtain ⟨y,p⟩ := u.pair_exists e x.arg h
  exact ⟨⟨_,p.full.mp x.full⟩,p⟩

theorem Linked.inject {e : NumArg P} (c : Covered P (obj H))
    {x y a b : Raw u} (p : x.Linked e a) (q : y.Linked e b) :
    x.point = y.point ↔ a.point = b.point := by
  rw [eq_point,eq_point]
  exact Linked.equiv c p q

theorem Linked.number {e v : NumArg P} {x y : Raw u} (p : x.Linked e y)
    (h : x.bottom v) : y.bottom v := by
  apply u.mono (u.and (u.long 1) (u.and p h))
  rintro r ⟨l,m,k⟩
  have s := r.ready.at_slot r.o.block (e.valid r) l
  have t := Block.slot r.o.block l
  have a := Atom.digit_shift (x.valid r) s
  have b := Atom.digit_shift (y.valid r) t
  have z : move (r.row (e.atRun r)) (r.U 0) (r.C 1 0) (x.label r) =
      move (Route.refl r.i) (r.U 0) (r.C 1 0) (y.label r) := m
  exact b.symm.trans ((congrArg Atom.digit z.symm).trans (a.trans k))

end Env

namespace Obj
variable (c : Covered P (obj H)) (e : NumArg P)

def image (c : Covered P (obj H)) (e : NumArg P) (x : Raw u) :=
  Classical.choose (Env.image_exists e c x)

theorem image_link (x : Raw u) : x.Linked e (image c e x) :=
  Classical.choose_spec (Env.image_exists e c x)

def act (c : Covered P (obj H)) (e : NumArg P) (x : Obj u) : Obj u := (image c e x.rep).point

theorem act_point (x : Raw u) : act c e x.point = (image c e x).point :=
  (Env.Linked.inject c (image_link c e _) (image_link c e _)).mp x.point.point_rep

theorem act_link {x y : Raw u} (p : x.Linked e y) : act c e x.point = y.point :=
  (Env.Linked.inject c (image_link c e _) p).mp x.point.point_rep

theorem inject {x y : Obj u} (p : act c e x = act c e y) : x = y := by
  have h := (Env.Linked.inject c (image_link c e x.rep) (image_link c e y.rep)).mpr p
  rwa [point_rep,point_rep] at h

theorem fixed {x : Raw u} (p : u.yes (fun r => (r.row (e.atRun r)).Fixes (x.label r).cell.depth)) :
    act c e x.point = x.point := by
  rw [act_point,Env.eq_point]
  exact Env.Linked.low (image_link c e x) c p

theorem at_number {x : Raw u} {v : NumArg P} (p : x.bottom v) :
    act c e x.point = x.point := by
  rw [act_point,Env.eq_point]
  exact Env.unique c (Env.Linked.number (image_link c e x) p) p

theorem action_cell (x : Obj u) :
    u.yes (fun r => Cell.map (r.row (e.atRun r)) (x.place.atRun r) =
      (act c e x).place.atRun r) :=
  u.mono (u.and (Env.Linked.mapped (image_link c e x.rep)) (rep_eq (image c e x.rep)).1)
    fun _ h => h.1.trans h.2.symm

end Obj

end SortOf

end
end YarnI3
