import YarnI3.Action

/-! Order and membership of ordinary objects. Membership is downward closed on every cell cut, including the exceptional clause for bottom numbers. -/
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

theorem zero_exists (u : Coordinated P) (c : Covered P (obj H)) :
    ∃ z : Raw u, z.HasNumber (· = some 0) := by
  let a := unit u
  let T := (Atom.size H (· = some 0)).yes.pull ((one H).dom.second (obj H).dom)
  have k : u.yes (fun r => ∃ y, ((obj H).dom r.W).ok r.i (r.U 0) y ∧
      ((obj H).guard.test r.W).holds r.i r.U y ∧ (T.test r.W).holds r.i r.U (a.val r,y)) := by
    apply u.always
    intro r
    obtain ⟨y,p,h,e⟩ := inhabited_at (Block.slot r.o.block (Nat.zero_le _)).source
    exact ⟨y,p,bottom_full p h,(bottom_iff _ _).mpr ⟨h,e⟩⟩
  obtain ⟨w,h⟩ := a.witness c T k
  refine ⟨w,u.mono h ?_⟩
  intro r t
  rw [Argument.pair_at] at t
  exact t

theorem Linked.zero {z w : Raw u} {e : NumArg P} (c : Covered P (obj H))
    (p : z.Linked e w) (h : z.HasNumber (· = some 0)) : z.point = w.point := by
  apply eq_point.mpr
  apply Equiv.symm
  apply p.fixed c
  apply u.mono (u.and h p.mapped)
  rintro r ⟨k,g⟩
  have b := ((bottom_iff _ _).mp k).1
  exact (b.trans (congrArg (Cell.map (r.row (e.atRun r))) b).symm).trans g

theorem range {x y z : Raw u} (p : z.R x y) : x.Lower z ∧ y.Lower z := by
  apply u.iff_and.mp
  apply u.mono p
  intro a h
  apply Classical.byContradiction
  intro no
  have f : ¬ Label.range (z.label a) (x.label a) (y.label a) := no
  change value (z.label a) true a.U (x.label a) (y.label a) at h
  simp [value,f] at h

theorem dig_equal {x y : Raw u} (p : x.Digits y Atom.before) : x.Same y := by
  apply u.mono p
  rintro a ⟨i,j,r,t,_⟩
  exact ((bottom_iff _ _).mp r).1.trans ((bottom_iff _ _).mp t).1.symm

end Env

namespace Obj
variable {x y z t : Obj u}

theorem lower_trans (p : x.Lower y) (q : y.Lower z) : x.Lower z :=
  u.mono (u.and p q) fun a h => Cell.trans (y.rep.valid a).spot h.1 h.2

theorem lower_le (p : x.AtMost y) (q : y.Lower z) : x.Lower z :=
  u.mono (u.and p q) fun a h => Cell.lower_le (y.rep.valid a).spot h.1 h.2

theorem range (p : z.R x y) : x.Lower z ∧ y.Lower z := Env.range p
theorem prior (p : z.child x y) : x.AtMost y := by
  rcases p with h|h
  · exact u.mono (Env.range h).2 fun _ b => Or.inr b
  exact u.mono (Env.dig_equal h) fun _ b => Or.inl b

theorem closed (p : z.child x y) (h : y.Lower t) : x.Lower t := lower_le (prior p) h

theorem positive (p : x.Lower y) (z t : Obj u) : z.child t y ↔ y.R z t := by
  refine ⟨fun h => h.elim id ?_,Or.inl⟩
  intro q
  obtain ⟨a,k,_,_,_,v,_⟩ := u.get (u.and p q)
  have e := ((Env.bottom_iff _ _).mp v).1
  change Cell.below (x.rep.label a).cell (y.rep.label a).cell at k
  rw [e] at k
  exact k.elim

theorem same_lower {a b : Obj u} (h : x.Same a) (k : y.Same b) : x.Lower y ↔ a.Lower b :=
  Env.Same.lower h k

theorem same_le {a b : Obj u} (h : x.Same a) (k : y.Same b) : x.AtMost y ↔ a.AtMost b :=
  Env.Same.le h k

end Obj

end SortOf

end
end YarnI3
