import YarnI3.Equivalence

/-! The fixed-part argument is carried out at the next column. There is no retraction of a label or appeal to surjectivity of a row. -/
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

def Precedes (v w : Env u A) :=
  u.yes (fun r => A.cmp.le r.i (r.C 1 0)
    ((A.dom r.W).stretch r.i (r.U 0) (r.C 1 0) (v.val r))
    ((A.dom r.W).stretch r.i (r.U 0) (r.C 1 0) (w.val r)))

namespace Precedes
variable {v w : Env u A}

theorem refl (v : Env u A) : v.Precedes v := by
  apply u.mono (u.long 1)
  intro r h
  exact A.cmp.refl ((A.dom r.W).valid (v.arg.valid r) (Block.slot r.o.block h))

theorem pair {x y : Env u B} (p : v.Precedes w) (q : x.Precedes y) :
    (v.pair x).Precedes (w.pair y) := by
  apply u.mono (u.and p q)
  intro r h
  rw [v.at_pair,w.at_pair]
  exact h

theorem transfer (p : v.Precedes w) (t : Formula A) (h : v.holds t) : w.holds t := by
  apply Classical.byContradiction
  intro no
  let T := t.data.pos
  have k := (u.deny w.arg T).mpr no
  obtain ⟨r,l,q,a,b,c⟩ := u.get (u.and (u.long 1) (u.and (u.high (T.rank+1))
    (u.and p (u.and h k))))
  have e := r.o.block.2 0 1 (by decide) l
  have d := edge_slot e
  have g := (A.dom r.W).valid (v.arg.valid r) d
  have f := (A.dom r.W).valid (w.arg.valid r) d
  exact (T.test r.W).conflict (Scene.lower e.right q) f
    (t.mono.1 g f a (Scene.lower e.right (Nat.le_of_lt q))
      ((T.test r.W).pass e (Nat.le_of_lt q) (v.arg.valid r) b))
    ((T.reject.test r.W).pass e q (w.arg.valid r) c)

theorem equiv (c : Covered P (obj H)) {x y : Raw u} (p : x.Precedes y) : x.Equiv y :=
  (equality_iff c x y).mp (((refl x).pair p).transfer (equality H)
    ((equality_iff c x x).mpr (Equiv.refl _)))

end Precedes

namespace Linked
variable {e : NumArg P} {x y : Raw u} (p : x.Linked e y)
include p

theorem cell : u.paired e x.place y.place := Coordinated.paired.via p (locate H)

theorem mapped : u.yes (fun r => (x.label r).cell.map (r.row (e.atRun r)) = (y.label r).cell) := by
  apply u.mono p.cell
  intro r h
  exact Eq.trans h (Cell.stay (y.valid r).spot (y.valid r).room)

theorem fixed (c : Covered P (obj H)) (h : x.Same y) : y.Equiv x := by
  apply Precedes.equiv c
  apply u.mono (u.and (u.long 1) (u.and p (u.and p.mapped h)))
  rintro r ⟨l,k,m,q⟩
  have s := r.ready.at_slot r.o.block (e.valid r) l
  have d := pre_local (x.valid r) (m.trans q.symm) s
  have f : move (r.row (e.atRun r)) (r.U 0) (r.C 1 0) (x.label r) =
      prolong r.i (r.U 0) (r.C 1 0) (y.label r) := k
  rw [f] at d
  exact d

theorem low (c : Covered P (obj H)) (h : u.yes (fun r =>
    (r.row (e.atRun r)).Fixes (x.label r).cell.depth)) : y.Equiv x := by
  apply p.fixed c
  apply u.mono (u.and p.mapped (u.and h (u.long 1)))
  rintro r ⟨v,m,l⟩
  have s := r.ready.at_slot r.o.block (e.valid r) l
  have a := (pre_fix (x.valid r) s m).same
  rw [(x.valid r).place s,(x.valid r).place (Block.slot r.o.block l),
    Cell.stay (x.valid r).spot s.source] at a
  exact a.symm.trans v

end Linked
end Env

end SortOf

end
end YarnI3
