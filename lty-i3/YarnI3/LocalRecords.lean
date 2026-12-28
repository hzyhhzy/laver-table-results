import YarnI3.Simultaneous

/-! Producing the exact ordinary rows required by v30. The input bound is fixed by the synchronizer. Parameters outside the smaller segment are permitted. -/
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
variable {I J : Type} {Γ : Cut.Slots I (Obj u)}


namespace Ambient
variable (V : Ambient u) {cut s : Obj u}

theorem permit (fix : V.Fixed cut) (h : s.Lower cut) :
    u.allows V.e s.place cut.place := by
  have f := Obj.action_cell V.cover V.e s
  have z : Obj.act V.cover V.e s = s := fix s h
  rw [z] at f
  apply u.mono (u.and h f)
  intro r a
  exact ⟨a.1,(congrArg (fun d => Cell.below d (cut.place.atRun r)) a.2).mpr a.1⟩

theorem local_record {p : Obj u × Obj u → Unit → Prop}
    (l : Cut.Local V.space.bare Cut.Pair p) (fix : V.Fixed cut) (h : s.Lower cut) :
    ∃ t : Obj u, t.Same cut ∧ ∀ x y, t.R x y ↔
      x.AtMost s ∧ y.Lower cut ∧ p (V.h x,y) () := by
  obtain ⟨A,v,f,k⟩ := V.two_params l
  obtain ⟨g,d⟩ := V.cover
  obtain ⟨z,q,m,j⟩ := Coordinated.comprehension (F := f.clause)
    d v.good cut.free (V.permit fix h)
  let w : Raw u := ⟨z,q⟩
  refine ⟨w.point,Env.Same.trans (Obj.rep_eq w).1 m,?_⟩
  intro x y
  have e := Obj.image_link V.cover V.e x.rep
  let t := Obj.image V.cover V.e x.rep
  have eq : w.point.R x y ↔ w.R x.rep y.rep :=
    (Obj.rep_eq w).read (Env.Equiv.refl _) (Env.Equiv.refl _)
  have valid := j x.rep.arg t.arg y.rep.arg e x.rep.full y.rep.full
  have r := (v.clause f t y.rep).symm.trans (k t y.rep)
  rw [Obj.point_rep] at r
  exact eq.trans (valid.trans (and_congr_right fun _ => and_congr_right fun _ => r))

theorem zero_low {other : Obj u} (h : other.Lower cut) : V.zero.Lower cut := by
  apply u.mono (u.and V.base h)
  rintro a ⟨e,l⟩
  have k := ((Env.bottom_iff _ _).mp e).1
  change Cell.below (V.zero.rep.label a).cell (cut.rep.label a).cell
  rw [k]
  change Cell.below (other.rep.label a).cell (cut.rep.label a).cell at l
  cases t : (cut.rep.label a).cell with
  | bottom => rw [t] at l; exact l.elim
  | upper => trivial

theorem binary {p : Obj u × Obj u → Unit → Prop}
    (l : Cut.Local V.space.bare Cut.Pair p) (fix : V.Fixed cut)
    (g : cut.Lower (V.h cut)) (h : s.Lower cut) :
    ∃ t : Obj u, t.Lower (V.h cut) ∧ ∀ x y, V.zero.child x s → V.zero.child y s →
      (t.R x y ↔ p (x,y) ()) := by
  obtain ⟨t,a,k⟩ := V.local_record l fix h
  refine ⟨t,(Obj.same_lower a (Obj.same_rfl _)).mpr g,?_⟩
  intro x y p q
  rw [k,fix x (Obj.closed p h)]
  exact ⟨fun u => u.2.2,fun z => ⟨Obj.prior p,Obj.closed q h,z⟩⟩

theorem unary {p : Obj u → Unit → Prop}
    (l : Cut.Local V.space.bare Cut.One p) (fix : V.Fixed cut)
    (g : cut.Lower (V.h cut)) (h : V.zero.Lower cut) :
    ∃ t : Obj u, t.Lower (V.h cut) ∧ ∀ x, V.zero.child x t ↔ x.Lower cut ∧ p x () := by
  have b : Cut.Local V.space.bare Cut.Pair (fun k => p k.2) := by
    apply l.reindex Prod.snd
    intro f d
    cases d with
    | self => exact .snd
    | lit x => exact .lit x
  obtain ⟨t,a,k⟩ := V.local_record b fix h
  have z : V.zero.Lower t := (Obj.same_lower (V.zero.same_rfl) a).mpr h
  refine ⟨t,(Obj.same_lower a (Obj.same_rfl _)).mpr g,fun x => ?_⟩
  rw [Obj.positive z,k]
  exact ⟨And.right,fun e => ⟨u.always (fun _ => Or.inl rfl),e⟩⟩

end Ambient

end SortOf

end
end YarnI3
