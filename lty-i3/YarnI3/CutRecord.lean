import YarnI3.Safe

/-! Comprehension at any positive position, also for tests with numerical or table parameters. -/
namespace YarnI3
open YarnI3.Dyadic F1PA.Machine Scene LTF.HUGE.Finite Label
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 9000
variable {H : Periods} {P Q S T : Domain H} {W : Scene H} {i j k : W.Ix}
  {n m a q : Nat}

namespace SortOf
variable {A B C D : SortOf H} {u : Coordinated P}

open F1PA.Labels F1PA.Labels.Cut
namespace Ambient
variable (V : Ambient u) {I : Type} {Γ : Slots I (Obj u)} {x y z c d : Obj u}

def Testable (p : Obj u → Prop) :=
  ∃ (A : SortOf H) (v : Env u A) (f : SortOf.Formula (A.prod (SortOf.pair H))),
      ∀ x y : Raw u, (v.pair (x.pair y)).holds f ↔ p y.point

theorem ordinary {p : Obj u → Prop} (l : Local V.space.bare One (fun x _ => p x)) :
    Testable p := by
  have b : Local V.space.bare Cut.Pair (fun k _ => p k.2) := by
    apply l.reindex Prod.snd
    intro f d
    cases d with
    | self => exact .snd
    | lit x => exact .lit x
  exact V.two_params b

theorem permit_zero (h : V.zero.Lower c) : u.allows V.e V.zero.place c.place := by
  have f := Obj.action_cell V.cover V.e V.zero
  have z : Obj.act V.cover V.e V.zero = V.zero := V.map_zero
  rw [z] at f
  apply u.mono (u.and h f)
  intro r a
  exact ⟨a.1,(congrArg (fun d => Cell.below d (c.place.atRun r)) a.2).mpr a.1⟩

theorem record {p : Obj u → Prop} (l : Testable p) (h : V.zero.Lower c) :
    ∃ t : Obj u, t.Same c ∧ ∀ y, V.zero.child y t ↔ y.Lower c ∧ p y := by
  obtain ⟨A,v,f,k⟩ := l
  obtain ⟨g,d⟩ := V.cover
  obtain ⟨z,q,m,j⟩ := Coordinated.comprehension (F := f.clause)
    d v.good c.free (V.permit_zero h)
  let w : Raw u := ⟨z,q⟩
  have a : w.point.Same c := Env.Same.trans (Obj.rep_eq w).1 m
  have r := (Obj.same_lower (V.zero.same_rfl) a).mpr h
  refine ⟨w.point,a,fun y => ?_⟩
  rw [Obj.positive r]
  let s := Obj.image V.cover V.e V.zero.rep
  have e := Obj.image_link V.cover V.e V.zero.rep
  have eq : w.point.R V.zero y ↔ w.R V.zero.rep y.rep :=
    (Obj.rep_eq w).read (Env.Equiv.refl _) (Env.Equiv.refl _)
  have valid := j V.zero.rep.arg s.arg y.rep.arg e V.zero.rep.full y.rep.full
  have b := (v.clause f s y.rep).symm.trans (k s y.rep)
  rw [Obj.point_rep] at b
  apply eq.trans
  apply valid.trans
  rw [b]
  exact ⟨And.right,fun u' => ⟨u.always (fun _ => Or.inl rfl),u'⟩⟩

end Ambient

end SortOf

end
end YarnI3
