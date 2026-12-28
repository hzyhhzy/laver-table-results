import YarnI3.TotalLabels
import YarnI3.Standard

/-! Labels are transitive sets of transitive sets, linearly ordered by membership. Externally well-founded model ordinals suffice for correctness about recursive well-orders. -/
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

namespace Absoluteness
open LTF.A.Model (Ops IsPA num S lt le)
variable {I : Type} {Γ : Scope I X} {u v t : I → X}
  {D : YarnI3.Presentation} {w d b c x y z f g h p q a : X}

namespace Label
variable (l : D.LinearIn r) (un : ∀ y, D.Dom r y → UniqueAt D r y)
include un

theorem preserves (p : Label D r x a) (q : Label D r y b) (dx : D.Dom r x) (h : D.Less r x y) :
    r a b := (q.values un a).mpr ⟨x,⟨dx,h⟩,p⟩

include l

theorem trans (p : Label D r x a) (dx : D.Dom r x) : F1PA.Sets.Trans r a := by
  intro b v c s
  obtain ⟨y,⟨dy,h⟩,g⟩ := (p.values un b).mp v
  obtain ⟨z,⟨dz,k⟩,t⟩ := (g.values un c).mp s
  exact t.preserves un p dz (l.2.2 z y x dz dy dx k h)

theorem ordinal (p : Label D r x a) (dx : D.Dom r x) : Ordinal r a := by
  refine ⟨p.trans l un dx,?_,?_⟩
  · intro b h
    obtain ⟨y,⟨dy,_⟩,q⟩ := (p.values un b).mp h
    exact q.trans l un dy
  intro b h c s
  obtain ⟨y,⟨dy,_⟩,q⟩ := (p.values un b).mp h
  obtain ⟨z,⟨dz,_⟩,g⟩ := (p.values un c).mp s
  rcases l.2.1 _ _ dy dz with v|rfl|v
  · exact .inl (q.preserves un g dy v)
  · exact .inr (.inl (un _ dy _ _ q g))
  exact .inr (.inr (g.preserves un q dz v))

end Label

abbrev Ord (r : X → X → Prop) := {a : X // Ordinal r a}

def CorrectOrdinals (r : X → X → Prop) :=
  WellFounded (fun a b : Ord r => r a.val b.val)

theorem correct (h : WellFounded r) : CorrectOrdinals r :=
  wf_pull h Subtype.val (fun t => t)

theorem internal_ranking (U : PureZF r) (W : Omega r w) (h : D.WellOrderedIn r) :
    ∃ f, (∀ x y, At r f x y ↔ D.Dom r x ∧ Label D r x y) ∧
    (∀ x, D.Dom r x → ∃ a, At r f x a) ∧
    (∀ x a, At r f x a → Ordinal r a) ∧
    ∀ x y a b, At r f x a → At r f y b → D.Less r x y → r a b := by
  have q := minimum U h
  have un := q.unique U W
  have t := q.total U W h.1
  obtain ⟨d,e⟩ := (loc_dom D (r:=r) (Var.root id)).set U w
  have dom (x) : r x d ↔ D.Dom r x :=
    (e _).trans ⟨fun p => p.2,fun p => ⟨(W _).mpr p.1,p⟩⟩
  obtain ⟨f,_,p⟩ := Binary.graph (label_def D) (d:=d) U (by
    intro x m
    have b := (dom _).mp m
    obtain ⟨a,z⟩ := t _ b
    exact ⟨_,z,fun _ g => un _ b _ _ g z⟩)
  simp only [dom] at p
  refine ⟨f,p,?_,?_,?_⟩
  · intro x l
    obtain ⟨a,s⟩ := t _ l
    exact ⟨a,(p _ _).mpr ⟨l,s⟩⟩
  · intro x a v
    obtain ⟨m,o⟩ := (p _ _).mp v
    exact o.ordinal h.1 un m
  intro x y a b g s
  obtain ⟨m,o⟩ := (p _ _).mp g
  exact o.preserves un ((p _ _).mp s).2 m

theorem sound (A : World X) (wf : CorrectOrdinals A.rel) (h : D.WellOrderedIn A.rel) :
    D.sound := by
  obtain ⟨f,_,t,o,e⟩ := internal_ranking A.U A.W h
  have q (x : D.Elem) := t _ ((D.dom_standard A x.val).mpr x.property)
  let g : D.Elem → Ord A.rel := fun x => ⟨(q x).choose,o _ _ (q x).choose_spec⟩
  refine ⟨D.linear_standard A h.1,wf_pull wf g ?_⟩
  intro x y l
  exact e _ _ _ _ (q x).choose_spec (q y).choose_spec ((D.less_standard A _ _).mpr l)

theorem sound_of_wf (A : World X) (wf : WellFounded A.rel) (h : D.WellOrderedIn A.rel) :
    D.sound := sound A (correct wf) h

end Absoluteness

end
end YarnI3
