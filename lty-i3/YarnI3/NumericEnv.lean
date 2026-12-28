import YarnI3.PairSets

/-! Assignments over the entire internal omega and updates at arbitrary, possibly nonstandard, indices. -/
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

namespace Numeric
open LTF.A.Model (Ops IsPA num add S mul lt le pair pow le_refl le_trans zero_le lt_succ_self)
open LTF.B.FromTape.Source (equal member impS negS allS)
open F1PA.Reading (Interpretation put here away)
variable {M I : Type} [Ops M] {w v k u b f g x y z l D V j a q : X} {Γ : Scope I X}
  {A : F1PA.Sets.Presentation r w M}

def Realizes (A : F1PA.Sets.Presentation r w M) (D f : X) (e : M → InSet r D) :=
  Maps r f w D ∧ ∀ i, At r f (A.bar i) (e i).val

def Reset (r : X → X → Prop) (w D f i x g : X) :=
  Maps r g w D ∧ Agree r i f g ∧ At r g i x

theorem reset_def (w D : X) {f i x g : I → X}
    (u : Var Γ f) (h : Var Γ i) (p : Var Γ x) (t : Var Γ g) :
    Local r Γ (fun e => Reset r w D (f e) (i e) (x e) (g e)) :=
  (Local.maps t (.const w) (.const D)).both ((Local.agree h u t).both (Local.at_ t h p))

theorem realizes_of_maps (A : F1PA.Sets.Presentation r w M) (p : Maps r f w D) :
    ∃ e, Realizes A D f e := by
  have h (i : M) := p.1.get (A.mem i)
  exact ⟨fun i => ⟨(h i).choose,p.2 _ _ (h i).choose_spec⟩,p,fun i => (h i).choose_spec⟩

theorem constant (A : F1PA.Sets.Presentation r w M) (x : InSet r D) :
    ∃ f, Realizes A D f (fun _ => x) := by
  have p : Def₂ r (fun _ y => y = x.val) := fun _ b => Local.eq b (.const _)
  obtain ⟨f,h,k⟩ := graph_map A.U w D (P:=fun _ y => y = x.val) p (fun _ _ => ⟨_,x.property,rfl,fun _ e => e.symm⟩)
  exact ⟨f,h,fun i => (k _ _).mpr ⟨A.mem i,rfl⟩⟩

theorem reset_exists (Zf : PureZF r) (m : Maps r f w D) (l : r j w) (u : r x D) :
    ∃ g, Reset r w D f j x g := by
  let P := fun i y => (i = j ∧ y = x) ∨ (¬ i = j ∧ At r f i y)
  have d : Def₂ r P := by
    intro I Γ i y p q
    exact ((Local.eq p (.const _)).both (Local.eq q (.const _))).either
      ((Local.eq p (.const _)).neg.both (Local.at_ (.const _) p q))
  have c (i) (h : r i w) : ∃ y, r y D ∧ P i y ∧ ∀ z, P i z → y = z := by
    by_cases e : i = j
    · refine ⟨_,u,.inl ⟨e,rfl⟩,fun z p => ?_⟩
      exact (p.resolve_right fun k => k.1 e).2.symm
    obtain ⟨y,a⟩ := m.1.get h
    exact ⟨y,m.2 _ _ a,.inr ⟨e,a⟩,fun z p =>
      m.1.unique a (p.resolve_left fun k => e k.1).2⟩
  obtain ⟨g,z,b⟩ := graph_map Zf w D d c
  refine ⟨g,z,?_,(b _ _).mpr ⟨l,.inl ⟨rfl,rfl⟩⟩⟩
  rintro i y ⟨e,h⟩
  exact (b _ _).mpr ⟨m.1.dom h,.inr ⟨Ne.symm e,h⟩⟩

namespace Realizes
variable {e : M → InSet r D}

theorem unique (p : Realizes A D f e) (q : Realizes A D g e) : f = g := by
  have sub {b c} (u : Realizes A D b e) (v : Realizes A D c e) : Sub r b c := by
    intro z h
    obtain ⟨x,t,y,o⟩ := u.1.1.1 _ h
    obtain ⟨i,rfl⟩ := A.full _ t
    have l := u.1.1.unique (u.2 i) (show At r b _ y from ⟨_,h,o⟩)
    exact (o.entry A.U _).mpr (l ▸ v.2 i)
  exact F1PA.Sets.ext A.U (fun x => ⟨sub p q x,sub q p x⟩)

theorem changed (p : Realizes A D f e) {i : M} {x : InSet r D}
    (h : Reset r w D f (A.bar i) x.val g) : Realizes A D g (put e i x) := by
  refine ⟨h.1,fun j => ?_⟩
  by_cases u : j = i
  · subst j; rw [here]; exact h.2.2
  rw [away _ _ u]
  exact h.2.1 _ _ ⟨fun t => u (A.inj t).symm,p.2 _⟩

theorem change (p : Realizes A D f e) (i : M) (x : InSet r D) :
    ∃ g, Reset r w D f (A.bar i) x.val g ∧ Realizes A D g (put e i x) := by
  obtain ⟨g,h⟩ := reset_exists A.U p.1 (A.mem i) x.property
  exact ⟨g,h,p.changed h⟩

theorem all_changes (p : Realizes A D f e) {i : M} (h : Maps r g w D ∧ Agree r (A.bar i) f g) :
    ∃ x : InSet r D, Realizes A D g (put e i x) := by
  obtain ⟨x,t⟩ := h.1.1.get (A.mem i)
  exact ⟨⟨_,h.1.2 _ _ t⟩,p.changed ⟨h.1,h.2,t⟩⟩
end Realizes

end Numeric

end
end YarnI3
