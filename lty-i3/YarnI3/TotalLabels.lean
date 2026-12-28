import YarnI3.PartialLabels

/-! Extend the coherent predecessor computation by a single point. The required graph and predecessor image are obtained by ordinary ZF replacement. -/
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

def Through (D : YarnI3.Presentation) (r : X → X → Prop) (x a y b : X) :=
  (y = x ∧ b = a) ∨ (Pred D r y x ∧ Label D r y b)

theorem through_def (D : YarnI3.Presentation) (x a : X) :
    Binary r (Through D r x a) := by
  intro I Γ u v p q
  exact ((Local.eq p (.const x)).both (Local.eq q (.const a))).either
    ((pred_def D p (Var.const x)).both (label_def D p q))

theorem extend_graph (U : PureZF r) (W : Omega r w) (p : D.LinearIn r)
    (un : ∀ y, D.Dom r y → UniqueAt D r y)
    (m : D.Dom r x) (g : ∀ y, Pred D r y x → ∃ b, Label D r y b) (a : X) :
    ∃ f, ∀ y b, At r f y b ↔ Through D r x a y b := by
  have t : Local r (Root id) (fun y => y = x ∨ Pred D r y x) :=
    (Local.eq (Var.root id) (Var.const x)).either (pred_def D (Var.root id) (Var.const x))
  obtain ⟨d,q⟩ := t.set U w
  obtain ⟨f,_,u⟩ := Binary.graph (through_def D x a) (d:=d) U (by
    intro y l
    rcases ((q _).mp l).2 with rfl|v
    · refine ⟨a,.inl ⟨rfl,rfl⟩,?_⟩
      rintro b (⟨_,e⟩|⟨h,_⟩)
      · exact e
      exact (p.1 _ m h.2).elim
    obtain ⟨b,o⟩ := g y v
    refine ⟨b,.inr ⟨v,o⟩,?_⟩
    rintro c (⟨rfl,_⟩|⟨_,h⟩)
    · exact (p.1 _ m v.2).elim
    exact un y v.1 _ _ h o)
  refine ⟨f,fun y b => (u _ _).trans (and_iff_right_of_imp ?_)⟩
  rintro (⟨rfl,_⟩|⟨v,_⟩)
  · exact (q _).mpr ⟨(W _).mpr m.1,.inl rfl⟩
  exact (q _).mpr ⟨(W _).mpr v.1.1,.inr v⟩

theorem extend_label (U : PureZF r) (W : Omega r w) (p : D.LinearIn r)
    (un : ∀ y, D.Dom r y → UniqueAt D r y)
    (m : D.Dom r x) (g : ∀ y, Pred D r y x → ∃ b, Label D r y b) :
    ∃ a, Label D r x a := by
  have l : Local r (Root id) (fun y => Pred D r y x) := pred_def D (Var.root id) (Var.const x)
  obtain ⟨d,t⟩ := l.set U w
  have pred (y) : r y d ↔ Pred D r y x :=
    (t _).trans ⟨fun h => h.2,fun h => ⟨(W _).mpr h.1.1,h⟩⟩
  obtain ⟨a,h⟩ := Binary.image (label_def D) (d:=d) U (by
    intro y e
    have v := (pred y).mp e
    obtain ⟨b,f⟩ := g y v
    exact ⟨b,f,fun z k => un y v.1 _ _ k f⟩)
  have val : Values D r x a := by
    intro b
    simp only [h,pred]
  obtain ⟨f,u⟩ := extend_graph U W p un m g a
  refine ⟨a,f,?_,(u _ _).mpr (.inl ⟨rfl,rfl⟩)⟩
  intro y b e
  have both : Values D r y b ∧ (∀ z, Pred D r z y → Pred D r z x) := by
    rcases (u _ _).mp e with ⟨rfl,rfl⟩|⟨v,q⟩
    · exact ⟨val,fun _ a => a⟩
    exact ⟨q.values un,fun z h => ⟨h.1,p.2.2 _ _ _ h.1 v.1 m h.2 v.2⟩⟩
  constructor
  · intro z l
    have v := both.2 z l
    obtain ⟨c,q⟩ := g z v
    exact ⟨c,(u _ _).mpr (.inr ⟨v,q⟩)⟩
  intro c
  rw [both.1 c]
  constructor
  · rintro ⟨z,d,l⟩
    exact ⟨z,d,(u _ _).mpr (.inr ⟨both.2 z d,l⟩)⟩
  rintro ⟨z,d,j⟩
  have v := both.2 z d
  rcases (u _ _).mp j with ⟨rfl,_⟩|⟨_,k⟩
  · exact (p.1 _ m v.2).elim
  exact ⟨z,d,k⟩

theorem Minimum.total (q : Minimum D r) (U : PureZF r) (W : Omega r w)
    (p : D.LinearIn r) : ∀ x, D.Dom r x → ∃ a, Label D r x a := by
  refine q.induct U W (P:=fun x => ∃ a, Label D r x a) ?_ ?_
  · apply Local.ex
    exact label_def D (Var.root id).wk (Var.top id)
  intro x
  exact extend_label U W p (q.unique U W)

end Absoluteness

end
end YarnI3
