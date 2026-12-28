import F1PA.RelativeCode
/-! Absoluteness of language, assignment and truth predicates. -/
namespace F1PA.Sets
open LTF.HUGE.Standard (PureZF)
open LTF.HUGE.Standard.Template
open LTF.B.Fm (setAt)
open LaverReflection (T Z N allZ exZ eqZ atZ memZ)
open LTF.A.Model (Ops IsPA num S le lt le_refl lt_succ_self)
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000
variable {X M I : Type} {r : X → X → Prop} {w v l k p g f u x y z a b c e j : X}
variable {Γ : (I → X) → Prop} {P Q : I → Prop}
variable [Ops M]
variable {θ δ η U V W R G H Y d q o s t : X}
variable {a' b' c' f' g' : X}
variable {B D F J K : X}
variable {A : Presentation r w M}
variable {α β γ δ' ρ σ τ φ χ ψ ζ ξ μ ν ι π : InSet r V}

namespace Frame
variable (L : Frame r V)
include L

theorem lang_mem (low : r D V) (B : Frame r D) (h : NatSet r x)
    (t : Lang r x y) : r y V :=
  L.sub low (t.2 D (B.closed_self (B.trans _ (B.nat_mem h))))

theorem lang (a b : InSet r V) (e : ∃ y, r y V ∧ Lang r a.val y) :
    Lang (Rel r V) a b ↔ Lang r a.val b.val := by
  constructor
  · rintro ⟨h,m⟩
    obtain ⟨y,u,t⟩ := e
    have q := (L.subset ..).mp (m ⟨y,u⟩ ((L.closed ..).mpr t.1))
    exact ⟨(L.closed ..).mp h,fun z k i p => t.2 _ k i (q i p)⟩
  exact fun h => ⟨(L.closed ..).mpr h.1,fun z t =>
    (L.subset ..).mpr (h.2 _ ((L.closed ..).mp t))⟩

theorem table_mem (m : r l V) (n : r a V) (q : r b V) (h : Table r a b l d) : r d V := by
  obtain ⟨C,u,t⟩ := L.map_bound n q
  apply L.graphs m u
  intro y k
  obtain ⟨p,p' ,x,e,o⟩ := h.1 y k
  exact ⟨_,_,p',t _ e,o⟩

theorem agree (i a b : InSet r V) :
    Agree (Rel r V) i a b ↔ Agree r i.val a.val b.val := by
  constructor
  · rintro h x y ⟨n,e⟩
    have m := e.inside L.trans a.property
    exact (L.graph ..).mp (h ⟨_,m.1⟩ ⟨_,m.2⟩
      ⟨fun t => n (congrArg Subtype.val t),(L.graph ..).mpr e⟩)
  exact fun h x y m => (L.graph ..).mpr (h _ _ ⟨fun e => m.1 (Subtype.ext e),(L.graph ..).mp m.2⟩)

theorem transport (f n a b : InSet r V) :
    Transport (Rel r V) f n a b ↔ Transport r f.val n.val a.val b.val := by
  constructor
  · intro h i m
    obtain ⟨x,y,u,t,q⟩ := h ⟨_,L.trans _ n.property _ m⟩ m
    exact ⟨_,_,(L.graph ..).mp u,(L.graph ..).mp t,(L.graph ..).mp q⟩
  intro h i m
  obtain ⟨x,y,u,t,q⟩ := h _ m
  exact ⟨⟨_,u.value_mem L.trans a.property⟩,⟨_,t.value_mem L.trans b.property⟩,
    (L.graph ..).mpr u,(L.graph ..).mpr t,(L.graph ..).mpr q⟩

theorem atoms (a i j : InSet r V) {P : InSet r V → InSet r V → Prop}
    {Q : X → X → Prop} (e : ∀ x y, P x y ↔ Q x.val y.val) :
    (∃ x y, At (Rel r V) a i x ∧ At (Rel r V) a j y ∧ P x y) ↔
      ∃ x y, At r a.val i.val x ∧ At r a.val j.val y ∧ Q x y := by
  constructor
  · rintro ⟨x,y,h,t,q⟩
    exact ⟨_,_,(L.graph ..).mp h,(L.graph ..).mp t,(e ..).mp q⟩
  rintro ⟨x,y,h,t,q⟩
  exact ⟨⟨_,h.value_mem L.trans a.property⟩,⟨_,t.value_mem L.trans a.property⟩,
    (L.graph ..).mpr h,(L.graph ..).mpr t,(e ..).mpr q⟩

theorem atom0 (n d a : InSet r V) : Atom0 (Rel r V) n d a ↔ Atom0 r n.val d.val a.val := by
  have e (i j : InSet r V) := L.atoms a i j (P:=Eq) (Q:=Eq)
    (fun _ _ => ⟨fun h => congrArg Subtype.val h,Subtype.ext⟩)
  constructor
  · rintro h i j p ⟨im,jm,q⟩
    have x := L.trans _ n.property _ im
    have y := L.trans _ n.property _ jm
    have t := h ⟨i,x⟩ ⟨j,y⟩ ⟨_,L.node0_mem x y q⟩ ⟨im,jm,(L.node0 ..).mpr q⟩
    exact (L.graph ..).symm.trans (t.trans (e ..))
  rintro h i j p ⟨im,jm,q⟩
  exact (L.graph ..).trans ((h _ _ _ ⟨im,jm,(L.node0 ..).mp q⟩).trans (e i j).symm)

theorem atom1 (n d a : InSet r V) : Atom1 (Rel r V) n d a ↔ Atom1 r n.val d.val a.val := by
  have e (i j : InSet r V) := L.atoms a i j (P:=Rel r V) (Q:=r) (fun _ _ => Iff.rfl)
  constructor
  · rintro h i j p ⟨im,jm,q⟩
    have x := L.trans _ n.property _ im
    have y := L.trans _ n.property _ jm
    have t := h ⟨i,x⟩ ⟨j,y⟩ ⟨_,L.node1_mem x y q⟩ ⟨im,jm,(L.node1 ..).mpr q⟩
    exact (L.graph ..).symm.trans (t.trans (e ..))
  rintro h i j p ⟨im,jm,q⟩
  exact (L.graph ..).trans ((h _ _ _ ⟨im,jm,(L.node1 ..).mp q⟩).trans (e i j).symm)

end Frame
end
end F1PA.Sets
