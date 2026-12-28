import F1PA.TruthPair
/-! The five syntax constructors are disjoint and injective. -/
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
variable {n m i S₁ S₂ T₁ T₂ P₁ P₂ N₁ N₂ : X}

namespace Presentation
variable (A : Presentation r w M) {z : Bool}

theorem vt0 (u : Zero r x) : x = A.ixN 0 := by
  exact Empty.unique A.U u A.zero

theorem vt1 (u : F1 r x) : x = A.ixN 1 := by
  obtain ⟨y,h,s⟩ := u
  have e := A.vt0 h
  subst y
  exact s.unique A.U (A.ixNext 0)

theorem vt2 (u : F2 r x) : x = A.ixN 2 := by
  obtain ⟨y,h,s⟩ := u
  have e := A.vt1 h
  subst y
  exact s.unique A.U (A.ixNext 1)

theorem vt3 (u : F3 r x) : x = A.ixN 3 := by
  obtain ⟨y,h,s⟩ := u
  have e := A.vt2 h
  subst y
  exact s.unique A.U (A.ixNext 2)

theorem vt4 (u : F4 r x) : x = A.ixN 4 := by
  obtain ⟨y,h,s⟩ := u
  have e := A.vt3 h
  subst y
  exact s.unique A.U (A.ixNext 3)

theorem parse0 (h : Node0 r p a b) : A.BinaryNode 0 p a b := by
  obtain ⟨y,o,t,g,k⟩ := h
  exact ⟨_,o,A.vt0 g ▸ k⟩

theorem parse1 (h : Node1 r p a b) : A.BinaryNode 1 p a b := by
  obtain ⟨y,o,t,g,k⟩ := h
  exact ⟨_,o,A.vt1 g ▸ k⟩

theorem parse2 (h : Tag2 r p a) : A.NegNode p a := by
  obtain ⟨t,g,k⟩ := h
  unfold NegNode
  exact A.vt2 g ▸ k

theorem parse3 (h : Node3 r p a b) : A.BinaryNode 3 p a b := by
  obtain ⟨y,o,t,g,k⟩ := h
  exact ⟨_,o,A.vt3 g ▸ k⟩

theorem parse4 (h : Node4 r p a b) : A.BinaryNode 4 p a b := by
  obtain ⟨y,o,t,g,k⟩ := h
  exact ⟨_,o,A.vt4 g ▸ k⟩

variable [IsPA M]
theorem binary_inj {i j : Nat} (h : A.BinaryNode i p a b) (k : A.BinaryNode j p x y) :
    i = j ∧ a = x ∧ b = y := by
  obtain ⟨u,s,t⟩ := h
  obtain ⟨v,q,m⟩ := k
  obtain ⟨l,rfl⟩ := t.inj m
  exact ⟨A.ix_inj l,s.inj q⟩

theorem neg_disjoint {i : Nat} (h : A.BinaryNode i p a b) (k : A.NegNode p x) : i = 2 := by
  obtain ⟨_,_,t⟩ := h
  exact A.ix_inj (t.first k)

theorem case0 (h : Node0 r p a b) :
    A.PositiveStep z n D S₁ S₂ p t ↔ (∃ x y, At r t a x ∧ At r t b y ∧ x = y) := by
  have k := A.parse0 h
  refine ⟨fun g => g.1 _ _ k,?_⟩
  intro g
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro x y w
    obtain ⟨_,rfl,rfl⟩ := A.binary_inj k w
    exact g
  · intro x y w
    exact absurd (A.binary_inj k w).1 (by decide)
  · intro x w
    exact absurd (A.neg_disjoint k w) (by decide)
  · intro x y w
    exact absurd (A.binary_inj k w).1 (by decide)
  · intro x y w
    exact absurd (A.binary_inj k w).1 (by decide)

theorem case1 (h : Node1 r p a b) :
    A.PositiveStep z n D S₁ S₂ p t ↔ (∃ x y, At r t a x ∧ At r t b y ∧ r x y) := by
  have k := A.parse1 h
  refine ⟨fun g => g.2.1 _ _ k,?_⟩
  intro g
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro x y w
    exact absurd (A.binary_inj k w).1 (by decide)
  · intro x y w
    obtain ⟨_,rfl,rfl⟩ := A.binary_inj k w
    exact g
  · intro x w
    exact absurd (A.neg_disjoint k w) (by decide)
  · intro x y w
    exact absurd (A.binary_inj k w).1 (by decide)
  · intro x y w
    exact absurd (A.binary_inj k w).1 (by decide)

theorem case2 (h : Tag2 r p a) :
    A.PositiveStep z n D S₁ S₂ p t ↔ (SignedAt r z S₂ a t) := by
  have k := A.parse2 h
  refine ⟨fun g => g.2.2.1 _ k,?_⟩
  intro g
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro x y w
    exact absurd (A.neg_disjoint w k) (by decide)
  · intro x y w
    exact absurd (A.neg_disjoint w k) (by decide)
  · intro x w
    have e := (OP.inj k w).2
    exact e ▸ g
  · intro x y w
    exact absurd (A.neg_disjoint w k) (by decide)
  · intro x y w
    exact absurd (A.neg_disjoint w k) (by decide)

theorem case3 (h : Node3 r p a b) :
    A.PositiveStep z n D S₁ S₂ p t ↔ (SignedAt r z S₂ a t ∨ SignedAt r z S₁ b t) := by
  have k := A.parse3 h
  refine ⟨fun g => g.2.2.2.1 _ _ k,?_⟩
  intro g
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro x y w
    exact absurd (A.binary_inj k w).1 (by decide)
  · intro x y w
    exact absurd (A.binary_inj k w).1 (by decide)
  · intro x w
    exact absurd (A.neg_disjoint k w) (by decide)
  · intro x y w
    obtain ⟨_,rfl,rfl⟩ := A.binary_inj k w
    exact g
  · intro x y w
    exact absurd (A.binary_inj k w).1 (by decide)

theorem case4 (h : Node4 r p a b) :
    A.PositiveStep z n D S₁ S₂ p t ↔ (∀ u, Maps r u n D ∧ Agree r a t u → SignedAt r z S₁ b u) := by
  have k := A.parse4 h
  refine ⟨fun g => g.2.2.2.2 _ _ k,?_⟩
  intro g
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro x y w
    exact absurd (A.binary_inj k w).1 (by decide)
  · intro x y w
    exact absurd (A.binary_inj k w).1 (by decide)
  · intro x w
    exact absurd (A.neg_disjoint k w) (by decide)
  · intro x y w
    exact absurd (A.binary_inj k w).1 (by decide)
  · intro x y w
    obtain ⟨_,rfl,rfl⟩ := A.binary_inj k w
    exact g

end Presentation
end
end F1PA.Sets
