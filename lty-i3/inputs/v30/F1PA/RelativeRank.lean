import F1PA.RankFormula
/-! Absoluteness at an arbitrary internal nonzero limit. -/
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

structure Frame (r : X → X → Prop) (V : X) : Prop where
  zf : PureZF r
  ht : ∃ θ, Limit r θ ∧ Level r θ V

theorem OP.inside (T : Trans r v) (qv : r q v) (u : OP r q x y) : r x v ∧ r y v := by
  obtain ⟨a,b,_,h,k⟩ := u
  have bv := T _ qv _ k.right
  exact ⟨T _ bv _ h.left,T _ bv _ h.right⟩

theorem At.inside (T : Trans r v) (fv : r f v) (h : At r f x y) : r x v ∧ r y v := by
  obtain ⟨q,p,h⟩ := h
  exact h.inside T (T _ fv _ p)

namespace Frame
variable (L : Frame r V)
include L
theorem trans : Trans r V := by
  obtain ⟨_,l,m⟩ := L.ht
  exact m.transitive l.1.1

theorem sub (m : r y V) (h : Sub r x y) : r x V := by
  obtain ⟨_,l,B⟩ := L.ht
  obtain ⟨a,D,t,d,k⟩ := B.down L.zf l m
  exact B.lift L.zf l.1 t d (fun _ q => d.transitive (l.1.2.1 _ t) _ k _ (h _ q))

theorem pair_mem (m : r x V) (n : r y V) (p : Pair r a x y) : r a V := by
  obtain ⟨_,l,B⟩ := L.ht
  obtain ⟨_,_,h,d,i,k⟩ := B.both L.zf l m n
  exact B.lift L.zf l.1 h d (p.sub i k)

theorem op_mem (m : r x V) (n : r y V) (p : OP r a x y) : r a V := by
  obtain ⟨_,_,u,v,q⟩ := p
  exact L.pair_mem (L.pair_mem m m u) (L.pair_mem m n v) q

theorem succ_mem (m : r x V) (s : Succ r x y) : r y V := by
  obtain ⟨_,l,B⟩ := L.ht
  obtain ⟨a,D,t,d,k⟩ := B.down L.zf l m
  apply B.lift L.zf l.1 t d
  intro z h
  rcases (s _).mp h with q|q
  · exact d.transitive (l.1.2.1 _ t) _ k _ q
  exact q.symm ▸ k

theorem graphs (m : r a V) (n : r b V)
    (h : ∀ t, r t f → ∃ x y, r x a ∧ r y b ∧ OP r t x y) : r f V := by
  obtain ⟨_,l,B⟩ := L.ht
  obtain ⟨c,D,t,d,i,k⟩ := B.both L.zf l m n
  obtain ⟨_,mem,_,q⟩ := B.space L.zf l t d
  have T := d.transitive (l.1.2.1 _ t)
  apply q
  intro z p
  obtain ⟨x,y,u,v,e⟩ := h z p
  exact mem _ ⟨_,_,T _ i _ u,T _ k _ v,e⟩

theorem maps_mem (m : r a V) (n : r b V) (h : Maps r f a b) : r f V := by
  obtain ⟨_,l,B⟩ := L.ht
  exact B.maps_mem L.zf l m n h

theorem subset (a b : InSet r V) :
    Sub (Rel r V) a b ↔ Sub r a.val b.val :=
  ⟨fun h x u => h ⟨x,L.trans _ a.property _ u⟩ u,fun h _ u => h _ u⟩

theorem empty (a : InSet r V) : Empty (Rel r V) a ↔ Empty r a.val :=
  ⟨fun h x u => h ⟨x,L.trans _ a.property _ u⟩ u,fun h _ u => h _ u⟩

theorem succ (a b : InSet r V) : Succ (Rel r V) a b ↔ Succ r a.val b.val := by
  constructor
  · intro h x
    by_cases hx : r x V
    · have e := h ⟨x,hx⟩
      exact e.trans (or_congr Iff.rfl ⟨fun t => congrArg Subtype.val t,fun q => Subtype.ext q⟩)
    exact ⟨fun t => (hx (L.trans _ b.property _ t)).elim,fun t =>
      (hx (t.elim (L.trans _ a.property x) (fun e => e.symm ▸ a.property))).elim⟩
  intro h x
  exact (h _).trans (or_congr Iff.rfl ⟨Subtype.ext,fun t => congrArg Subtype.val t⟩)

theorem pair (a b c : InSet r V) : Pair (Rel r V) a b c ↔ Pair r a.val b.val c.val := by
  constructor
  · intro h x
    by_cases hx : r x V
    · have e := h ⟨x,hx⟩
      exact e.trans (or_congr ⟨fun t => congrArg Subtype.val t,fun q => Subtype.ext q⟩
        ⟨fun t => congrArg Subtype.val t,fun q => Subtype.ext q⟩)
    exact ⟨fun t => (hx (L.trans _ a.property _ t)).elim,fun t =>
      (hx (t.elim (fun e => e.symm ▸ b.property) (fun e => e.symm ▸ c.property))).elim⟩
  intro h x
  exact (h _).trans (or_congr ⟨Subtype.ext,fun t => congrArg Subtype.val t⟩
    ⟨Subtype.ext,fun t => congrArg Subtype.val t⟩)

theorem op (a b c : InSet r V) : OP (Rel r V) a b c ↔ OP r a.val b.val c.val := by
  constructor
  · rintro ⟨x,y,h,k,t⟩
    exact ⟨_,_,(L.pair ..).mp h,(L.pair ..).mp k,(L.pair ..).mp t⟩
  rintro ⟨x,y,h,k,t⟩
  exact ⟨⟨x,L.trans _ a.property _ t.left⟩,⟨y,L.trans _ a.property _ t.right⟩,
    (L.pair ..).mpr h,(L.pair ..).mpr k,(L.pair ..).mpr t⟩

theorem graph (a b c : InSet r V) : At (Rel r V) a b c ↔ At r a.val b.val c.val := by
  constructor
  · rintro ⟨p,u,h⟩
    exact ⟨_,u,(L.op ..).mp h⟩
  rintro ⟨p,u,h⟩
  exact ⟨⟨p,L.trans _ a.property _ u⟩,u,(L.op ..).mpr h⟩

theorem fn (a b : InSet r V) : Fn (Rel r V) a b ↔ Fn r a.val b.val := by
  constructor
  · intro h
    constructor
    · intro p m
      obtain ⟨x,xm,y,u⟩ := h.1 ⟨p,L.trans _ a.property _ m⟩ m
      exact ⟨_,xm,_,(L.op ..).mp u⟩
    intro x xm
    let t : InSet r V := ⟨x,L.trans _ b.property _ xm⟩
    obtain ⟨y,u,q⟩ := h.2 t xm
    refine ⟨y.val,(L.graph ..).mp u,fun z hz => ?_⟩
    exact congrArg Subtype.val (q ⟨z,hz.value_mem L.trans a.property⟩ ((L.graph ..).mpr hz))
  intro h
  constructor
  · intro p m
    obtain ⟨x,xm,y,u⟩ := h.1 p.val m
    exact ⟨⟨x,L.trans _ b.property _ xm⟩,xm,⟨y,(u.inside L.trans p.property).2⟩,
      (L.op ..).mpr u⟩
  intro x m
  obtain ⟨y,k,u⟩ := h.2 x.val m
  exact ⟨⟨y,k.value_mem L.trans a.property⟩,(L.graph ..).mpr k,
    fun _ d => Subtype.ext (u _ ((L.graph ..).mp d))⟩

theorem maps (a b c : InSet r V) : Maps (Rel r V) a b c ↔ Maps r a.val b.val c.val := by
  constructor
  · intro h
    refine ⟨(L.fn ..).mp h.1,?_⟩
    intro x y p
    have m := p.inside L.trans a.property
    exact h.2 ⟨x,m.1⟩ ⟨y,m.2⟩ ((L.graph ..).mpr p)
  exact fun h => ⟨(L.fn ..).mpr h.1,fun _ _ p => h.2 _ _ ((L.graph ..).mp p)⟩

end Frame
end
end F1PA.Sets

