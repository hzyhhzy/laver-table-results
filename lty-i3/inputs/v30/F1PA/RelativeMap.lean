import F1PA.RelativeTable
/-! Small elementary maps, their cuts, and their membership traces. -/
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

def Available (r : X → X → Prop) := ∀ n, NatSet r n → ∃ l, Lang r n l

theorem Elem.available (E : Elem r f U V) : Available r := by
  intro n t
  obtain ⟨l,_,_,h,_⟩ := E.2 n t
  exact ⟨l,h⟩

namespace Frame
variable (L : Frame r V)
include L

theorem cuts (a f : InSet r V) : Cuts (Rel r V) a f ↔ Cuts r a.val f.val := by
  constructor
  · intro h x u y p q d t k
    have m := L.trans _ a.property _ u
    have n := p.value_mem L.trans f.property
    have z : r d V := t.elim (L.trans _ a.property d) (fun e => e.symm ▸ a.property)
    obtain ⟨b,c,e,v,s⟩ := h ⟨_,m⟩ u ⟨_,n⟩ ((L.graph ..).mpr p) q ⟨_,z⟩
      (t.imp_right (fun e => Subtype.ext e)) k
    exact ⟨_,_,e,(L.graph ..).mp v,s⟩
  intro h x u y p q d t k
  obtain ⟨b,c,e,v,s⟩ := h _ u _ ((L.graph ..).mp p) q d.val
    (t.imp_right (fun e => congrArg Subtype.val e)) k
  have z := v.inside L.trans f.property
  exact ⟨⟨_,z.1⟩,⟨_,z.2⟩,e,(L.graph ..).mpr v,s⟩

theorem entry (q a f : InSet r V) : TraceEntry (Rel r V) q a f ↔ TraceEntry r q.val a.val f.val := by
  constructor
  · rintro ⟨x,h,y,t,p,z,u,g⟩
    exact ⟨_,h,_,t,(L.op ..).mp p,_,(L.graph ..).mp u,g⟩
  rintro ⟨x,h,y,t,p,z,u,g⟩
  exact ⟨⟨_,L.trans _ a.property _ h⟩,h,⟨_,L.trans _ a.property _ t⟩,t,
    (L.op ..).mpr p,⟨_,u.value_mem L.trans f.property⟩,(L.graph ..).mpr u,g⟩

theorem trace (a f s : InSet r V) : MemTrace (Rel r V) a f s ↔ MemTrace r a.val f.val s.val := by
  constructor
  · intro h x
    constructor
    · intro m
      exact (L.entry ..).mp ((h ⟨_,L.trans _ s.property _ m⟩).mp m)
    intro m
    obtain ⟨y,u,z,t,p,_⟩ := id m
    have e := L.op_mem (L.trans _ a.property _ u) (L.trans _ a.property _ t) p
    exact (h ⟨_,e⟩).mpr ((L.entry ..).mpr m)
  exact fun h q => (h q.val).trans (L.entry ..).symm

theorem small (g : Available r) (d D b B J s : InSet r V) (low : Frame r D.val) :
    SmallMap (Rel r V) d D b B J s ↔ SmallMap r d.val D.val b.val B.val J.val s.val :=
  and_congr (L.lim b) (and_congr (L.level b B)
    (and_congr (L.elem D.property low g J D B) (and_congr (L.cuts d J) (L.trace D J s))))

end Frame

def SmallExists (r : X → X → Prop) (d D s : X) := ∃ b B J, SmallMap r d D b B J s

theorem Level.small_iff (Zf : PureZF r) (h : Limit r θ) (L : Level r θ V)
    (g : Available r) (d D s : InSet r V) (B : Frame r D.val) :
    SmallExists (Rel r V) d D s ↔ SmallInside r θ V d.val D.val s.val := by
  have P : Frame r V := ⟨Zf,_,h,L⟩
  constructor
  · rintro ⟨a,b,f,q⟩
    have e := (P.small g _ _ _ _ _ _ B).mp q
    exact ⟨_,_,_,L.ord_height Zf h.1 e.1.1 a.property,b.property,f.property,e⟩
  rintro ⟨b,W,J,t,u,v,q⟩
  exact ⟨⟨_,L.contains Zf h.1.1 _ t⟩,⟨_,u⟩,⟨_,v⟩,(P.small g _ _ _ _ _ _ B).mpr q⟩

end
end F1PA.Sets
