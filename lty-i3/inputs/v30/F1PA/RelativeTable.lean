import F1PA.RelativeTruth
/-! The nested quantification over assignments is exact, including
nonstandard arities. No external induction on the formula code. -/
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

theorem updates (n v d i t a : InSet r V) :
    (∀ u, Maps (Rel r V) u n v ∧ Agree (Rel r V) i t u → At (Rel r V) d a u) ↔
    (∀ u, Maps r u n.val v.val ∧ Agree r i.val t.val u → At r d.val a.val u) := by
  constructor
  · rintro h u ⟨m,e⟩
    exact (L.graph ..).mp (h ⟨_,L.maps_mem n.property v.property m⟩
      ⟨(L.maps ..).mpr m,(L.agree ..).mpr e⟩)
  rintro h u ⟨m,e⟩
  exact (L.graph ..).mpr (h _ ⟨(L.maps ..).mp m,(L.agree ..).mp e⟩)

theorem table (n v l d : InSet r V) :
    Table (Rel r V) n v l d ↔ Table r n.val v.val l.val d.val := by
  constructor
  · rintro ⟨pool,law⟩
    constructor
    · intro u m
      obtain ⟨p,h,t,q,o⟩ := pool ⟨_,L.trans _ d.property _ m⟩ m
      exact ⟨_,h,_,(L.maps ..).mp q,(L.op ..).mp o⟩
    intro t m
    let b : InSet r V := ⟨_,L.maps_mem n.property v.property m⟩
    obtain ⟨e,h,N,I,A⟩ := law b ((L.maps ..).mpr m)
    refine ⟨(L.atom0 ..).mp e,(L.atom1 ..).mp h,?_,?_,?_⟩
    · rintro i p ⟨u,q⟩
      have x := L.trans _ l.property _ u
      have r' := N ⟨_,x⟩ ⟨_,L.tag2_mem x q⟩ ⟨u,(L.tag2 ..).mpr q⟩
      exact (L.graph ..).symm.trans (r'.trans (not_congr (L.graph ..)))
    · rintro i j p ⟨u,w,q⟩
      have x := L.trans _ l.property _ u
      have y := L.trans _ l.property _ w
      have r' := I ⟨_,x⟩ ⟨_,y⟩ ⟨_,L.node3_mem x y q⟩ ⟨u,w,(L.node3 ..).mpr q⟩
      exact (L.graph ..).symm.trans (r'.trans (imp_congr (L.graph ..) (L.graph ..)))
    rintro i j p ⟨u,w,q⟩
    have x := L.trans _ n.property _ u
    have y := L.trans _ l.property _ w
    have r' := A ⟨_,x⟩ ⟨_,y⟩ ⟨_,L.node4_mem x y q⟩ ⟨u,w,(L.node4 ..).mpr q⟩
    exact (L.graph ..).symm.trans (r'.trans (L.updates ..))
  rintro ⟨pool,law⟩
  constructor
  · intro u m
    obtain ⟨p,h,t,q,o⟩ := pool u.val m
    exact ⟨⟨_,L.trans _ l.property _ h⟩,h,⟨_,L.maps_mem n.property v.property q⟩,
      (L.maps ..).mpr q,(L.op ..).mpr o⟩
  intro t m
  obtain ⟨e,h,N,I,A⟩ := law _ ((L.maps ..).mp m)
  refine ⟨(L.atom0 ..).mpr e,(L.atom1 ..).mpr h,?_,?_,?_⟩
  · rintro i p ⟨u,q⟩
    exact (L.graph ..).trans ((N _ _ ⟨u,(L.tag2 ..).mp q⟩).trans (not_congr (L.graph ..).symm))
  · rintro i j p ⟨u,w,q⟩
    exact (L.graph ..).trans ((I _ _ _ ⟨u,w,(L.node3 ..).mp q⟩).trans
      (imp_congr (L.graph ..).symm (L.graph ..).symm))
  rintro i j p ⟨u,w,q⟩
  exact (L.graph ..).trans ((A _ _ _ ⟨u,w,(L.node4 ..).mp q⟩).trans (L.updates ..).symm)

theorem elem (low : r D V) (B : Frame r D) (langs : ∀ n, NatSet r n → ∃ l, Lang r n l)
    (f v w : InSet r V) : Elem (Rel r V) f v w ↔ Elem r f.val v.val w.val := by
  constructor
  · rintro ⟨h,u⟩
    refine ⟨(L.maps ..).mp h,?_⟩
    intro n m
    let i : InSet r V := ⟨_,L.nat_mem m⟩
    obtain ⟨l,d,c,p,q,t,k⟩ := u i ((L.nat low B _).mpr m)
    obtain ⟨y,g⟩ := langs n m
    refine ⟨l.val,d.val,c.val,(L.lang i l ⟨y,L.lang_mem low B m g,g⟩).mp p,
      (L.table ..).mp q,(L.table ..).mp t,?_⟩
    intro a s
    obtain ⟨b,o,z,e⟩ := k ⟨_,L.maps_mem i.property v.property s⟩ ((L.maps ..).mpr s)
    refine ⟨b.val,(L.maps ..).mp o,(L.transport ..).mp z,?_⟩
    intro x j
    exact (L.graph ..).symm.trans
      ((e ⟨_,L.trans _ l.property _ j⟩ j).trans (L.graph ..))
  rintro ⟨h,u⟩
  refine ⟨(L.maps ..).mpr h,?_⟩
  intro n m
  have e := (L.nat low B n).mp m
  obtain ⟨l,d,c,p,q,t,k⟩ := u n.val e
  have j := L.lang_mem low B e p
  refine ⟨⟨l,j⟩,⟨d,L.table_mem j n.property v.property q⟩,⟨c,L.table_mem j n.property w.property t⟩,
    (L.lang _ _ ⟨l,j,p⟩).mpr p,(L.table ..).mpr q,(L.table ..).mpr t,?_⟩
  intro a s
  obtain ⟨b,o,z,eq⟩ := k _ ((L.maps ..).mp s)
  refine ⟨⟨_,L.maps_mem n.property w.property o⟩,(L.maps ..).mpr o,(L.transport ..).mpr z,?_⟩
  intro x j
  rw [L.graph,L.graph]
  exact eq _ j

end Frame
end
end F1PA.Sets
