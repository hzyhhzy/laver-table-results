import F1PA.TraceAction
/-! From individual trace algebras to all the tables and projections.
The remaining hypothesis speaks only about sets at one cutoff at a time.
In particular it has no presentation of arithmetic, first-return index,
table, compatibility between tables or simultaneous choice of witnesses. -/
namespace F1PA.Sets
open LTF.HUGE.Standard (PureZF)
open LTF.HUGE.Standard.Template
open LTF.B.Fm (setAt)
open LaverReflection (T Z N allZ exZ eqZ atZ memZ)
open LTF.A.Model (Ops IsPA num S le lt)
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 5500
variable {X M I J : Type} {r : X → X → Prop} {w v l k p g f u x y z a b c e j : X}
variable {Γ : (I → X) → Prop} {P Q : I → Prop}

open LTF.A.Model (add mul lt_irrefl le_refl zero_le lt_succ lt_of_lt_of_le
 lt_of_le_of_lt le_of_lt lt_succ_self zero_lt_succ le_trans le_of_not_lt not_lt_of_le lt_trans)
variable [Ops M] {A : Presentation r w M}

open Machine (Look Power Valid size Last)
open LTF.A.Model (num_lt le_antisymm zero_lt_one lt_iff_add succ_le_of_lt add_comm
  add_right_cancel add_left_cancel add_assoc add_zero add_succ zero_add le_add_left
  le_add_right lt_add_of_pos_right lt_add_of_pos_left lt_trichotomy lt_asymm)
variable {D : Algebra r} {m n i d : M}

variable {θ δ η U V W R T' G Y q o s t : X}

variable {h : M}

def TraceLifts : Prop :=
  ∀ (X : Type) (r : X → X → Prop) (w l v j k p : X), PureZF r → Core r w l v j k p →
    ∀ i, r i w → ¬ Empty r i → ∀ a θ U g, (∃ o, Empty r o ∧ At r k o a) →
      At r k i θ → Generator r l v j a θ U g →
        Transfer r w l v j p θ U g ∧
        ∃ D : Algebra r, Geometry D θ U ∧ r g D.carrier ∧ D.Descent g

def Certified (B : TraceBlock A l v j k p) :=
  lt (num 0) B.h ∧ ∃ g, MemTrace r B.U j g ∧ Key A B.θ B.U g B.key ∧
    ∃ D : Algebra r, OnLevel D B.θ B.U ∧ ∃ L : PowerSequence A D g,
      B.row = L.val ∧ L.First (size B.n)

namespace Certified
variable {B T : TraceBlock A l v j k p}

theorem indexed (b : Certified B) : IndexedKey A j k (A.bar B.n) B.key := by
  obtain ⟨pos,g,h,key,D,o,L,_,f⟩ := b
  exact ⟨_,_,_,_,B.n,_,pos,B.height,o.rank,h,rfl,rfl,(L.return_iff o _).mpr f,key⟩

variable [IsPA M] (C : Core r w l v j k p)
include C

theorem project (b : Certified B) (t : Certified T) (u : le B.h T.h) (i : M) :
    Match r B.U (B.row i) (T.row i) := by
  obtain ⟨_,g,h,_,D,o,L,e,_⟩ := b
  obtain ⟨_,g',h',_,D',o',L',e',_⟩ := t
  have sub : Sub r B.θ T.θ ∧ Sub r B.U T.U := by
    rcases u with q|q
    · have k := C.increasing A q B.height T.height
      exact ⟨o'.lim.1.1 _ k,o'.rank.below A.U o'.lim.1 k o.rank⟩
    have z := B.height
    rw [q] at z
    have m := C.orbit.1.1.unique z T.height
    have x := o.rank
    rw [m] at x
    have v := x.unique A.U o'.lim.1.1 o'.rank
    rw [m,v]
    exact ⟨fun _ q => q,fun _ q => q⟩
  have seed : Match r B.U g g' := by
    intro q c
    rw [h.restrict h' sub.2 q]
    obtain ⟨x,y,u,v,s⟩ := c
    exact and_iff_left ⟨x,u,y,v,s⟩
  rw [e,e']
  exact L.restrict L' o o' sub.1 sub.2 seed i

theorem diagonal (b : Certified B) (t : Certified T) (u : le B.h T.h) (i : M) (x : X)
    (h : r x B.θ) : At r (B.row i) x x ↔ At r (T.row i) x x := by
  have q := project C b t u i
  obtain ⟨_,_,G⟩ := B.seed
  have m := G.level.contains A.U (C.2.1.1.2.1 _ (C.orbit.1.2 _ _ B.height)) x h
  exact q.at_ m m

variable (H : TraceLifts)
include H

omit [IsPA M] in
theorem lift (pos : lt (num 0) h) (z : At r k (A.bar (num 0)) a)
    (d : At r k (A.bar h) θ) (G : Generator r l v j a θ U g) :
    Transfer r w l v j p θ U g ∧ ∃ D : Algebra r, Geometry D θ U ∧ r g D.carrier ∧ D.Descent g :=
  H X r w l v j k p A.U C _ (A.mem h)
    (fun e => e _ ((A.order _ _).mpr pos)) a θ U g ⟨_,A.zero,z⟩ d G

omit H in
theorem assemble (pos : lt (num 0) h) (z : At r k (A.bar (num 0)) a)
    (d : At r k (A.bar h) θ) (G : Generator r l v j a θ U g)
    (u : Transfer r w l v j p θ U g) (o : Geometry D θ U) (L : PowerSequence A D g)
    (f : L.First (size n)) (key : Key A θ U g R) :
    ∃ B : TraceBlock A l v j k p, Certified B ∧ B.h = h ∧ B.n = n ∧ B.key = R ∧
      B.U = U ∧ B.row (num 1) = g := by
  obtain ⟨B,hb,nb,bt,bu,bk,row⟩ := L.asBlock C o z d G u f key
  refine ⟨B,?_,hb,nb,bk,bu,by rw [row,L.first]⟩
  unfold Certified
  rw [hb,nb,bt,bu,bk]
  exact ⟨pos,g,G.trace,key,D,o.toOnLevel,L,row,f⟩

theorem generate (pos : lt (num 0) h) (z : At r k (A.bar (num 0)) a)
    (d : At r k (A.bar h) θ) (G : Generator r l v j a θ U g) :
    ∃ B : TraceBlock A l v j k p, Certified B ∧ B.h = h ∧ B.U = U ∧ B.row (num 1) = g := by
  obtain ⟨u,D,o,m,drop⟩ := lift C H pos z d G
  let L := PowerSequence.build A D m
  obtain ⟨n,f⟩ := L.finite drop
  obtain ⟨R,key⟩ := key_exists A C (C.orbit.1.2 _ _ d) U g
  obtain ⟨B,b,t,_,_,y,r⟩ := assemble C pos z d G u o L f key
  exact ⟨B,b,t,y,r⟩

theorem recover (s : IndexedKey A j k e R) :
    ∃ B : TraceBlock A l v j k p, Certified B ∧ A.bar B.n = e ∧ B.key = R := by
  obtain ⟨h,θ,U,g,n,_,pos,d,x,y,rfl,rfl,ret,key⟩ := s
  obtain ⟨a,z⟩ := C.orbit.1.1.get (A.mem (num 0))
  obtain ⟨V,t,G⟩ := C.generator A pos z d
  have eq := G.level.unique A.U (C.2.1.1.2.1 _ (C.orbit.1.2 _ _ d)) x
  subst V
  have e := G.trace.unique A.U y
  subst t
  obtain ⟨u,D,o,m,_⟩ := lift C H pos z d G
  let L := PowerSequence.build A D m
  have f := (L.return_iff o.toOnLevel _).mp ret
  obtain ⟨B,b,_,q,k,_⟩ := assemble C pos z d G u o L f key
  exact ⟨B,b,congrArg A.bar q,k⟩

end Certified

theorem algebras_of_lifts (H : TraceLifts) : GeneratedAlgebras := by
  intro X r w l v j k p C M _ _ A
  obtain ⟨F,read⟩ := key_pool A C
  refine ⟨⟨F,Certified,?_,fun _ _ _ _ _ => Certified.generate C H,?_⟩⟩
  · intro e R
    rw [read]
    refine ⟨Certified.recover C H,?_⟩
    rintro ⟨B,b,rfl,rfl⟩
    exact b.indexed
  intro B D b d h i _ _ _
  exact Certified.diagonal C b d h i

end
end F1PA.Sets

namespace F1PA

theorem upper_of_lifts (H : Sets.TraceLifts) : Laver.Arith.PA ((RF .seg).imp Tot) :=
  upper_of_algebras (Sets.algebras_of_lifts H)

theorem from_lifts (C : Reading.Construction .cone) (H : Sets.TraceLifts) : Target :=
  from_algebras C (Sets.algebras_of_lifts H)

end F1PA
