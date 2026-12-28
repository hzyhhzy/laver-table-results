import F1PA.LowerTarget
/-! Reduction to three facts about elementary embeddings of ranks.
Only the third one uses the critical orbit. -/
namespace F1PA.Sets
open LTF.HUGE.Standard (PureZF)
open LTF.HUGE.Standard.Template
open LTF.B.Fm (setAt)
open LaverReflection (T Z N allZ exZ eqZ atZ memZ)
open LTF.A.Model (Ops IsPA num S le lt)
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 5500
variable {X M I : Type} {r : X → X → Prop} {w v l k p g f u x y z a b c e j : X}
variable {Γ : (I → X) → Prop} {P Q : I → Prop}

open LTF.A.Model (add mul lt_irrefl le_refl zero_le lt_succ lt_of_lt_of_le
 lt_of_le_of_lt le_of_lt lt_succ_self zero_lt_succ le_trans le_of_not_lt not_lt_of_le lt_trans)
variable [Ops M]

variable {θ δ η U V W R T' G H Y d q o s t : X}

variable {a' b' c' f' g' : X}

variable {B D F J K P₁ P₂ P₃ R₁ R₂ R₃ : X}

variable {Y₁ Y₂ Y₃ Y₄ Y₅ : X}
def AdjacentLaw (r : X → X → Prop) :=
  ∀ w l v j k p, Core r w l v j k p → ∀ i θ U η V, r i w → At r k i θ →
    At r j θ η → Level r θ U → Level r η V → Adjacent r θ U η V

structure RankRules : Prop where
  restrict : ∀ (X : Type) (r : X → X → Prop), PureZF r → RestrictionLaw r
  raise : ∀ (X : Type) (r : X → X → Prop), PureZF r → RaiseLaw r
  adjacent : ∀ (X : Type) (r : X → X → Prop), PureZF r → AdjacentLaw r

variable [IsPA M] (A : Presentation r w M)
include A in
theorem make_interpolants (res : RestrictionLaw r) (up : RaiseLaw r)
    (lim : Limit r θ) (L : Level r θ U)
    (hi : Limit r η) (H : Level r η V) (θη : r θ η)
    (ref : Adjacent r θ U η V) (seed : TargetAt r θ U η g η) :
    Nonempty (Interpolants r θ U g) := by
  obtain ⟨S,T,h,q,s,t⟩ := domain_sets A.U hi.1 θ U
  have z := seed
  obtain ⟨_,_,_,_,_,_,E,_⟩ := z
  obtain ⟨o,id',m⟩ := identity_target A.U lim L (hi.1.1 _ θη) E
  refine ⟨⟨lim,L,S,o,(s _).mpr ⟨_,seed⟩,(s _).mpr ⟨_,m⟩,id',h,T,?_,?_⟩⟩
  · intro R hR
    obtain ⟨b,r⟩ := (s _).mp hR
    exact ⟨b,r.bounded A.U hi.1 q,(t ..).mpr r⟩
  intro R _ n b _ w
  obtain ⟨F,B,z⟩ := (t ..).mp w
  refine ⟨F,B,z.trans,z.inc A.U lim.1 L,z.2.2.2.2.1,z.2.2.2.2.2.1,?_⟩
  intro P ps a ha
  obtain ⟨c,k⟩ := (s _).mp ps
  obtain ⟨Y,x,u,m,r,l⟩ := Admissible.lower_target A res up lim L hi H θη ref z id' n k ha
  exact ⟨Y,x,(s _).mpr ⟨x,u⟩,m,u.bounded A.U hi.1 q,(t ..).mpr u,r,l⟩

theorem interpolation_of_ranks (rules : RankRules) : LocalInterpolation := by
  intro X r w l v j k p Zf C i iw _ a θ U g _ h G
  obtain ⟨M,ops,pa,⟨A⟩⟩ := arithmetic_exists X r Zf w C.1
  obtain ⟨n,rfl⟩ := A.full _ iw
  obtain ⟨x,η,kx,kη,d⟩ := C.next_orbit A n
  have e := C.orbit.1.1.unique kx h
  subst x
  have lim := C.limits A h
  have hi := C.limits A kη
  have θη := C.increasing A (lt_succ_self n) h kη
  have θl := C.orbit.1.2 _ _ h
  obtain ⟨_,V,B,jU,res⟩ := rules.restrict X r Zf _ _ _ _ _ C.2.1 C.2.2.2.1
    C.2.1 C.2.2.2.1 C.2.2.2.2.1 θ U η θl lim G.level d
  have ref := rules.adjacent X r Zf _ _ _ _ _ _ C _ _ _ _ _ iw h d G.level B
  have J := C.2.2.2.2.1.1.1
  obtain ⟨F,f⟩ := J.truncate Zf G.sub
  have c : Cuts r θ F := by
    intro x hx y m u b hb z
    obtain ⟨i,t,q,v,n⟩ := C.cuts A θl x hx y (f.2 _ _ m) u b hb z
    have iθ : r i θ := hb.elim (fun k => lim.1.1 _ k _ q) fun t => t ▸ q
    exact ⟨i,t,q,(f.at_iff J (G.level.contains Zf lim.1.1 _ iθ)).mpr v,n⟩
  have seed : TargetAt r θ U η g η := ⟨F,V,hi,hi.1.1 _ θη,fun _ t => t,B,res _ f,
    G.trace.same f J (fun _ t => t),c⟩
  exact make_interpolants A (rules.restrict X r Zf) (rules.raise X r Zf) lim G.level hi B θη ref seed

end
end F1PA.Sets

namespace F1PA

theorem upper_of_ranks (H : Sets.RankRules) : Laver.Arith.PA ((RF .seg).imp Tot) :=
  upper_of_interpolation (Sets.interpolation_of_ranks H)

theorem from_ranks (C : Reading.Construction .cone) (H : Sets.RankRules) : Target :=
  from_interpolation C (Sets.interpolation_of_ranks H)

end F1PA
