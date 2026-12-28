import YarnI3.SelfOrbit

/-! The supremum of the critical sequence is fixed if it is below the original height. Restrict the self-map to that fixed rank. -/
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

namespace Normal
open LTF.A.Model (Ops IsPA num S lt le)
variable {M I : Type} [Ops M] [IsPA M] {Γ : Scope I X}
  {w l v j a b x y z k d u f : X} {A : F1PA.Sets.Presentation r w M} {i : M}

namespace Emb
variable (J : Emb A l v j) (P : Chain A l j a k) (H : Supremum A k l d)
include J P H

theorem fixed_sup (p : r d l) (e : r w d) : At r j d d := by
  have wl := H.below _ e
  have q := J.omega_fixed wl
  obtain ⟨b,t⟩ := J.elem.1.1.get (J.contains _ p)
  have lim := A.carry_limit J.frame.trans J.frame.trans J.elem t H.limit
  have kv := J.rank.maps_mem A.U J.height (J.contains _ wl) (J.contains _ p) H.sequence
  obtain ⟨g,h⟩ := J.elem.1.1.get kv
  have c : RankCover r v w d k := by
    intro x xd
    obtain ⟨i,y,u,s⟩ := H.cofinal _ xd
    refine ⟨_,A.mem i,?_⟩
    intro z _ a
    rw [P.maps.1.unique a u]
    exact H.limit.1.2.1 _ (H.sequence.2 _ _ u) _ s
  have c' := A.carry_cover J.frame.trans J.frame.trans J.elem q t h c
  have db : d = b := by
    apply F1PA.Sets.ext A.U
    intro x
    constructor
    · intro m
      obtain ⟨i,y,u,s⟩ := H.cofinal _ m
      obtain ⟨z,zs⟩ := P.maps.1.get (A.mem (S i))
      obtain ⟨at',yz⟩ := P.next _ _ _ u zs
      have zb := J.elem.preserves A.U at' t (H.sequence.2 _ _ u)
      exact lim.1.1 _ zb _ (lim.1.2.1 _ zb _ yz _ s)
    intro m
    obtain ⟨x',b',xx⟩ := lim.2.2 x m
    obtain ⟨n,nw,o⟩ := c' x' b'
    obtain ⟨i,rfl⟩ := A.full _ nw
    obtain ⟨y,ys⟩ := P.maps.1.get (A.mem i)
    obtain ⟨z,zs⟩ := P.maps.1.get (A.mem (S i))
    have yz := (P.next _ _ _ ys zs).1
    have gz := A.carry_graph J.frame.trans J.frame.trans J.elem h (J.index i) yz ys
    exact H.limit.1.1 _ (H.sequence.2 _ _ zs) _ (o z (J.elem.1.2 _ _ yz) gz _ xx)
  exact db.symm ▸ t

theorem restricted (C : First r l j a) (e : r w d) :
    ∃ u f, Level r d u ∧ Elem r f u u ∧ Orbit r w d f k := by
  rcases Ordinal.subset A.U H.limit.1.1 J.height.1 H.below with dl|rfl
  · obtain ⟨u,b⟩ := J.rank.lower A.U J.height.1 dl
    have fix := J.fixed_sup P H dl e
    obtain ⟨_,u',b',_,g⟩ := restriction_law A.U _ _ _ _ _ J.height J.rank J.height
      J.rank J.elem _ _ _ dl H.limit b fix
    have eq := b'.unique A.U H.limit.1.1 b
    subst u'
    obtain ⟨f,t⟩ := J.elem.1.1.truncate A.U (J.rank.below A.U J.height.1 dl b)
    exact ⟨u,f,b,g f t,P.orbit H C (fun x y m =>
      (t.at_iff J.elem.1.1 (b.contains A.U H.limit.1.1 x m)).symm)⟩
  exact ⟨_,_,J.rank,J.elem,P.orbit H C (fun _ _ _ => Iff.rfl)⟩

end Emb

def CofinalI3 (r : X → X → Prop) :=
  ∃ w l v j k, Omega r w ∧ Limit r l ∧ r w l ∧ Level r l v ∧
    Elem r j v v ∧ Orbit r w l j k

def NontrivialI3 (r : X → X → Prop) :=
  ∃ l v j, Limit r l ∧ Level r l v ∧ Elem r j v v ∧ ∃ x, r x v ∧ ¬ At r j x x

theorem cofinal_iff (U : PureZF r) : CofinalI3 r ↔ I3 r := by
  constructor
  · rintro ⟨w,l,v,j,k,o,u,e,b,t,m,⟨x,a,_,p,_,q,_⟩,_⟩
    exact ⟨w,l,v,j,o,u,e,b,t,a,m.2 _ _ p,q⟩
  rintro ⟨w,l,v,j,o,u,_,b,t,h⟩
  obtain ⟨M,ops,pa,⟨A⟩⟩ := arithmetic_exists X r U w o
  let J : Emb A l v j := ⟨u,b,t⟩
  obtain ⟨a,C⟩ := first U u.1 h
  obtain ⟨k,d,P,H,e⟩ := J.supremum C
  obtain ⟨z,f,s,g,q⟩ := J.restricted P H C e
  exact ⟨w,d,z,f,k,o,H.limit,e,s,g,q⟩

theorem nontrivial_iff (U : PureZF r) : NontrivialI3 r ↔ I3 r := by
  constructor
  · rintro ⟨l,v,j,u,b,t,h⟩
    obtain ⟨w,o⟩ := omega_exists U l
    obtain ⟨M,ops,pa,⟨A⟩⟩ := arithmetic_exists X r U w o
    let J : Emb A l v j := ⟨u,b,t⟩
    obtain ⟨a,e,m⟩ := J.moves_iff.mpr h
    exact ⟨w,l,v,j,o,u,J.above e m,b,t,a,e,m⟩
  rintro ⟨w,l,v,j,_,u,_,b,t,a,e,m⟩
  exact ⟨l,v,j,u,b,t,a,b.contains U u.1.1 _ e,m⟩

end Normal

end
end YarnI3
