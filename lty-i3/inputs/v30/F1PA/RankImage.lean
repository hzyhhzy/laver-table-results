import F1PA.ApplicationTests
/-! For every internal a < λ prove V_a ⊆ j(V_a) inside the sense of
the model. The proof does not assume that an image is pointwise. -/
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

variable {θ δ η U V W R T' G H Y d q o s t : X}

variable {a' b' c' f' g' : X}


theorem Level.member (Zf : PureZF r) (ord : Ordinal r l) (L : Level r l v)
    (h : r a l) (B : Level r a U) : r U v :=
  L.lift Zf ord h B fun _ p => p

theorem Level.restriction_mem (Zf : PureZF r) (lim : Limit r l) (L : Level r l v)
    (a : r U v) (E : Elem r f v v) (h : Restricted r f U g) : r g v := by
  obtain ⟨Y,p⟩ := E.1.1.get a
  obtain ⟨b,W,bl,layer,u,t⟩ := L.both Zf lim a (E.1.2 _ _ p)
  have tr := layer.transitive (lim.1.2.1 _ bl)
  obtain ⟨D,incl,_,lift⟩ := L.space Zf lim bl layer
  apply lift
  intro q qg
  obtain ⟨x,Xu,y,o⟩ := h.1.1 _ qg
  exact incl _ ⟨x,y,tr _ u _ Xu,tr _ t _ (E.preserves Zf (h.2 _ _ ⟨q,qg,o⟩) p Xu),o⟩

namespace Presentation
variable [IsPA M] (A : Presentation r w M)
include A

theorem rank_image_over {B₁ B₂ : X} (lim : Limit r l) (L : Level r l v)
    (T : Trans r B₁) (sv : Sub r v B₁) (tv : Sub r v B₂) (E : Elem r j B₁ B₂)
    (al : r a l) (B : Level r a U) (h : At r j U Y) : Sub r U Y := by
  obtain ⟨F,d⟩ := L.ladder
  obtain ⟨b,s⟩ := d.get al
  have eq := B.unique A.U (lim.1.2.1 _ al) (d.lower A.U lim.1 al s)
  subst b
  let bad := fun t => ∃ x y, At r F t x ∧ At r j x y ∧ ¬ Sub r x y
  have form : Local r (Root id) bad := by
    unfold bad
    apply Local.ex; apply Local.ex
    apply Local.both (Local.at_ (.const _) (Var.root id).wk.wk (Var.use (More.prev More.this)))
    apply Local.both (Local.at_ (.const _) (Var.use (More.prev More.this)) (Var.top _))
    exact (Local.sub (Var.use (More.prev More.this)) (Var.top _)).neg
  obtain ⟨C,H⟩ := Local.set A.U l form
  apply Classical.byContradiction
  intro n
  obtain ⟨t,q,low⟩ := foundation A.U ((H _).mpr ⟨al,_,_,s,h,n⟩)
  obtain ⟨tl,W,Z,tw,jw,no⟩ := (H _).mp q
  apply no
  intro x xw
  obtain ⟨i,it,V,m,k⟩ := (d.levels _ _ tw x).mp xw
  have il := lim.1.1 _ tl _ it
  have vl := L.member A.U lim.1 il (d.lower A.U lim.1 il m)
  obtain ⟨V',e⟩ := E.1.1.get (sv _ vl)
  have sub : Sub r V V' := Classical.byContradiction fun n =>
    low _ it ((H _).mpr ⟨il,_,_,m,e,n⟩)
  have src : CoversSubsets r B₁ V W :=
    fun y _ p => (d.levels _ _ tw _).mpr ⟨i,it,V,m,p⟩
  have xv := d.subset lim.1.1 tl tw _ xw
  exact A.carry_subsets T E e jw src x (tv _ xv) (fun z h => sub _ (k z h))

theorem rank_image (lim : Limit r l) (L : Level r l v) (E : Elem r j v v)
    (al : r a l) (B : Level r a U) (h : At r j U Y) : Sub r U Y :=
  A.rank_image_over lim L (L.transitive lim.1.1) (fun _ h => h) (fun _ h => h) E al B h

end Presentation
end
end F1PA.Sets
