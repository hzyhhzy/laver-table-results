import F1PA.TraceDomain
/-! Building the identity, finding a moved point and crossing a given
cutoff from an admissible representation. -/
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
variable [Ops M]

variable {θ δ η U V W R T' G H Y d q o s t : X}

variable {a' b' c' f' g' : X}

variable {B D F K P₁ P₂ P₃ R₁ R₂ R₃ : X}

variable {Y₁ Y₂ Y₃ Y₄ Y₅ : X}

theorem identity_graph (Zf : PureZF r) (U : X) :
    ∃ e, Fn r e U ∧ ∀ x, r x U → At r e x x := by
  obtain ⟨W,h⟩ := pair_space Zf U
  obtain ⟨e,p⟩ := Local.set Zf W (P:=fun q => ∃ x, r x U ∧ OP r q x x) (by
    apply Local.ex
    exact (Local.mem (Var.top _) (.const _)).both
      (Local.op (Var.root id).wk (Var.top _) (Var.top _)))
  have f (x : X) (u : r x U) : At r e x x := by
    obtain ⟨q,t⟩ := ordered Zf x x
    exact ⟨_,(p _).mpr ⟨h _ _ _ u u t,x,u,t⟩,t⟩
  refine ⟨e,⟨?_,?_⟩,f⟩
  · intro q m
    obtain ⟨_,x,u,t⟩ := (p _).mp m
    exact ⟨_,u,_,t⟩
  intro x xu
  refine ⟨x,f _ xu,?_⟩
  rintro y ⟨q,g,s⟩
  obtain ⟨_,z,_,t⟩ := (p _).mp g
  obtain ⟨a,b⟩ := s.inj t
  exact a.trans b.symm

theorem identity_target (Zf : PureZF r) (L : Limit r θ) (W : Level r θ U)
    (inc : Sub r θ η) (m : Elem r F U V) :
    ∃ o, IdTrace r U o ∧ TargetAt r θ U η o θ := by
  obtain ⟨e,t,d⟩ := identity_graph Zf U
  obtain ⟨o,H⟩ := trace_exists Zf U e
  have test {a b} (p : At r e a b) : a = b := t.unique (d _ (t.dom p)) p
  have E : Elem r e U U := by
    refine ⟨⟨t,fun x y h => test h ▸ t.dom h⟩,?_⟩
    intro n hn
    obtain ⟨l,c,_,f,s,_⟩ := m.2 _ hn
    refine ⟨_,_,_,f,s,s,fun a g => ⟨a,g,?_,fun _ _ => Iff.rfl⟩⟩
    intro i k
    obtain ⟨x,u⟩ := g.1.get k
    exact ⟨_,_,u,u,d _ (g.2 _ _ u)⟩
  refine ⟨o,?_,e,U,L,fun _ h => h,inc,W,E,H,?_⟩
  · intro q
    rw [H]
    constructor
    · rintro ⟨x,xu,y,yu,p,z,k,a⟩
      exact ⟨x,y,xu,yu,p,(test k).symm ▸ a⟩
    rintro ⟨x,y,xu,yu,p,k⟩
    exact ⟨x,xu,y,yu,p,x,d _ xu,k⟩
  intro x _ y p q
  exact (irreflexive Zf _ (test p ▸ q : r y y)).elim

theorem Cuts.restrict (Zf : PureZF r) (o : Ordinal r θ) (W : Level r θ U) (t : Trans r l) (h : r θ l)
    (p : Cuts r l f) (e : Restricted r f U g) (F : Fn r f v) : Cuts r θ g := by
  intro x m y u q d sub xd
  have s := t _ h _ m
  have dh : r d l := sub.elim (t _ h _) fun v => v.symm ▸ h
  obtain ⟨a,b,m,j,n⟩ := p x s y (e.2 _ _ u) q d (.inl dh) xd
  have ah : r a θ := sub.elim (fun dθ => o.1 _ dθ _ m) fun v => v ▸ m
  exact ⟨_,_,m,(e.at_iff F (W.contains Zf o.1 _ ah)).mpr j,n⟩

namespace Admissible
variable [IsPA M] (A : Presentation r w M)
include A

theorem cross (lim : Limit r θ) (L : Level r θ U)
    (h : Admissible r θ U η R b F V) (one : IdTrace r U o) (ne : R ≠ o) :
    ∃ i, r i θ ∧ ∀ d, r d θ → r i d → ∀ e, At r F d e → r θ e := by
  have tv := h.trans
  obtain ⟨_,_,_,_,E,m,cut⟩ := h
  have active : ∃ x, r x θ ∧ At r R x x := by
    apply Classical.byContradiction
    intro no
    have q : Quiet r θ R := fun x hx t => no ⟨x,hx,t⟩
    have eq := A.trace_fixed lim L tv E m lim.1 (fun _ k => k) L q one
    apply ne
    refine eq.eq A.U m.clean ?_
    intro z v
    obtain ⟨x,y,l,r,p,_⟩ := (one z).mp v
    exact ⟨_,_,l,r,p⟩
  obtain ⟨x,xt,q⟩ := active
  have xu := L.contains A.U lim.1.1 _ xt
  obtain ⟨y,xy⟩ := E.1.1.get xu
  obtain ⟨i,z,it,g,no⟩ := cut _ xt _ xy ((m.at_value A.U E.1.1 xu xu xy).mp q)
    θ (.inr rfl) xt
  have t := L.transitive lim.1.1
  have oz := A.carry_ordinal t tv E g (lim.1.lower it)
  refine ⟨i,it,?_⟩
  intro d dt h e de
  have oe := A.carry_ordinal t tv E de (lim.1.lower dt)
  have ze := E.preserves A.U g de h
  rcases lim.1.compare A.U oz with m|m|m
  · exact oe.1 _ ze _ m
  · exact m.symm ▸ ze
  exact (no m).elim

end Admissible
end
end F1PA.Sets
