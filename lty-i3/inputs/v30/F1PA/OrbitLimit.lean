import F1PA.WideImage

/-! All critical heights are limits. The cofinal orbit forbids a closed
initial segment above a moved point. -/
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

theorem Local.limit_ {a : I → X} (v : Var Γ a) :
    Local r Γ (fun e => Limit r (a e)) := by
  obtain ⟨L,h⟩ := v.expose
  refine ⟨L,fun i s u p => ?_⟩
  obtain ⟨t,d⟩ := h i s u p
  exact ⟨LaverReflection.limitZ t,fun e => view_Limit (d e)⟩

theorem Local.elem {a b c : I → X} (u : Var Γ a) (v : Var Γ b) (q : Var Γ c) :
    Local r Γ (fun e => Elem r (a e) (b e) (c e)) := by
  obtain ⟨L₁,d₁⟩ := u.expose
  obtain ⟨L₂,d₂⟩ := v.expose
  obtain ⟨L₃,d₃⟩ := q.expose
  refine ⟨(L₁ ++ L₂) ++ L₃,fun i s u p => ?_⟩
  obtain ⟨t₁,x⟩ := d₁ i s u p.left.left
  obtain ⟨t₂,y⟩ := d₂ i s u p.left.right
  obtain ⟨t₃,z⟩ := d₃ i s u p.right
  exact ⟨LaverReflection.elementary t₁ t₂ t₃,fun e => view_Elem (x e) (y e) (z e)⟩

namespace Presentation
variable [IsPA M] (A : Presentation r w M)

theorem unbounded_test :
    A.Test 10 (fun V s => ∀ x, r x V → r x (s 0) → ∃ y, r y V ∧ r y (s 0) ∧ r x y) := by
  have t := ((Test.mem A (by decide : 2 < 10) (by decide : 0 < 10)).both
    (Test.mem A (by decide : 1 < 10) (by decide : 2 < 10))).ex (by decide : 2 < 10)
  apply (((Test.mem A (by decide : 1 < 10) (by decide : 0 < 10)).imp t).all
    (by decide : 1 < 10)).change
  intro v s
  simp [setAt]

include A in
theorem carry_limit (T : Trans r v) (T' : Trans r u) (E : Elem r j v u)
    (ha : At r j a b) (h : Limit r a) : Limit r b := by
  have q := A.unbounded_test.transfer (s:=fun _ => a) (t:=fun _ => b) E (fun _ _ => ha)
  simp at q
  have av := E.1.1.dom ha
  refine ⟨A.carry_ordinal T T' E ha h.1,?_,?_⟩
  · intro k
    apply h.2.1
    intro x m
    obtain ⟨z,p⟩ := E.1.1.get (T _ av _ m)
    exact k _ (E.preserves A.U p ha m)
  intro x hx
  have t := q.mp ?_ x (T' _ (E.1.2 _ _ ha) _ hx) hx
  · obtain ⟨y,_,m,u⟩ := t
    exact ⟨_,m,u⟩
  intro x _ m
  obtain ⟨y,e,q⟩ := h.2.2 _ m
  exact ⟨_,T _ av _ e,e,q⟩

end Presentation

def Cuts (r : X → X → Prop) (θ f : X) :=
  ∀ x, r x θ → ∀ y, At r f x y → r x y → ∀ d, (r d θ ∨ d = θ) → r x d →
    ∃ a b, r a d ∧ At r f a b ∧ ¬r b d

namespace Core
variable [IsPA M] (A : Presentation r w M) (C : Core r w l v j k p)
include C A

theorem limits {i : M} (h : At r k (A.bar i) θ) : Limit r θ := by
  let P := fun i => ∀ x, At r k (A.bar i) x → Limit r x
  have d : Local r (Root A.bar) P := by
    unfold P
    apply Local.all
    exact (Local.at_ (.const _) (Var.root _).wk (Var.top _)).imp (Local.limit_ (Var.top _))
  have L := C.2.2.2.1
  have E := C.2.2.2.2.1
  have T := L.transitive C.2.1.1.1
  suffices P i from this _ h
  apply A.induct d
  · intro a ka
    obtain ⟨R,t⟩ := trace_exists A.U v j
    apply A.critical_limit C.2.1.1 L T E t
    have al := C.orbit.1.2 _ _ ka
    have av := L.contains A.U C.2.1.1.1 _ al
    obtain ⟨x,y,kx,ky,jx⟩ := C.next_orbit A (num 0)
    have eq := C.orbit.1.1.unique kx ka
    subst x
    have xy := C.increasing A (zero_lt_succ _) ka ky
    refine ⟨al,(t.at_value A.U E.1.1 av av jx).mpr xy,?_⟩
    obtain ⟨z,c,o,kc,_,_,fix⟩ := C.orbit.2.1
    have e := o.unique A.U A.zero
    subst z
    have f := C.orbit.1.1.unique kc ka
    subst c
    intro b ba m
    have bv := L.contains A.U C.2.1.1.1 _ (C.2.1.1.1 _ al _ ba)
    exact irreflexive A.U b ((t.at_value A.U E.1.1 bv bv (fix _ ba)).mp m)
  intro i ih y fy
  obtain ⟨a,b,x,z,g⟩ := C.next_orbit A i
  have eq := C.orbit.1.1.unique z fy
  subst b
  exact A.carry_limit T T E g (ih _ x)

omit [IsPA M] in
theorem cuts (d : r θ l) : Cuts r θ j := by
  intro x xt y xy m b sb xb
  have bl : r b l := sb.elim (C.2.1.1.1 _ d _) fun e => e.symm ▸ d
  have xl := C.2.1.1.1 _ d _ xt
  have ord := C.2.1.1
  obtain ⟨z,a,o,ka,_,_,fix⟩ := C.orbit.2.1
  have za := o.unique A.U A.zero
  subst z
  have ab : r a b := by
    rcases ord.2.2 _ (C.orbit.1.2 _ _ ka) _ xl with q|q|q
    · exact ord.2.1 _ bl _ xb _ q
    · exact q.symm ▸ xb
    · have eq := C.2.2.2.2.1.1.1.unique xy (fix _ q)
      exact (irreflexive A.U x (eq ▸ m)).elim
  apply Classical.byContradiction
  intro no
  let P := fun i => ∀ c, At r k (A.bar i) c → r c b
  have dp : Local r (Root A.bar) P := by
    unfold P
    apply Local.all
    exact (Local.at_ (.const _) (Var.root _).wk (Var.top _)).imp (Local.mem (Var.top _) (.const _))
  obtain ⟨n,nw,c,cn,bc⟩ := C.orbit.2.2.2 _ bl
  obtain ⟨i,rfl⟩ := A.full _ nw
  suffices P i from irreflexive A.U c (ord.2.1 _ (C.orbit.1.2 _ _ cn) _ bc _ (this c cn))
  apply A.induct dp
  · intro c t
    exact C.orbit.1.1.unique ka t ▸ ab
  intro i ih t p
  obtain ⟨a,v,s,u,h⟩ := C.next_orbit A i
  have eq := C.orbit.1.1.unique u p
  subst v
  exact Classical.byContradiction fun n => no ⟨_,_,ih a s,h,n⟩

end Core
end
end F1PA.Sets
