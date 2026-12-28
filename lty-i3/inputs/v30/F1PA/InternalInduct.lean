import F1PA.InternalAtoms

/-! Separation and induction for parameters that are sets of the inner
ZF model. No assumption that their traces are PA-definable is needed. -/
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


namespace Presentation
variable (A)

theorem local_cut {P : M → Prop} (h : Local r (Root A.bar) P) :
    ∃ d, ∀ x, r x d ↔ r x w ∧ ∃ n, x = A.bar n ∧ P n := by
  obtain ⟨B,F⟩ := h.separate A.U w (num 0)
  obtain ⟨D,G⟩ := (Local.mem (r:=r) (Var.root id) (Var.const B)).set A.U w
  refine ⟨D,fun x => (G x).trans ?_⟩
  apply and_congr_right; intro m
  obtain ⟨i,rfl⟩ := A.full _ m
  rw [id_eq,F,and_iff_right (A.mem _)]
  exact ⟨fun u => ⟨_,rfl,u⟩,fun ⟨_,e,p⟩ => (A.inj e).symm ▸ p⟩

theorem induct {P : M → Prop} (h : Local r (Root A.bar) P) (base : P (num 0))
    (step : ∀ n, P n → P (S n)) (m : M) : P m := by
  let D := fun x => ∃ n, x = A.bar n ∧ P n
  have v (i : M) (d : D (A.bar i)) : P i := by
    obtain ⟨n,e,p⟩ := d; exact (A.inj e).symm ▸ p
  exact v _ (A.induction_cut D (A.local_cut h) ⟨_,rfl,base⟩
    (fun i ih => ⟨_,rfl,step i (v _ ih)⟩) m)

theorem first {P : M → Prop} (h : Local r (Root A.bar) P) {m : M} (u : P m) :
    ∃ i, P i ∧ ∀ j, lt j i → ¬P j := by
  obtain ⟨D,F⟩ := A.local_cut h
  obtain ⟨x,hx,low⟩ := foundation A.U ((F _).mpr ⟨A.mem m,_,rfl,u⟩)
  obtain ⟨_,i,rfl,p⟩ := (F _).mp hx
  exact ⟨_,p,fun j l q => low _ ((A.order _ _).mpr l) ((F _).mpr ⟨A.mem j,_,rfl,q⟩)⟩

theorem strong {P : M → Prop} (h : Local r (Root A.bar) P)
    (step : ∀ n, (∀ i, lt i n → P i) → P n) (m : M) : P m := by
  apply Classical.byContradiction
  intro no
  obtain ⟨i,bad,small⟩ := A.first h.neg no
  exact bad (step i fun j d => Classical.byContradiction (small j d))

theorem same_at {G : X} (F : Fn r G w) (p : M → X) (q : ∀ i, At r G (A.bar i) (p i))
    {u : I → M} {v : I → X} (a : Var Γ (fun i => A.bar (u i))) (b : Var Γ v) :
    Local r Γ (fun i => p (u i) = v i) :=
  (Local.at_ (r:=r) (Var.const G) a b).change
    (fun _ => ⟨fun h => F.unique (q _) h,fun e => e ▸ q _⟩)

end Presentation

/-! Small scope test: an unrestricted existential quantified inside two
internal number quantifiers, with a fixed set as a parameter. -/
theorem local_mono (A : Presentation r w M) (G : X) :
    Local r (Root A.bar) (fun n => ∀ j, lt j n → ∃ x, At r G (A.bar j) x) := by
  apply Local.forallM A
  apply Local.imp
  · exact Local.lt A (Var.top _) (Var.use (.prev rfl))
  apply Local.ex
  exact Local.at_ (.const _) (Var.use (More.prev More.this)) (Var.top _)

end
end F1PA.Sets

