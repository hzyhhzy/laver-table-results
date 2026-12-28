import F1PA.InternalFormula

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

variable {f₁ f₂ f₃ f₄ f₅ : I → X}

def Root (b : I → X) : Scope I X := fun f => f = b

namespace Var
theorem root (b : I → X) : Var (Root b) b := use rfl
end Var

namespace Local

theorem eq (v1 : Var Γ f₁) (v2 : Var Γ f₂) :
    Local r Γ (fun e => f₁ e = f₂ e) := by
  obtain ⟨L1,h1⟩ := v1.expose; obtain ⟨L2,h2⟩ := v2.expose
  refine ⟨(L1 ++ L2),fun i s u p => ?_⟩
  obtain ⟨t1,d1⟩ := h1 i s u p.left
  obtain ⟨t2,d2⟩ := h2 i s u p.right
  exact ⟨eqZ t1 t2,fun e => View.eq (d1 e) (d2 e)⟩

theorem mem (v1 : Var Γ f₁) (v2 : Var Γ f₂) :
    Local r Γ (fun e => r (f₁ e) (f₂ e)) := by
  obtain ⟨L1,h1⟩ := v1.expose; obtain ⟨L2,h2⟩ := v2.expose
  refine ⟨(L1 ++ L2),fun i s u p => ?_⟩
  obtain ⟨t1,d1⟩ := h1 i s u p.left
  obtain ⟨t2,d2⟩ := h2 i s u p.right
  exact ⟨memZ t1 t2,fun e => View.mem (d1 e) (d2 e)⟩

theorem at_ (v1 : Var Γ f₁) (v2 : Var Γ f₂) (v3 : Var Γ f₃) :
    Local r Γ (fun e => At r (f₁ e) (f₂ e) (f₃ e)) := by
  obtain ⟨L1,h1⟩ := v1.expose; obtain ⟨L2,h2⟩ := v2.expose; obtain ⟨L3,h3⟩ := v3.expose
  refine ⟨((L1 ++ L2) ++ L3),fun i s u p => ?_⟩
  obtain ⟨t1,d1⟩ := h1 i s u p.left.left
  obtain ⟨t2,d2⟩ := h2 i s u p.left.right
  obtain ⟨t3,d3⟩ := h3 i s u p.right
  exact ⟨LaverReflection.atZ t1 t2 t3,fun e => view_At (d1 e) (d2 e) (d3 e)⟩

theorem op (v1 : Var Γ f₁) (v2 : Var Γ f₂) (v3 : Var Γ f₃) :
    Local r Γ (fun e => OP r (f₁ e) (f₂ e) (f₃ e)) := by
  obtain ⟨L1,h1⟩ := v1.expose; obtain ⟨L2,h2⟩ := v2.expose; obtain ⟨L3,h3⟩ := v3.expose
  refine ⟨((L1 ++ L2) ++ L3),fun i s u p => ?_⟩
  obtain ⟨t1,d1⟩ := h1 i s u p.left.left
  obtain ⟨t2,d2⟩ := h2 i s u p.left.right
  obtain ⟨t3,d3⟩ := h3 i s u p.right
  exact ⟨LaverReflection.ordered t1 t2 t3,fun e => view_OP (d1 e) (d2 e) (d3 e)⟩

theorem sum (v1 : Var Γ f₁) (v2 : Var Γ f₂) (v3 : Var Γ f₃) :
    Local r Γ (fun e => Sum r (f₁ e) (f₂ e) (f₃ e)) := by
  obtain ⟨L1,h1⟩ := v1.expose; obtain ⟨L2,h2⟩ := v2.expose; obtain ⟨L3,h3⟩ := v3.expose
  refine ⟨((L1 ++ L2) ++ L3),fun i s u p => ?_⟩
  obtain ⟨t1,d1⟩ := h1 i s u p.left.left
  obtain ⟨t2,d2⟩ := h2 i s u p.left.right
  obtain ⟨t3,d3⟩ := h3 i s u p.right
  exact ⟨LaverReflection.addZ t1 t2 t3,fun e => view_Sum (d1 e) (d2 e) (d3 e)⟩

theorem succ (v1 : Var Γ f₁) (v2 : Var Γ f₂) :
    Local r Γ (fun e => Succ r (f₁ e) (f₂ e)) := by
  obtain ⟨L1,h1⟩ := v1.expose; obtain ⟨L2,h2⟩ := v2.expose
  refine ⟨(L1 ++ L2),fun i s u p => ?_⟩
  obtain ⟨t1,d1⟩ := h1 i s u p.left
  obtain ⟨t2,d2⟩ := h2 i s u p.right
  exact ⟨LaverReflection.succZ t1 t2,fun e => view_Succ (d1 e) (d2 e)⟩

theorem pow (v1 : Var Γ f₁) (v2 : Var Γ f₂) (v3 : Var Γ f₃) :
    Local r Γ (fun e => Exponent r (f₁ e) (f₂ e) (f₃ e)) := by
  obtain ⟨L1,h1⟩ := v1.expose; obtain ⟨L2,h2⟩ := v2.expose; obtain ⟨L3,h3⟩ := v3.expose
  refine ⟨((L1 ++ L2) ++ L3),fun i s u p => ?_⟩
  obtain ⟨t1,d1⟩ := h1 i s u p.left.left
  obtain ⟨t2,d2⟩ := h2 i s u p.left.right
  obtain ⟨t3,d3⟩ := h3 i s u p.right
  exact ⟨LaverReflection.powZ t1 t2 t3,fun e => view_Exponent (d1 e) (d2 e) (d3 e)⟩

theorem fn (v1 : Var Γ f₁) (v2 : Var Γ f₂) :
    Local r Γ (fun e => Fn r (f₁ e) (f₂ e)) := by
  obtain ⟨L1,h1⟩ := v1.expose; obtain ⟨L2,h2⟩ := v2.expose
  refine ⟨(L1 ++ L2),fun i s u p => ?_⟩
  obtain ⟨t1,d1⟩ := h1 i s u p.left
  obtain ⟨t2,d2⟩ := h2 i s u p.right
  exact ⟨LaverReflection.functionOn t1 t2,fun e => view_Fn (d1 e) (d2 e)⟩

theorem sub (v1 : Var Γ f₁) (v2 : Var Γ f₂) :
    Local r Γ (fun e => Sub r (f₁ e) (f₂ e)) := by
  obtain ⟨L1,h1⟩ := v1.expose; obtain ⟨L2,h2⟩ := v2.expose
  refine ⟨(L1 ++ L2),fun i s u p => ?_⟩
  obtain ⟨t1,d1⟩ := h1 i s u p.left
  obtain ⟨t2,d2⟩ := h2 i s u p.right
  exact ⟨LaverReflection.subSet t1 t2,fun e => view_Sub (d1 e) (d2 e)⟩

theorem empty (v1 : Var Γ f₁) :
    Local r Γ (fun e => Empty r (f₁ e)) := by
  obtain ⟨L1,h1⟩ := v1.expose
  refine ⟨L1,fun i s u p => ?_⟩
  obtain ⟨t1,d1⟩ := h1 i s u p
  exact ⟨LaverReflection.emptyZ t1,fun e => view_Empty (d1 e)⟩

theorem level (v1 : Var Γ f₁) (v2 : Var Γ f₂) :
    Local r Γ (fun e => Level r (f₁ e) (f₂ e)) := by
  obtain ⟨L1,h1⟩ := v1.expose; obtain ⟨L2,h2⟩ := v2.expose
  refine ⟨(L1 ++ L2),fun i s u p => ?_⟩
  obtain ⟨t1,d1⟩ := h1 i s u p.left
  obtain ⟨t2,d2⟩ := h2 i s u p.right
  exact ⟨LaverReflection.level t1 t2,fun e => view_Level (d1 e) (d2 e)⟩

theorem rest (v1 : Var Γ f₁) (v2 : Var Γ f₂) (v3 : Var Γ f₃) :
    Local r Γ (fun e => Restricted r (f₁ e) (f₂ e) (f₃ e)) := by
  obtain ⟨L1,h1⟩ := v1.expose; obtain ⟨L2,h2⟩ := v2.expose; obtain ⟨L3,h3⟩ := v3.expose
  refine ⟨((L1 ++ L2) ++ L3),fun i s u p => ?_⟩
  obtain ⟨t1,d1⟩ := h1 i s u p.left.left
  obtain ⟨t2,d2⟩ := h2 i s u p.left.right
  obtain ⟨t3,d3⟩ := h3 i s u p.right
  exact ⟨F1PA.restricted t1 t2 t3,fun e => view_Restricted (d1 e) (d2 e) (d3 e)⟩

theorem applied (v1 : Var Γ f₁) (v2 : Var Γ f₂) (v3 : Var Γ f₃) (v4 : Var Γ f₄) :
    Local r Γ (fun e => Applied r (f₁ e) (f₂ e) (f₃ e) (f₄ e)) := by
  obtain ⟨L1,h1⟩ := v1.expose; obtain ⟨L2,h2⟩ := v2.expose; obtain ⟨L3,h3⟩ := v3.expose; obtain ⟨L4,h4⟩ := v4.expose
  refine ⟨(((L1 ++ L2) ++ L3) ++ L4),fun i s u p => ?_⟩
  obtain ⟨t1,d1⟩ := h1 i s u p.left.left.left
  obtain ⟨t2,d2⟩ := h2 i s u p.left.left.right
  obtain ⟨t3,d3⟩ := h3 i s u p.left.right
  obtain ⟨t4,d4⟩ := h4 i s u p.right
  exact ⟨F1PA.applied t1 t2 t3 t4,fun e => view_Applied (d1 e) (d2 e) (d3 e) (d4 e)⟩


variable [Ops M] (A : Presentation r w M)
variable {a₁ a₂ a₃ : I → M}

theorem lt (va : Var Γ (fun e => A.bar (a₁ e))) (vb : Var Γ (fun e => A.bar (a₂ e))) :
    Local r Γ (fun e => LTF.A.Model.lt (a₁ e) (a₂ e)) :=
  (mem (r:=r) va vb).change (fun _ => A.order _ _)

theorem eqM (va : Var Γ (fun e => A.bar (a₁ e))) (vb : Var Γ (fun e => A.bar (a₂ e))) :
    Local r Γ (fun e => a₁ e = a₂ e) :=
  (eq (r:=r) va vb).change (fun _ => ⟨fun u => A.inj u,congrArg A.bar⟩)

theorem leM (va : Var Γ (fun e => A.bar (a₁ e))) (vb : Var Γ (fun e => A.bar (a₂ e))) :
    Local r Γ (fun e => le (a₁ e) (a₂ e)) :=
  (lt A va vb).either (eqM A va vb)

end Local

theorem Local.separate {b : I → X} (U : PureZF r) (c : X)
    (h : Local r (Root b) P) (u : I) :
    ∃ d, ∀ a, r (b a) d ↔ r (b a) c ∧ P a := by
  obtain ⟨L,f⟩ := h
  let ρ : Nat → X := fun n => L[n-1]?.getD c
  let s := fun a => setAt ρ 0 (b a)
  have t : Supplies (N (L.length+1)) s (Root b) := by
    intro g p; change g = b at p; subst g
    exact ⟨N 0,fun a => ⟨Nat.zero_lt_succ _,rfl⟩⟩
  have k : Provides (N (L.length+1)) s L := by
    intro x hx
    obtain ⟨i,hi⟩ := List.mem_iff_get.mp hx
    refine ⟨N (i.val+1),fun a => ?_⟩
    change i.val+1 < L.length+1 ∧ s a (i.val+1) = x
    exact ⟨Nat.succ_lt_succ i.isLt,by simp [s,setAt,ρ,i.isLt,←hi]⟩
  obtain ⟨φ,v⟩ := f _ _ t k
  obtain ⟨q,hq,_⟩ := v u
  obtain ⟨d,D⟩ := cut U c (i:=N (L.length+1)) (s:=ρ) (φ:=φ)
    (P:=fun x => LTF.B.Fm.Holds r (setAt ρ 0 x) q) (fun _ => ⟨q,hq,Iff.rfl⟩)
  exact ⟨d,fun a => (D _).trans (and_congr Iff.rfl ((v a).atForm hq))⟩

theorem Local.set {P : X → Prop} (U : PureZF r) (c : X)
    (h : Local r (Root id) P) : ∃ d, ∀ x, r x d ↔ r x c ∧ P x :=
  h.separate U c c

end
end F1PA.Sets

