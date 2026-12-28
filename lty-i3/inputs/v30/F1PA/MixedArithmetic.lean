import F1PA.InternalInduct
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

open LTF.A.Model (DP DT join sat Cover dp_eq dp_lt dp_and dt_var dt_const dt_mul dt_add dt_pow app₁)
open Machine (Look Power size Valid)
namespace Local
variable (A) {n : Nat}

theorem sat_formula (φ : Laver.Arith.Form n) (ρ : I → Fin n → M)
    (h : ∀ t, Var Γ (fun e => A.bar (ρ e t))) :
    Local r Γ (fun e => sat (ρ e) φ) := by
  let L := fun t => Classical.choose (h t).expose
  refine ⟨(List.finRange n).flatMap L,fun i s u p => ?_⟩
  have f (t) : Fits i s (fun e => A.bar (ρ e t)) := by
    apply Classical.choose_spec (h t).expose _ _ u
    exact fun y g => p y (List.mem_flatMap.mpr ⟨t,List.mem_finRange _,g⟩)
  let σ := fun t => Classical.choose (f t)
  exact ⟨Presentation.evalF σ φ,fun e => A.formula φ (fun t => Classical.choose_spec (f t) e)⟩

theorem lift_join {k : Nat} (θ : Fin k → M) (ρ : I → Fin n → M)
    (h : ∀ t, Var Γ (fun e => A.bar (ρ e t))) :
    ∀ t, Var Γ (fun e => A.bar (join θ (ρ e) t)) := by
  induction n with
  | zero => exact fun t => Var.const (A.bar (θ t))
  | succ n ih =>
    intro t
    refine Fin.cases (h 0) (fun j => ?_) t
    exact ih (fun e i => ρ e i.succ) (fun l => h l.succ) j

theorem arith {P : (Fin n → M) → Prop} (dp : DP P) (ρ : I → Fin n → M)
    (h : ∀ t, Var Γ (fun e => A.bar (ρ e t))) : Local r Γ (fun e => P (ρ e)) := by
  obtain ⟨l,w⟩ := dp
  have cov : Cover l l.get := fun x hx => by
    obtain ⟨j,hj⟩ := List.mem_iff_get.mp hx
    exact ⟨j,hj⟩
  obtain ⟨φ,hφ⟩ := w _ cov
  exact (sat_formula A φ (fun e => join l.get (ρ e)) (lift_join A _ _ h)).change
    (fun _ => hφ _)

theorem arith₃ {P : M → M → M → Prop}
    (dp : DP (n:=3) (fun e => P (e 0) (e 1) (e 2))) {a b c : I → M}
    (x : Var Γ (fun e => A.bar (a e))) (y : Var Γ (fun e => A.bar (b e)))
    (z : Var Γ (fun e => A.bar (c e))) : Local r Γ (fun e => P (a e) (b e) (c e)) := by
  let ρ := fun e => (Fin.cases (a e) (Fin.cases (b e) (Fin.cases (c e) Fin.elim0)) : Fin 3 → M)
  refine arith A dp ρ ?_
  exact Fin.cases x (Fin.cases y (Fin.cases z (fun j => Fin.elim0 j)))

variable {a₁ a₂ a₃ : I → M}
theorem look (d : M)
    (x : Var Γ (fun e => A.bar (a₁ e))) (y : Var Γ (fun e => A.bar (a₂ e)))
    (z : Var Γ (fun e => A.bar (a₃ e))) :
    Local r Γ (fun e => Look d (a₁ e) (a₂ e) (a₃ e)) :=
  arith₃ A (P:=Look d) (app₁ Machine.prov_def
    (Internal.dt_tag4 0 (dt_const d) (dt_var 0) (dt_var 1) (dt_var 2))) x y z

theorem power (d : M)
    (x : Var Γ (fun e => A.bar (a₁ e))) (y : Var Γ (fun e => A.bar (a₂ e))) :
    Local r Γ (fun e => Power d (a₁ e) (a₂ e)) :=
  arith₃ A (P:=fun i a _ => Power d i a) (app₁ Machine.prov_def
    (Reading.dt_tag3 1 (dt_const d) (dt_var 0) (dt_var 1))) x y (c:=fun _ => num 0) (.const _)

theorem valid (d : M) (x : Var Γ (fun e => A.bar (a₁ e))) :
    Local r Γ (fun e => Valid d (a₁ e)) :=
  (lt A (a₁:=fun _ => num 0) (.const _) x).both (leM A x (a₂:=fun _ => d) (.const _))

theorem succM (x : Var Γ (fun e => A.bar (a₁ e))) (y : Var Γ (fun e => A.bar (a₂ e))) :
    Local r Γ (fun e => S (a₁ e) = a₂ e) :=
  (succ (r:=r) x y).change (fun _ =>
    ⟨fun h => A.inj ((A.next _).unique A.U h),fun h => h ▸ A.next _⟩)

theorem sumM (x : Var Γ (fun e => A.bar (a₁ e))) (y : Var Γ (fun e => A.bar (a₂ e)))
    (z : Var Γ (fun e => A.bar (a₃ e))) :
    Local r Γ (fun e => add (a₁ e) (a₂ e) = a₃ e) :=
  arith₃ A (P:=fun a b c => add a b = c)
    (dp_eq (dt_add (dt_var 0) (dt_var 1)) (dt_var 2)) x y z

end Local
end
end F1PA.Sets

