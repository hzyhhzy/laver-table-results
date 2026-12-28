import YarnI3.NumbersInside

/-! Set-definable conversion from the offset convention of v30 to the actual chart index. The conversion uses the arithmetic of the internal omega. -/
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

namespace Interval
open LTF.A.Model (Ops IsPA num add S mul lt le pair pow le_refl le_trans zero_le lt_succ_self)
variable {M I : Type} [Ops M] {w v k u b f g x y z l D V : X} {Γ : Scope I X}
  {A : F1PA.Sets.Presentation r w M}

open LTF.A.Model (dt_add dt_mul dt_var dt_const dp_eq dt_pair)

def index (i n : M) := mul (num 2) (pair i (S (add i n)))

variable (A)

theorem index_def {a c d : I → M}
    (p : Var Γ (fun u => A.bar (a u))) (q : Var Γ (fun u => A.bar (c u)))
    (t : Var Γ (fun u => A.bar (d u))) :
    Local r Γ (fun u => index (a u) (c u) = d u) :=
  Local.arith₃ A (P := fun i n t => index i n = t)
    (dp_eq (dt_mul (dt_const _) (dt_pair (dt_var 0)
      (dt_add (dt_add (dt_var 0) (dt_var 1)) (dt_const _)))) (dt_var 2)) p q t

def Listed (g p : X) :=
  ∃ i n, ∃ a z, OP r a (A.bar i) (A.bar n) ∧ OP r p a z ∧
    At r g (A.bar (index i n)) z

theorem table_def (g : X) : Local r (Root id) (Listed A g) := by
  unfold Listed
  apply Local.existsM A
  apply Local.existsM A
  apply Local.ex
  apply Local.ex
  apply Local.both (Local.op (Var.top id).wk (Var.top A.bar).wk.wk.wk (Var.top A.bar).wk.wk)
  apply Local.both (Local.op (Var.root id).wk.wk.wk.wk (Var.top id).wk (Var.top _))
  have j : ∀ (i n : M) (x : X), At r g (A.bar (index i n)) x ↔
      ∃ t, index i n = t ∧ At r g (A.bar t) x := by
    intro i n x
    exact ⟨fun e => ⟨_,rfl,e⟩,fun ⟨_,h,k⟩ => h.symm ▸ k⟩
  simp only [j]
  apply Local.existsM A
  exact (index_def A (Var.top A.bar).wk.wk.wk.wk (Var.top A.bar).wk.wk.wk
    (Var.top _)).both (Local.at_ (.const g) (Var.top _) (Var.top id).wk)

end Interval

end
end YarnI3
