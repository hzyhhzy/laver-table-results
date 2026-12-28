import YarnI3.NumericStep

/-! Mixed first-order definition of a signed truth step. Only the arithmetic test of the outer constructor uses translation from PA. -/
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

namespace Numeric
open LTF.A.Model (Ops IsPA num add S mul lt le pair pow le_refl le_trans zero_le lt_succ_self)
open LTF.B.FromTape.Source (equal member impS negS allS)
open F1PA.Reading (Interpretation put here away)
variable {M I : Type} [Ops M] {w v k u b f g x y z l D V j a q : X} {Γ : Scope I X}
  {A : F1PA.Sets.Presentation r w M}

open LTF.A.Model (dp_eq dt_var dt_const)
open F1PA.Internal (dt_pair dt_tag2)
variable (A : F1PA.Sets.Presentation r w M) {a b c : I → M}

theorem node (k : Nat) (u : Var Γ (fun e => A.bar (a e)))
    (v : Var Γ (fun e => A.bar (b e))) (z : Var Γ (fun e => A.bar (c e))) :
    Local r Γ (fun e => a e = LTF.H.pack k [b e,c e]) :=
  Local.arith₃ A (P:=fun i j m => i = LTF.H.pack k [j,m])
    (dp_eq (dt_var 0) (dt_tag2 k (dt_var 1) (dt_var 2))) u v z

theorem unary (k : Nat) (u : Var Γ (fun e => A.bar (a e)))
    (v : Var Γ (fun e => A.bar (b e))) :
    Local r Γ (fun e => a e = LTF.H.pack k [b e]) :=
  Local.arith₃ A (P:=fun i j _ => i = LTF.H.pack k [j])
    (dp_eq (dt_var 0) (dt_pair (dt_const _) (dt_pair (dt_var 1) (dt_const _))))
    u v (c:=fun _ => num 0) (.const _)

def read (b : Bool) (t : X) (i : M) (f : X) :=
  if b then At r t (A.bar i) f else ¬ At r t (A.bar i) f

theorem read_def (b : Bool) {t f : I → X}
    (y : Var Γ t) (n : Var Γ (fun e => A.bar (a e))) (k : Var Γ f) :
    Local r Γ (fun e => read A b (t e) (a e) (f e)) := by
  cases b
  · exact (Local.at_ y n k).neg
  exact Local.at_ y n k

def OnStep (D : X) (s : Bool) (P N p : X) :=
  ∃ i f, OP r p (A.bar i) f ∧ Step A D (read A s P) (read A s N) i f

theorem defined (D : X) (s : Bool) : DefinedStep r (OnStep A D s) := by
  intro I Γ P Q p u v h
  unfold OnStep
  apply Local.existsM A; apply Local.ex
  apply Local.both (Local.op h.wk.wk (Var.top A.bar).wk (Var.top _))
  unfold Step
  apply Local.either
  · apply Local.existsM A; apply Local.existsM A
    apply Local.both (node A 0 (Var.top A.bar).wk.wk.wk (Var.top A.bar).wk (Var.top A.bar))
    apply Local.ex
    exact (Local.at_ (Var.top id).wk.wk.wk (Var.top A.bar).wk.wk (Var.top id)).both
      (Local.at_ (Var.top id).wk.wk.wk (Var.top A.bar).wk (Var.top id))
  apply Local.either
  · apply Local.existsM A; apply Local.existsM A
    apply Local.both (node A 1 (Var.top A.bar).wk.wk.wk (Var.top A.bar).wk (Var.top A.bar))
    apply Local.ex; apply Local.ex
    apply Local.both (Local.at_ (Var.top id).wk.wk.wk.wk (Var.top A.bar).wk.wk.wk (Var.top id).wk)
    exact (Local.at_ (Var.top id).wk.wk.wk.wk (Var.top A.bar).wk.wk (Var.top id)).both
      (Local.mem (Var.top id).wk (Var.top id))
  apply Local.either
  · apply Local.existsM A
    exact (unary A 2 (Var.top A.bar).wk.wk (Var.top A.bar)).both
      (read_def A s v.wk.wk.wk (Var.top A.bar) (Var.top id).wk)
  apply Local.either
  · apply Local.existsM A; apply Local.existsM A
    apply Local.both (node A 3 (Var.top A.bar).wk.wk.wk (Var.top A.bar).wk (Var.top A.bar))
    exact (read_def A s v.wk.wk.wk.wk (Var.top A.bar).wk (Var.top id).wk.wk).either
      (read_def A s u.wk.wk.wk.wk (Var.top A.bar) (Var.top id).wk.wk)
  apply Local.existsM A; apply Local.existsM A
  apply Local.both (node A 4 (Var.top A.bar).wk.wk.wk (Var.top A.bar).wk (Var.top A.bar))
  apply Local.all
  apply Local.imp
  · exact (Local.maps (Var.top id) (.const _) (.const _)).both
      (Local.agree (Var.top A.bar).wk.wk (Var.top id).wk.wk.wk (Var.top id))
  exact read_def A s u.wk.wk.wk.wk.wk (Var.top A.bar).wk (Var.top id)

end Numeric

end
end YarnI3
