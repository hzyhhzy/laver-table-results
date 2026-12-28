import YarnI3.NumericSide

/-! Local formulas for the longer Hilbert row tags, formation and the proof-tape lookup relation. -/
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

open LTF.A.Model (dp_eq dt_var dt_const app₁ app₂)
open F1PA.Internal (dt_tag2 dt_tag4)
variable (A : F1PA.Sets.Presentation r w M) {i j m n p : I → M}

theorem tag3 (k : Nat) (u : Var Γ (fun e => A.bar (i e)))
    (v : Var Γ (fun e => A.bar (j e))) (y : Var Γ (fun e => A.bar (m e)))
    (z : Var Γ (fun e => A.bar (n e))) :
    Local r Γ (fun e => i e = LTF.H.pack k [j e,m e,n e]) := by
  let σ := fun e => (cons (i e) (cons (j e) (cons (m e) (cons (n e) Fin.elim0))) : Fin 4 → M)
  exact Local.arith A (dp_eq (dt_var 0) (F1PA.Reading.dt_tag3 k (dt_var 1) (dt_var 2) (dt_var 3)))
    σ (Fin.cases u (Fin.cases v (Fin.cases y (Fin.cases z (fun h => Fin.elim0 h)))))

theorem tag4 (k : Nat) (u : Var Γ (fun e => A.bar (i e)))
    (v : Var Γ (fun e => A.bar (j e))) (y : Var Γ (fun e => A.bar (m e)))
    (z : Var Γ (fun e => A.bar (n e))) (s : Var Γ (fun e => A.bar (p e))) :
    Local r Γ (fun e => i e = LTF.H.pack k [j e,m e,n e,p e]) := by
  let σ := fun e => (cons (i e) (cons (j e) (cons (m e) (cons (n e) (cons (p e) Fin.elim0)))) :
    Fin 5 → M)
  exact Local.arith A (dp_eq (dt_var 0) (dt_tag4 k (dt_var 1) (dt_var 2) (dt_var 3) (dt_var 4)))
    σ (Fin.cases u (Fin.cases v (Fin.cases y (Fin.cases z (Fin.cases s (fun h => Fin.elim0 h))))))

theorem formation (u : Var Γ (fun e => A.bar (i e))) (v : Var Γ (fun e => A.bar (j e))) :
    Local r Γ (fun e => F1PA.ZF.Row .seg 0 [i e,j e]) :=
  Local.arith₃ A (P:=fun i j _ => F1PA.ZF.Row .seg 0 [i,j])
    (app₁ (F1PA.ZF.defProv .seg) (dt_tag2 0 (dt_var 0) (dt_var 1)))
    u v (c:=fun _ => num 0) (.const _)

theorem tape_entry (B c : M) (u : Var Γ (fun e => A.bar (i e))) (v : Var Γ (fun e => A.bar (j e))) :
    Local r Γ (fun e => LTF.A.Model.Sequence.Read B c (i e) (j e)) :=
  Local.arith₃ A (P:=fun i j _ => LTF.A.Model.Sequence.Read B c i j)
    (app₂ (LTF.H.digit_def B c) (dt_var 0) (dt_var 1)) u v (c:=fun _ => num 0) (.const _)

end Numeric

end
end YarnI3
