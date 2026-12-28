import YarnBridge.LocalForcing

/-! The descending relation is definable in the original ZF model. Width one therefore prohibits even an initial scoring in a single generic extension. -/
namespace YarnBridge
open F1PA.Sets
open LTF.HUGE.Standard (PureZF)
open LTF.B LTF.B.Fm
open LaverReflection (N T Z)
open LTF.CHOICE
open YarnI3 YarnI3.FiniteLift
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 10000
variable {X Y U : Type} {r : X → X → Prop} {s : Y → Y → Prop} {t : U → U → Prop}

open scoped F1PA.Sets.World
attribute [local instance] World.pa
variable {A : World X} (C : Witness A)

open LTF.A.Model (num S le lt le_refl zero_le lt_succ_self)

namespace Define
open LTF.CHOICE.Syntax
variable {C} {D E : Type} {Γ : F1PA.Sets.Scope D X} {Δ : F1PA.Sets.Scope E X}
  {i j : D → A.NatIn} {x y z b g q : D → C.Ground} {I : Iteration C}
variable (I)

theorem options (d : Inside A.rel Γ i) (v : Inside A.rel Γ x) :
    Local A.rel Γ (fun e => I.Options (i e) (x e)) := by
  unfold Iteration.Options
  apply Local.either ((d.eq (.param _)).both (start I v))
  apply Local.either ((d.eq (.param _)).both (gate I (.param _) _ v))
  apply Local.either ((d.eq (.param _)).both (gate I (.param _) _ v))
  apply Local.existsM A.presentation
  exact (d.wk.eq (succ (succ (succ Inside.bind)))).both (active I (succ Inside.bind) v.wk)

theorem definable : Witness.DefFamily (A:=A) I.Family := by
  intro D Γ i x h v
  have a : Inside A.rel Γ i := ⟨Term.atom h⟩
  unfold Iteration.Family
  apply exInside (omega C)
  exact (Inside.bind.val.eq (Term.atom v.wk)).both
    ((Inside.bind.mem (height C (succ a)).wk).both (options I a.wk Inside.bind))

theorem noFirst : ¬ I.HasFirst := fun h => Iteration.contradiction h (definable I)

end Define

end
end YarnBridge
