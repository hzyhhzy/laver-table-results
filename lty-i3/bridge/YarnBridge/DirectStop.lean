import YarnBridge.ExtensionReader
import YarnHu.LTF.CHOICE.CollapseValidRounds

/-! At every critical direct cut of an actual valid iteration, the generic rank satisfies ZFC and cannot internally satisfy I3 in the presence of the given bad real. -/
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

open LTF.CHOICE.Syntax Lift
open YarnI3.DescentModel (countable)

namespace Extension
variable {q t₀ : C.Ground} (U : Build C.mem q t₀) (v : U.Valid (groundBase C))
    {H : U.L.Cond → Prop} (J : U.L.Context H) {i : A.NatIn}

include v in
theorem atDirect (m : C.mem (C.height i) U.D.direct) :
    Strong C J i ∧ Ordered C J i := by
  have h := (v.rounds m J).stabilizes
  exact ⟨h.strongAt,h.well⟩

include v in
theorem stopAt (bad : ArrayRows.Model.BadReal A)
    (m : C.mem (C.height i) U.D.direct) :
    PureZF (R C J i) ∧ ChoiceIn (R C J i) ∧ ¬ I3 (R C J i) := by
  obtain ⟨st,o⟩ := atDirect C U v J m
  exact ⟨zf C J st,ac C J st o,no_i3 C J bad st o⟩

theorem projection {a : Sites C.mem U.D.tail} (m : C.mem a.val U.D.direct)
    (valid : U.Valid (groundBase C)) :
    U.F.atInc U.limits (groundBase C) J a
      (((U.F.atContext U.limits (groundBase C) J a).base (groundBase C)).stage
        ((U.F.atContext U.limits (groundBase C) J a).check (groundBase C) a.val)) =
      (J.base (groundBase C)).stage (J.check (groundBase C) a.val) :=
  (valid.rounds m J).stabilizes.atEndpoint a.property
end Extension

end
end YarnBridge
