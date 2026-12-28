import YarnBridge.TreeI3

/-! From a width-one witness in a countable ZF model, the first nonzero critical rank in each corresponding generic extension satisfies ZFC with an internal I3 embedding. -/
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

namespace Iteration
variable {C} (I : Iteration C)

open Extension
open LTF.A.Model (zero_lt_succ)
variable {I} {i : A.NatIn} {G : (I.Q i).Cond → Prop} {H : (I.Q (S i)).Cond → Prop}
  {J : (I.Q i).Context G} {E : (I.Q (S i)).Context H}

open ArrayRows.Model

theorem first_extension (I : Iteration C)
    {G : (I.Q (S (num 0))).Cond → Prop} (J : (I.Q (S (num 0))).Context G) :
    PureZF (R C J (S (num 0))) ∧ ChoiceIn (R C J (S (num 0))) ∧ I3 (R C J (S (num 0))) := by
  let i := num 0 (M:=A.NatIn)
  obtain ⟨st,o⟩ := atDirect C _ (I.part (S i)).valid J (I.direct (le_refl (S i)))
  have choice := ac C J st o
  refine ⟨zf C J st,choice,?_⟩
  obtain ⟨U,s⟩ := serial (I.prior i J)
  have t := (I.fromPrior i J).serialUp s
  exact Tree.serial_i3 (J.base (groundBase C)) (extensionPA C J) (limit.mpr (lim C J i))
    (rank C J i) (frame C J (S i)) (Link.lower J (lt_succ_self i)) choice t

theorem excludes (I : Iteration C) : ¬ BadReal A := by
  intro b
  let i := S (num 0 : A.NatIn)
  obtain ⟨p⟩ := I.inhabited i
  obtain ⟨G,J,_,_⟩ := count_through (ground_count C I.count) (groundBase C) (I.Q i) p
  exact (I.stop b (le_refl i) J).2.2 (I.first_extension J).2.2

end Iteration

end
end YarnBridge
