import YarnBridge.DownNumbers
import YarnBridge.TwoRanks
import YarnHu.LTF.CHOICE.Check

/-! The full counterexample function is available below the top rank and survives the check-name map through any generic. -/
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

open Numeric

def omega : C.Ground := ⟨A.w,C.chain.sub (num 0) _ (C.omega_mem _)⟩

theorem below (i : A.NatIn) : C.mem (omega C) (C.height i) := by
  change A.rel A.w (C.κ i)
  exact (C.level i).ord_height A.U (C.lim i).1
      (F1PA.Labels.Arena.Interpretation.Full.omega_ord A.U A.W) (C.omega_mem i)

def groundPA : F1PA.Sets.Presentation C.mem (omega C) A.NatIn :=
  Preserve.down A.presentation C.outer (omega C).property C.ground_pure

theorem infinite : ∃ x, LTF.G.InductiveSet C.mem x :=
  ⟨omega C,omega_ind C.ground_pure (groundPA C).omega⟩

variable {P : Poset C.mem} {H : P.Cond → Prop} (J : P.Context H)

def extensionPA :
    F1PA.Sets.Presentation J.mem (J.check (groundBase C) (omega C)) A.NatIn :=
  Preserve.up (groundPA C) (J.initial (groundBase C)) (groundBase C) (J.base (groundBase C))

theorem keep (bad : ArrayRows.Model.BadReal A) :
    ∃ (q : Challenge A.NatIn) (F : J.Universe),
      Maps J.mem F (J.check (groundBase C) (omega C)) (J.check (groundBase C) (omega C)) ∧
      ∀ i, At J.mem F ((extensionPA C J).bar i) ((extensionPA C J).bar (q.f i)) := by
  obtain ⟨R,d,g⟩ := bad
  obtain ⟨q,f,m,h⟩ := Challenge.from_real d g
  let F : C.Ground := ⟨f,C.outer.maps_mem (omega C).property (omega C).property m⟩
  have k := J.initial (groundBase C)
  have p : Maps C.mem F (omega C) (omega C) := (C.outer.maps _ _ _).mpr m
  refine ⟨q,J.check (groundBase C) F,Preserve.map k p,fun i => ?_⟩
  have e : At C.mem F ((groundPA C).bar i) ((groundPA C).bar (q.f i)) :=
    (C.outer.graph _ _ _).mpr (h i)
  exact k.read_up e

end
end YarnBridge
