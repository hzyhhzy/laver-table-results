import YarnBridge.Histories

/-! Forcing at the actual critical ordinals of the given world. Each of these is a direct cut in any history long enough to contain it. -/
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

def part (i : A.NatIn) := I.run (C.height i) (strong C i).1.1

abbrev Q (i : A.NatIn) := (I.part i).U.L

theorem rising {i j : A.NatIn} (l : lt i j) : C.mem (C.height i) (C.height j) :=
  C.data.increasing A.presentation l (C.point i) (C.point j)

theorem selected (i : A.NatIn) :
    ∃ γ, I.rule.Select C.mem (C.height i) γ (I.Q i).base (I.Q i).graph :=
  (I.part i).lastSelect (I.part (S i)) (rising (C:=C) (lt_succ_self i)) (ground_rich C I.count)

theorem bound {i : A.NatIn} {j γ b g : C.Ground} (m : C.mem j (C.height i))
    (o : LTF.G.Ordinal C.mem γ) (h : I.rule.Select C.mem j γ b g) :
    C.mem γ (C.height i) := by
  have low : C.mem j (C.stage i) := C.ordinal_low i _ m
  obtain ⟨x,rfl⟩ := (C.ground_back _).mp low
  obtain ⟨u,_,_,_,f,_,_⟩ := h.reflect (groundBase C) (low_to_ground C i)
  have l : C.mem γ (C.stage i) := (C.ground_back _).mpr ⟨u,f⟩
  exact (C.ground_stage i).ord_height C.ground_pure (C.ground_limit i).1 (ordinal.mpr o) l

theorem direct {i j : A.NatIn} (h : le i j) :
    C.mem (C.height i) (I.part j).U.D.direct := by
  let L := I.part j
  have m : C.mem (C.height i) (C.height j) ∨ C.height i = C.height j :=
    h.imp (fun l => rising l) (congrArg _)
  refine (L.U.direct _).mpr ⟨m,strong C i,?_⟩
  intro x u
  have l : C.mem x (C.height j) := by
    rcases m with z|z
    · exact L.U.F.ord.1 _ z _ u
    rwa [← z]
  obtain ⟨γ,d,ν,k,r,p,b,g,a⟩ := L.U.total _ l
  exact ⟨γ,d,ν,k,r,p,b,g,a,I.bound u (L.rows.line l a).2.1
    (L.rows.select (groundBase C) L.U.F.ord l a)⟩

abbrev site {i j : A.NatIn} (h : lt i j) := (I.part j).site (rising (C:=C) h)

theorem same {i j : A.NatIn} (h : lt i j) :
    I.Q i = (I.part j).U.F.side (I.site h) :=
  (I.part i).last (I.part j) (rising h) (ground_rich C I.count)

theorem inhabited (i : A.NatIn) : Nonempty (I.Q i).Cond := by
  rw [I.same (lt_succ_self i)]
  exact (I.part _).U.inhabited _

theorem low (i : A.NatIn) (p : (I.Q i).Cond) : C.mem p.val (C.stage i) := by
  rw [← groundStage]
  revert p
  rw [I.same (lt_succ_self i)]
  exact (I.part (S i)).valid.conditionsLow (a:=I.site (lt_succ_self i))
    (I.direct (.inl (lt_succ_self i)))

theorem stop {i j : A.NatIn} (bad : ArrayRows.Model.BadReal A) (h : le i j)
    {H : (I.Q j).Cond → Prop} (J : (I.Q j).Context H) :
    PureZF (Extension.R C J i) ∧ ChoiceIn (Extension.R C J i) ∧ ¬ I3 (Extension.R C J i) :=
  Extension.stopAt C _ (I.part j).valid J bad (I.direct h)

end Iteration

end
end YarnBridge
