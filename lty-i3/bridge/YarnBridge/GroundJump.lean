import YarnBridge.Through
import YarnBridge.CriticalStep
import YarnHu.LTF.CHOICE.GroundJump

/-! The jump and reflection argument of Hu (GroundJump and JumpPrinciple), using external countability of the upper model in place of an arithmetic enumeration. -/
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

open LTF.CHOICE.Syntax
open YarnI3.DescentModel (countable)

theorem reflect {B : Base s} {F : Base t} {a : X → Y} {k m : Y → U} {δ : Y}
    {R T : LTF.CHOICE.Syntax.Predicate} (e : countable U)
    (S : Collapse.Step B F δ k m) (E : Collapse.TVMap r s a)
    (low : ∀ x, s (a x) (B.stage δ))
    (u : LTF.CHOICE.Syntax.Universal regularCode R) (v : LTF.CHOICE.Syntax.Universal (jumpCode R) T) :
    Principle R T r := by
  intro b g d x ob ok
  have o : Lift.Iteration.Ordered s (a b) (a g) :=
    ((Coded.ordered (i:=0) (j:=1)).move E (two b g)).mp ob
  let P := o.poset
  have ready : R s (three P.base P.graph (a d)) :=
    ((u.code.three (i:=0) (j:=1) (k:=2)).move E (three b g d)).mp ok
  have p : Coded (fun r z => ∃ ν, Safe T r (z 0) (z 1) (z 2) (z 3) ν) := by
    apply Coded.ex
    exact v.code.safe
  apply (p.move E (four b g d x)).mpr
  refine ⟨δ,?_⟩
  apply safeOfDense (P:=P) B ⟨S.low,_,B.stageAt S.low.1,S.small⟩ ⟨low b,low g,low d,low x⟩ v
  intro y
  let Q := Collapse.oldOrder S.initial P
  have h : Collapse.Carries s t k P Q := ⟨S.initial,rfl,rfl⟩
  obtain ⟨K,D,ky,rich⟩ := count_through e F Q (h.send y)
  let L := h.context B.toSets D
  have q : Ready L.mem (L.eval (a d)) := u.sound (P:=P) (a:=fun _ => a d) ready L
  have md := lowOrdinal L S.low (low b) (low d) S.small q.1.limit.1
  refine ⟨h.pre K,L,ky,jumpOfDense (L.base B) q md u ?_⟩
  intro u' l' R' keys col pres z
  have law := (columnsIff (L.base B) (L.checkOrdinal B δ S.low.1)).mp col
  exact S.jumpAfter h L D rfl (low b) (low g) rich md q.1 q.2 keys law pres z

theorem principle (e : countable X) {R T : LTF.CHOICE.Syntax.Predicate}
    (u : LTF.CHOICE.Syntax.Universal regularCode R) (v : LTF.CHOICE.Syntax.Universal (jumpCode R) T) :
    Principle R T C.mem := by
  let i : A.NatIn := num 0
  have h := reflect (ground_count C e) (step C i) (low_to_next C i) (small C i) u v
  exact ((u.code.principle v.code).move (low_to_ground C i)
    (fun _ => (⟨A.w,C.omega_mem i⟩ : LevelObj C i))).mp h

end
end YarnBridge
