import YarnI3.TraceFormulas

/-! Internal codes of finite orbits, right powers, and permitted trace witnesses. -/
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

namespace Traces
open LaverReflection (allZ exZ joinZ andS orS impS iffS notZ memZ eqZ atZ ordered
  omegaZ level limitZ subSet succZ natZ emptyZ functionOn elementary finiteZ)
local infixr:42 " ⋏ " => joinZ andS
local infixr:40 " ⋎ " => joinZ orS
local infixr:38 " ⟹ " => joinZ impS
local infixr:36 " ⟺ " => joinZ iffS
variable {ι : T} {ρ : Nat → X}

def RightPowerZ (a V g m y : T) : Z :=
  exZ fun d => exZ fun f => exZ fun o =>
    succZ m d ⋏
    functionOn f d ⋏
    emptyZ o ⋏
    (exZ fun z => eqZ g z ⋏ atZ f o z) ⋏
    atZ f m y ⋏
    allZ fun i =>
      memZ i m ⟹
      exZ fun j => exZ fun u => exZ fun v =>
        succZ i j ⋏ atZ f i u ⋏ atZ f j v ⋏ ComposeZ a V g u v

theorem view_RightPower {ta tV tg tm ty : T} {a V g m y : X}
    (ha : Slot ι ρ ta a) (hV : Slot ι ρ tV V)
    (hg : Slot ι ρ tg g) (hm : Slot ι ρ tm m)
    (hy : Slot ι ρ ty y) :
    View r ι ρ (RightPowerZ ta tV tg tm ty) (RightPower r a V g m y) := by
  apply View.ex; intro d
  apply View.ex; intro f
  apply View.ex; intro o
  apply View.both (view_Succ hm.wk.wk.wk Slot.top.wk.wk)
  apply View.both (view_Fn Slot.top.wk Slot.top.wk.wk)
  apply View.both (view_Empty Slot.top)
  apply View.both
  · apply View.ex; intro z
    apply View.both (View.eq hg.wk.wk.wk.wk Slot.top)
    exact view_At Slot.top.wk.wk Slot.top.wk Slot.top
  apply View.both (view_At Slot.top.wk hm.wk.wk.wk hy.wk.wk.wk)
  apply View.all; intro i
  apply View.imp (View.mem Slot.top hm.wk.wk.wk.wk)
  apply View.ex; intro j
  apply View.ex; intro u
  apply View.ex; intro v
  apply View.both (view_Succ Slot.top.wk.wk.wk Slot.top.wk.wk)
  apply View.both (view_At Slot.top.wk.wk.wk.wk.wk Slot.top.wk.wk.wk Slot.top.wk)
  apply View.both (view_At Slot.top.wk.wk.wk.wk.wk Slot.top.wk.wk Slot.top)
  exact view_Compose ha.wk.wk.wk.wk.wk.wk.wk hV.wk.wk.wk.wk.wk.wk.wk hg.wk.wk.wk.wk.wk.wk.wk Slot.top.wk Slot.top

def OrbitZ (F b m y : T) : Z :=
  exZ fun d => exZ fun f => exZ fun o =>
    succZ m d ⋏
    functionOn f d ⋏
    emptyZ o ⋏
    (exZ fun z => eqZ b z ⋏ atZ f o z) ⋏
    atZ f m y ⋏
    allZ fun i =>
      memZ i m ⟹
      exZ fun j => exZ fun u => exZ fun v => succZ i j ⋏ atZ f i u ⋏ atZ f j v ⋏ atZ F u v

theorem view_Orbit {tF tb tm ty : T} {F b m y : X}
    (hF : Slot ι ρ tF F) (hb : Slot ι ρ tb b)
    (hm : Slot ι ρ tm m) (hy : Slot ι ρ ty y) :
    View r ι ρ (OrbitZ tF tb tm ty) (RecGraph r (fun t => b = t) (At r F) m y) := by
  apply View.ex; intro d
  apply View.ex; intro f
  apply View.ex; intro o
  apply View.both (view_Succ hm.wk.wk.wk Slot.top.wk.wk)
  apply View.both (view_Fn Slot.top.wk Slot.top.wk.wk)
  apply View.both (view_Empty Slot.top)
  apply View.both
  · apply View.ex; intro z
    apply View.both (View.eq hb.wk.wk.wk.wk Slot.top)
    exact view_At Slot.top.wk.wk Slot.top.wk Slot.top
  apply View.both (view_At Slot.top.wk hm.wk.wk.wk hy.wk.wk.wk)
  apply View.all; intro i
  apply View.imp (View.mem Slot.top hm.wk.wk.wk.wk)
  apply View.ex; intro j
  apply View.ex; intro u
  apply View.ex; intro v
  apply View.both (view_Succ Slot.top.wk.wk.wk Slot.top.wk.wk)
  apply View.both (view_At Slot.top.wk.wk.wk.wk.wk Slot.top.wk.wk.wk Slot.top.wk)
  apply View.both (view_At Slot.top.wk.wk.wk.wk.wk Slot.top.wk.wk Slot.top)
  exact view_At hF.wk.wk.wk.wk.wk.wk.wk Slot.top.wk Slot.top

def FiniteCrossingZ (a V R F : T) : Z :=
  IdTraceZ V R ⋎
  exZ fun b => exZ fun t => exZ fun z =>
    FirstDiagonalZ a R b ⋏ natZ t ⋏ OrbitZ F b t z ⋏ notZ (memZ z a)

theorem view_FiniteCrossing {ta tV tR tF : T} {a V R F : X}
    (ha : Slot ι ρ ta a) (hV : Slot ι ρ tV V)
    (hR : Slot ι ρ tR R) (hF : Slot ι ρ tF F) :
    View r ι ρ (FiniteCrossingZ ta tV tR tF) (FiniteCrossing r a V R F) := by
  apply View.either (view_IdTrace hV hR)
  apply View.ex; intro b
  apply View.ex; intro t
  apply View.ex; intro z
  apply View.both (view_FirstDiagonal ha.wk.wk.wk hR.wk.wk.wk Slot.top.wk.wk)
  apply View.both (view_NatSet Slot.top.wk)
  apply View.both (view_Orbit hF.wk.wk.wk Slot.top.wk.wk Slot.top.wk Slot.top)
  apply View.neg
  exact View.mem Slot.top ha.wk.wk.wk

def AllowedZ (a V e R : T) : Z :=
  exZ fun b => exZ fun F => exZ fun W =>
    limitZ b ⋏
    subSet a b ⋏
    subSet b e ⋏ level b W ⋏ elementary F V W ⋏ MemTraceZ V F R ⋏ FiniteCrossingZ a V R F

theorem view_Allowed {ta tV te tR : T} {a V e R : X}
    (ha : Slot ι ρ ta a) (hV : Slot ι ρ tV V)
    (he : Slot ι ρ te e) (hR : Slot ι ρ tR R) :
    View r ι ρ (AllowedZ ta tV te tR) (Allowed r a V e R) := by
  apply View.ex; intro b
  apply View.ex; intro F
  apply View.ex; intro W
  apply View.both (view_Limit Slot.top.wk.wk)
  apply View.both (view_Sub ha.wk.wk.wk Slot.top.wk.wk)
  apply View.both (view_Sub Slot.top.wk.wk he.wk.wk.wk)
  apply View.both (view_Level Slot.top.wk.wk Slot.top)
  apply View.both (view_Elem Slot.top.wk hV.wk.wk.wk Slot.top)
  apply View.both (view_MemTrace hV.wk.wk.wk Slot.top.wk hR.wk.wk.wk)
  exact view_FiniteCrossing ha.wk.wk.wk hV.wk.wk.wk hR.wk.wk.wk Slot.top.wk

end Traces

end
end YarnI3
