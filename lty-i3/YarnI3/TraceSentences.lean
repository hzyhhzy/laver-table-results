import YarnI3.TraceRecurrences

/-! The trace-chain sentence. The quantifier in the link clause runs over the complete internal ω. -/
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

def RanksZ (a V e W : T) : Z :=
  limitZ a ⋏
  level a V ⋏
  limitZ e ⋏
  level e W ⋏
  memZ a e ⋏
  (allZ fun x => memZ x a ⟹ exZ fun d => memZ x d ⋏ memZ d a ⋏ limitZ d) ⋏
  exZ fun F => elementary F V W ⋏ allZ fun x => memZ x V ⟹ atZ F x x

theorem view_Ranks {ta tV te tW : T} {a V e W : X}
    (ha : Slot ι ρ ta a) (hV : Slot ι ρ tV V)
    (he : Slot ι ρ te e) (hW : Slot ι ρ tW W) :
    View r ι ρ (RanksZ ta tV te tW) (Ranks r a V e W) := by
  apply View.both (view_Limit ha)
  apply View.both (view_Level ha hV)
  apply View.both (view_Limit he)
  apply View.both (view_Level he hW)
  apply View.both (View.mem ha he)
  apply View.both
  · apply View.all; intro x
    apply View.imp (View.mem Slot.top ha.wk)
    apply View.ex; intro d
    apply View.both (View.mem Slot.top.wk Slot.top)
    apply View.both (View.mem Slot.top ha.wk.wk)
    exact view_Limit Slot.top
  apply View.ex; intro F
  apply View.both (view_Elem Slot.top hV.wk hW.wk)
  apply View.all; intro x
  apply View.imp (View.mem Slot.top hV.wk.wk)
  exact view_At Slot.top.wk Slot.top Slot.top

def ChainOfZ (w a V e s : T) : Z :=
  functionOn s w ⋏
  (allZ fun i => memZ i w ⟹ allZ fun g => atZ s i g ⟹ AllowedZ a V e g) ⋏
  allZ fun i =>
    memZ i w ⟹
    exZ fun j => exZ fun g => exZ fun f => exZ fun x =>
      succZ i j ⋏ atZ s i g ⋏ atZ s j f ⋏ RightPowerZ a V f i x ⋏ ComposeZ a V x f g

theorem view_ChainOf {tw ta tV te ts : T} {w a V e s : X}
    (hw : Slot ι ρ tw w) (ha : Slot ι ρ ta a)
    (hV : Slot ι ρ tV V) (he : Slot ι ρ te e)
    (hs : Slot ι ρ ts s) :
    View r ι ρ (ChainOfZ tw ta tV te ts) (ChainOf r w a V e s) := by
  apply View.both (view_Fn hs hw)
  apply View.both
  · apply View.all; intro i
    apply View.imp (View.mem Slot.top hw.wk)
    apply View.all; intro g
    apply View.imp (view_At hs.wk.wk Slot.top.wk Slot.top)
    exact view_Allowed ha.wk.wk hV.wk.wk he.wk.wk Slot.top
  apply View.all; intro i
  apply View.imp (View.mem Slot.top hw.wk)
  apply View.ex; intro j
  apply View.ex; intro g
  apply View.ex; intro f
  apply View.ex; intro x
  apply View.both (view_Succ Slot.top.wk.wk.wk.wk Slot.top.wk.wk.wk)
  apply View.both (view_At hs.wk.wk.wk.wk.wk Slot.top.wk.wk.wk.wk Slot.top.wk.wk)
  apply View.both (view_At hs.wk.wk.wk.wk.wk Slot.top.wk.wk.wk Slot.top.wk)
  apply View.both (view_RightPower ha.wk.wk.wk.wk.wk hV.wk.wk.wk.wk.wk Slot.top.wk Slot.top.wk.wk.wk.wk Slot.top)
  exact view_Compose ha.wk.wk.wk.wk.wk hV.wk.wk.wk.wk.wk Slot.top Slot.top.wk Slot.top.wk.wk

def BeginsZ (a V s k : T) : Z :=
  exZ fun o => exZ fun g => exZ fun y =>
    emptyZ o ⋏ atZ s o g ⋏ RightPowerZ a V g k y ⋏ notZ (IdTraceZ V y)

theorem view_Begins {ta tV ts tk : T} {a V s k : X}
    (ha : Slot ι ρ ta a) (hV : Slot ι ρ tV V)
    (hs : Slot ι ρ ts s) (hk : Slot ι ρ tk k) :
    View r ι ρ (BeginsZ ta tV ts tk) (Begins r a V s k) := by
  apply View.ex; intro o
  apply View.ex; intro g
  apply View.ex; intro y
  apply View.both (view_Empty Slot.top.wk.wk)
  apply View.both (view_At hs.wk.wk.wk Slot.top.wk.wk Slot.top.wk)
  apply View.both (view_RightPower ha.wk.wk.wk hV.wk.wk.wk Slot.top.wk hk.wk.wk.wk Slot.top)
  apply View.neg
  exact view_IdTrace hV.wk.wk.wk Slot.top

def AxiomAtZ (k : T) : Z :=
  exZ fun w => exZ fun a => exZ fun V => exZ fun e => exZ fun W => exZ fun s =>
    omegaZ w ⋏ memZ w a ⋏ RanksZ a V e W ⋏ ChainOfZ w a V e s ⋏ BeginsZ a V s k

theorem view_AxiomAt {tk : T} {k : X}
    (hk : Slot ι ρ tk k) :
    View r ι ρ (AxiomAtZ tk) (AxiomAt r k) := by
  apply View.ex; intro w
  apply View.ex; intro a
  apply View.ex; intro V
  apply View.ex; intro e
  apply View.ex; intro W
  apply View.ex; intro s
  apply View.both (view_Omega Slot.top.wk.wk.wk.wk.wk)
  apply View.both (View.mem Slot.top.wk.wk.wk.wk.wk Slot.top.wk.wk.wk.wk)
  apply View.both (view_Ranks Slot.top.wk.wk.wk.wk Slot.top.wk.wk.wk Slot.top.wk.wk Slot.top.wk)
  apply View.both (view_ChainOf Slot.top.wk.wk.wk.wk.wk Slot.top.wk.wk.wk.wk Slot.top.wk.wk.wk Slot.top.wk.wk Slot.top)
  exact view_Begins Slot.top.wk.wk.wk.wk Slot.top.wk.wk.wk Slot.top hk.wk.wk.wk.wk.wk.wk

end Traces

end
end YarnI3
