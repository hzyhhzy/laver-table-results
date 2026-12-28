import YarnI3.TraceTests

/-! Codes in the pure membership language for restriction to squares, composition, and the first diagonal point. -/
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

def RectangleZ (V q : T) : Z :=
  exZ fun x => exZ fun y => memZ x V ⋏ memZ y V ⋏ ordered q x y

theorem view_Rectangle {tV tq : T} {V q : X}
    (hV : Slot ι ρ tV V) (hq : Slot ι ρ tq q) :
    View r ι ρ (RectangleZ tV tq) (Rectangle r V q) := by
  apply View.ex; intro x
  apply View.ex; intro y
  apply View.both (View.mem Slot.top.wk hV.wk.wk)
  apply View.both (View.mem Slot.top hV.wk.wk)
  exact view_OP hq.wk.wk Slot.top.wk Slot.top

def TraceSliceZ (V R s : T) : Z :=
  allZ fun q => memZ q s ⟺ memZ q R ⋏ RectangleZ V q

theorem view_TraceSlice {tV tR ts : T} {V R s : X}
    (hV : Slot ι ρ tV V) (hR : Slot ι ρ tR R)
    (hs : Slot ι ρ ts s) :
    View r ι ρ (TraceSliceZ tV tR ts) (TraceSlice r V R s) := by
  apply View.all; intro q
  apply View.iff (View.mem Slot.top hs.wk)
  apply View.both (View.mem Slot.top hR.wk)
  exact view_Rectangle hV.wk Slot.top

def CleanZ (V R : T) : Z :=
  allZ fun q => memZ q R ⟹ RectangleZ V q

theorem view_Clean {tV tR : T} {V R : X}
    (hV : Slot ι ρ tV V) (hR : Slot ι ρ tR R) :
    View r ι ρ (CleanZ tV tR) (Clean r V R) := by
  apply View.all; intro q
  apply View.imp (View.mem Slot.top hR.wk)
  exact view_Rectangle hV.wk Slot.top

def IdTraceZ (V R : T) : Z :=
  allZ fun q =>
    memZ q R ⟺ exZ fun x => exZ fun y => memZ x V ⋏ memZ y V ⋏ ordered q x y ⋏ memZ y x

theorem view_IdTrace {tV tR : T} {V R : X}
    (hV : Slot ι ρ tV V) (hR : Slot ι ρ tR R) :
    View r ι ρ (IdTraceZ tV tR) (IdTrace r V R) := by
  apply View.all; intro q
  apply View.iff (View.mem Slot.top hR.wk)
  apply View.ex; intro x
  apply View.ex; intro y
  apply View.both (View.mem Slot.top.wk hV.wk.wk.wk)
  apply View.both (View.mem Slot.top hV.wk.wk.wk)
  apply View.both (view_OP Slot.top.wk.wk Slot.top.wk Slot.top)
  exact View.mem Slot.top Slot.top.wk

def MemTraceZ (V f R : T) : Z :=
  allZ fun q => memZ q R ⟺ traceEntryZ q V f

theorem view_MemTrace {tV tf tR : T} {V f R : X}
    (hV : Slot ι ρ tV V) (hf : Slot ι ρ tf f)
    (hR : Slot ι ρ tR R) :
    View r ι ρ (MemTraceZ tV tf tR) (MemTrace r V f R) := by
  apply View.all; intro q
  apply View.iff (View.mem Slot.top hR.wk)
  exact view_traceEntry Slot.top hV.wk hf.wk

def FirstDiagonalZ (a R b : T) : Z :=
  memZ b a ⋏ atZ R b b ⋏ allZ fun x => memZ x b ⟹ notZ (atZ R x x)

theorem view_FirstDiagonal {ta tR tb : T} {a R b : X}
    (ha : Slot ι ρ ta a) (hR : Slot ι ρ tR R)
    (hb : Slot ι ρ tb b) :
    View r ι ρ (FirstDiagonalZ ta tR tb) (FirstDiagonal r a R b) := by
  apply View.both (View.mem hb ha)
  apply View.both (view_At hR hb hb)
  apply View.all; intro x
  apply View.imp (View.mem Slot.top hb.wk)
  apply View.neg
  exact view_At hR.wk Slot.top Slot.top

def ComposeZ (a V R B Y : T) : Z :=
  CleanZ V Y ⋏
  allZ fun i =>
    memZ i a ⟹
    allZ fun W =>
      level i W ⟹
      allZ fun q => RectangleZ W q ⟹ allZ fun s => TraceSliceZ W B s ⟹ (memZ q Y ⟺ atZ R s q)

theorem view_Compose {ta tV tR tB tY : T} {a V R B Y : X}
    (ha : Slot ι ρ ta a) (hV : Slot ι ρ tV V)
    (hR : Slot ι ρ tR R) (hB : Slot ι ρ tB B)
    (hY : Slot ι ρ tY Y) :
    View r ι ρ (ComposeZ ta tV tR tB tY) (Compose r a V R B Y) := by
  apply View.both (view_Clean hV hY)
  apply View.all; intro i
  apply View.imp (View.mem Slot.top ha.wk)
  apply View.all; intro W
  apply View.imp (view_Level Slot.top.wk Slot.top)
  apply View.all; intro q
  apply View.imp (view_Rectangle Slot.top.wk Slot.top)
  apply View.all; intro s
  apply View.imp (view_TraceSlice Slot.top.wk.wk hB.wk.wk.wk.wk Slot.top)
  apply View.iff (View.mem Slot.top.wk hY.wk.wk.wk.wk)
  exact view_At hR.wk.wk.wk.wk Slot.top Slot.top.wk

end Traces

end
end YarnI3
