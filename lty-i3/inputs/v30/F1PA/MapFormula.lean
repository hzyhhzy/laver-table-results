import F1PA.RelativeMap
/-! Literal pure set formulas for the relevant instances of reflection. -/
namespace F1PA.Sets
open LTF.HUGE.Standard (PureZF)
open LTF.HUGE.Standard.Template
open LTF.B.Fm (setAt)
open LaverReflection (T Z N allZ exZ eqZ atZ memZ)
open LTF.A.Model (Ops IsPA num S le lt le_refl lt_succ_self)
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000
variable {X M I : Type} {r : X → X → Prop} {w v l k p g f u x y z a b c e j : X}
variable {Γ : (I → X) → Prop} {P Q : I → Prop}
variable [Ops M]
variable {θ δ η U V W R G H Y d q o s t : X}
variable {a' b' c' f' g' : X}
variable {B D F J K : X}
variable {A : Presentation r w M}
variable {α β γ δ' ρ σ τ φ χ ψ ζ ξ μ ν ι π : InSet r V}

open LaverReflection (joinZ andS orS impS iffS notZ limitZ level elementary onSet inSet)
local infixr:40 " ⋏ " => joinZ andS
local infixr:35 " ⋎ " => joinZ orS
local infixr:30 " ⟹ " => joinZ impS

def cutsZ (a f : T) : Z :=
  onSet a fun x => allZ fun y => atZ f x y ⟹ memZ x y ⟹
    allZ fun d => (memZ d a ⋎ eqZ d a) ⟹ memZ x d ⟹
      exZ fun b => exZ fun c => memZ b d ⋏ atZ f b c ⋏ notZ (memZ c d)

def memTraceZ (D J s : T) : Z :=
  allZ fun q => joinZ iffS (memZ q s) (traceEntryZ q D J)

def smallMapZ (d D b B J s : T) : Z :=
  limitZ b ⋏ level b B ⋏ elementary J D B ⋏ cutsZ d J ⋏ memTraceZ D J s

def smallExistsZ (d D s : T) : Z :=
  exZ fun b => exZ fun B => exZ fun J => smallMapZ d D b B J s

variable {i : T} {env : Nat → X} {td tD tb tB tJ ts : T}

theorem view_cuts (a : Slot i env td d) (f : Slot i env tJ J) :
    View r i env (cutsZ td tJ) (Cuts r d J) := by
  apply View.all; intro x
  apply View.imp (View.mem Slot.top a.wk)
  apply View.all; intro y
  apply View.imp (view_At f.wk.wk Slot.top.wk Slot.top)
  apply View.imp (View.mem Slot.top.wk Slot.top)
  apply View.all; intro z
  apply View.imp ((View.mem Slot.top a.wk.wk.wk).either (View.eq Slot.top a.wk.wk.wk))
  apply View.imp (View.mem Slot.top.wk.wk Slot.top)
  apply View.ex; intro b
  apply View.ex; intro c
  apply View.both (View.mem Slot.top.wk Slot.top.wk.wk)
  apply View.both (view_At f.wk.wk.wk.wk.wk Slot.top.wk Slot.top)
  exact (View.mem Slot.top Slot.top.wk.wk).neg

theorem view_memTrace (v : Slot i env tD D) (f : Slot i env tJ J) (q : Slot i env ts s) :
    View r i env (memTraceZ tD tJ ts) (MemTrace r D J s) := by
  apply View.all; intro x
  exact (View.mem Slot.top q.wk).iff (view_traceEntry Slot.top v.wk f.wk)

theorem view_smallMap (a : Slot i env td d) (v : Slot i env tD D)
    (c : Slot i env tb b) (w : Slot i env tB B) (f : Slot i env tJ J) (q : Slot i env ts s) :
    View r i env (smallMapZ td tD tb tB tJ ts) (SmallMap r d D b B J s) := by
  apply View.both (view_Limit c)
  apply View.both (view_Level c w)
  apply View.both (view_Elem f v w)
  exact (view_cuts a f).both (view_memTrace v f q)

theorem view_smallExists (a : Slot i env td d) (v : Slot i env tD D) (q : Slot i env ts s) :
    View r i env (smallExistsZ td tD ts) (SmallExists r d D s) := by
  apply View.ex; intro b
  apply View.ex; intro W
  apply View.ex; intro f
  exact view_smallMap a.wk.wk.wk v.wk.wk.wk Slot.top.wk.wk Slot.top.wk Slot.top q.wk.wk.wk

def sixVars {Y : Type} (a b c d e f : Y) : Nat → Y
  | 0 => a
  | 1 => b
  | 2 => c
  | 3 => d
  | 4 => e
  | _ => f

theorem small_view (a v c w f q : X) :
    View r (N 6) (sixVars a v c w f q)
      (smallMapZ (N 0) (N 1) (N 2) (N 3) (N 4) (N 5)) (SmallMap r a v c w f q) :=
  view_smallMap ⟨by decide,rfl⟩ ⟨by decide,rfl⟩ ⟨by decide,rfl⟩
    ⟨by decide,rfl⟩ ⟨by decide,rfl⟩ ⟨by decide,rfl⟩

theorem small_ex_view (a v q : X) :
    View r (N 3) (Presentation.three a v q)
      (smallExistsZ (N 0) (N 1) (N 2)) (SmallExists r a v q) :=
  view_smallExists ⟨by decide,rfl⟩ ⟨by decide,rfl⟩ ⟨by decide,rfl⟩

end
end F1PA.Sets
