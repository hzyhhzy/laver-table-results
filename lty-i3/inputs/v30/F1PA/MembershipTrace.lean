import F1PA.Sublevels

/-! The membership trace is a binary relation, not a function graph.
Both coordinates are restricted to the lower rank. No condition is
imposed on the rank of f(x) itself. -/
namespace F1PA.Sets
open LTF.HUGE.Standard (PureZF)
open LTF.HUGE.Standard.Template
open LTF.B.Fm (setAt)
open LTF.A.Model (Ops IsPA num S le lt)
noncomputable section
set_option maxHeartbeats 900000
set_option maxRecDepth 4500
variable {X M : Type} [Ops M] {r : X → X → Prop} {w v l k p g f u x y z a b c e j : X}
variable {n i h : Nat} {s t : Nat → X}
open LTF.A.Model (num_lt num_inj zero_le le_of_not_lt not_lt_of_le lt_succ lt_succ_self
  lt_of_le_of_lt le_refl lt_irrefl lt_of_lt_of_le le_of_lt le_trans lt_trans)
open LaverReflection (T Z N exZ allZ inSet onSet joinZ andS impS notZ memZ eqZ atZ succZ)
local infixr:40 " ∧ₛ " => joinZ andS
local infixr:30 " →ₛ " => joinZ impS

variable {U V W R T' d q t : X}

def TraceEntry (r : X → X → Prop) (q U f : X) :=
  ∃ x, r x U ∧ ∃ y, r y U ∧ OP r q x y ∧ ∃ z, At r f x z ∧ r y z
def MemTrace (r : X → X → Prop) (U f R : X) := ∀ q, r q R ↔ TraceEntry r q U f

def traceEntryZ (q U f : T) : Z :=
  inSet U fun x => inSet U fun y => LaverReflection.ordered q x y ∧ₛ
    exZ fun z => atZ f x z ∧ₛ memZ y z

theorem view_traceEntry {i : T} {tq tu tf : T}
    (hq : Slot i s tq q) (hu : Slot i s tu U) (hf : Slot i s tf f) :
    View r i s (traceEntryZ tq tu tf) (TraceEntry r q U f) := by
  apply View.ex; intro x
  apply View.both (View.mem Slot.top hu.wk)
  apply View.ex; intro y
  apply View.both (View.mem Slot.top hu.wk.wk)
  apply View.both (view_OP hq.wk.wk Slot.top.wk Slot.top)
  apply View.ex; intro z
  exact (view_At hf.wk.wk.wk Slot.top.wk.wk Slot.top).both (View.mem Slot.top.wk Slot.top)

theorem trace_exists (Zf : PureZF r) (U f : X) : ∃ R, MemTrace r U f R := by
  obtain ⟨B,hB⟩ := pair_space Zf U
  obtain ⟨R,Q⟩ := cut Zf B (i:=N 3) (s:=setAt (fun _ => U) 2 f)
    (P:=fun q => TraceEntry r q U f) (φ:=traceEntryZ (N 0) (N 1) (N 2))
    (fun q => view_traceEntry ⟨by decide,rfl⟩ ⟨by decide,rfl⟩ ⟨by decide,rfl⟩)
  refine ⟨R,fun q => (Q q).trans ⟨And.right,fun e => ⟨?_,e⟩⟩⟩
  obtain ⟨x,xu,y,yu,op,_⟩ := e
  exact hB _ _ _ xu yu op

namespace MemTrace
variable (H : MemTrace r U f R)
include H

theorem unique (Zf : PureZF r) (G : MemTrace r U f T') : R = T' :=
  ext Zf fun q => (H q).trans (G q).symm

theorem read (Zf : PureZF r) (x y : X) :
    At r R x y ↔ r x U ∧ r y U ∧ ∃ z, At r f x z ∧ r y z := by
  constructor
  · rintro ⟨q,qR,op⟩
    obtain ⟨a,aU,b,bU,ab,d⟩ := (H _).mp qR
    obtain ⟨rfl,rfl⟩ := op.inj ab
    exact ⟨aU,bU,d⟩
  · rintro ⟨xU,yU,d⟩
    obtain ⟨q,op⟩ := ordered Zf x y
    exact ⟨q,(H _).mpr ⟨x,xU,y,yU,op,d⟩,op⟩

theorem at_value (Zf : PureZF r) (F : Fn r f V) (xU : r x U) (yU : r y U)
    (q : At r f x z) : At r R x y ↔ r y z := by
  rw [H.read Zf]
  constructor
  · rintro ⟨_,_,t,xt,yt⟩; exact F.unique xt q ▸ yt
  · exact fun yz => ⟨xU,yU,z,q,yz⟩

theorem same (G : Restricted r f V g) (F : Fn r f W) (sub : Sub r U V) :
    MemTrace r U g R := by
  intro q
  rw [H q]
  constructor
  · rintro ⟨x,m,y,n,op,z,q,t⟩
    exact ⟨x,m,y,n,op,z,(G.at_iff F (sub _ m)).mpr q,t⟩
  · rintro ⟨x,m,y,n,op,z,q,t⟩
    exact ⟨x,m,y,n,op,z,G.2 _ _ q,t⟩

theorem restrict (G : MemTrace r V f T') (sub : Sub r U V) (q : X) :
    r q R ↔ r q T' ∧ ∃ x, r x U ∧ ∃ y, r y U ∧ OP r q x y := by
  rw [H q,G q]
  constructor
  · rintro ⟨x,xu,y,yu,op,e⟩
    exact ⟨⟨x,sub _ xu,y,sub _ yu,op,e⟩,x,xu,y,yu,op⟩
  · rintro ⟨⟨x,_,y,_,op,e⟩,a,au,b,bu,ab⟩
    obtain ⟨rfl,rfl⟩ := op.inj ab
    exact ⟨x,au,y,bu,op,e⟩

end MemTrace

def FirstDiagonal (r : X → X → Prop) (θ R a : X) : Prop :=
  r a θ ∧ At r R a a ∧ ∀ x, r x a → ¬ At r R x x

theorem FirstDiagonal.unique (ord : Ordinal r l) (θl : r t l)
    (h : FirstDiagonal r t R a) (g : FirstDiagonal r t R b) : a = b := by
  rcases ord.2.2 _ (ord.1 _ θl _ h.1) _ (ord.1 _ θl _ g.1) with e|e|e
  · exact (g.2.2 _ e h.2.1).elim
  · exact e
  exact (h.2.2 _ e g.2.1).elim

end
end F1PA.Sets

