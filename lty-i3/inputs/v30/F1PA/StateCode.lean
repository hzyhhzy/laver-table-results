import F1PA.SerialPA

/-! Literal interpretation of the set-theoretic templates. In every lemma,
the displayed semantic proposition is checked against the actual code at
the supplied level and assignment, including rebinding and freshness. -/
namespace F1PA.Sets
open LTF.HUGE.Standard.Template
open LaverReflection (T Z N)
noncomputable section
variable {X : Type} {r : X → X → Prop} {i : T} {s : Nat → X}
set_option maxRecDepth 4096
set_option maxHeartbeats 800000


open LaverReflection (exZ inSet joinZ andS memZ atZ)
def stateZ (t x w g d k m : T) : Z :=
  joinZ andS (inSet w fun b => joinZ andS (atZ g b x) (atZ d t b))
    (exZ fun c => joinZ andS (boundAt k t m c) (memZ x c))

def nodeZ (a w g d k m : T) : Z :=
  inSet w fun t => exZ fun x => joinZ andS (LaverReflection.ordered a t x)
    (stateZ t x w g d k m)

def State (r : X → X → Prop) (t x w g d k m : X) :=
  ((∃ b, (r b w ∧ (At r g b x ∧ At r d t b))) ∧ (∃ c, (Bound r k t m c ∧ r x c)))

theorem view_State {tt tx tw tg td tk tm : T} {t x w g d k m : X}
    (ht : Slot i s tt t)
    (hx : Slot i s tx x)
    (hw : Slot i s tw w)
    (hg : Slot i s tg g)
    (hd : Slot i s td d)
    (hk : Slot i s tk k)
    (hm : Slot i s tm m)
    : View r i s (stateZ tt tx tw tg td tk tm) (State r t x w g d k m) := by
  apply View.both
  · apply View.ex
    intro b
    apply View.both
    · exact View.mem Slot.top hw.wk

    · apply View.both
      · exact view_At hg.wk Slot.top hx.wk

      · exact view_At hd.wk ht.wk Slot.top

  · apply View.ex
    intro c
    apply View.both
    · exact view_Bound hk.wk ht.wk hm.wk Slot.top

    · exact View.mem hx.wk Slot.top

def Node (r : X → X → Prop) (a w g d k m : X) :=
  (∃ t, (r t w ∧ (∃ x, (OP r a t x ∧ State r t x w g d k m))))

theorem view_Node {ta tw tg td tk tm : T} {a w g d k m : X}
    (ha : Slot i s ta a)
    (hw : Slot i s tw w)
    (hg : Slot i s tg g)
    (hd : Slot i s td d)
    (hk : Slot i s tk k)
    (hm : Slot i s tm m)
    : View r i s (nodeZ ta tw tg td tk tm) (Node r a w g d k m) := by
  apply View.ex
  intro t
  apply View.both
  · exact View.mem Slot.top hw.wk

  · apply View.ex
    intro x
    apply View.both
    · exact view_OP ha.wk.wk Slot.top.wk Slot.top

    · exact view_State Slot.top.wk Slot.top hw.wk.wk hg.wk.wk hd.wk.wk hk.wk.wk hm.wk.wk

end
end F1PA.Sets
