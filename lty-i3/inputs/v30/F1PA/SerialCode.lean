import F1PA.MachinePA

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


open LaverReflection (allZ exZ ex₂ ex₃ onSet inSet joinZ andS impS notZ memZ emptyZ succZ
  transZ atZ ordered natZ)
open LTF.HUGE.Standard (PureZF)
open LTF.B.Fm (setAt)
local infix:50 " ∈ₛ " => memZ
local infixr:40 " ∧ₛ " => joinZ andS
local infixr:30 " →ₛ " => joinZ impS

/-- A relation on stages and ordinal states. It may have many values
per stage. Each state admits a successor below a transitive image. -/
def serialZ (m w k p d : T) : Z :=
  (ex₂ fun o x => emptyZ o ∧ₛ atZ d o x) ∧ₛ
  (onSet w fun t => allZ fun x => atZ d t x →ₛ
    (ex₃ fun u y f => ex₂ fun b z => succZ t u ∧ₛ atZ p t f ∧ₛ boundAt k t m b ∧ₛ
      x ∈ₛ b ∧ₛ atZ f x z ∧ₛ transZ z ∧ₛ atZ d u y ∧ₛ y ∈ₛ z))

def noSerialZ (m : T) : Z :=
  natZ m ∧ₛ notZ (emptyZ m) ∧ₛ
    (ex₃ fun w l v => ex₃ fun j k p =>
      core w l v j k p ∧ₛ notZ (exZ fun d => serialZ m w k p d))

def leastZ (d t x : T) : Z := atZ d t x ∧ₛ (onSet x fun y => notZ (atZ d t y))

def selectZ (a d w : T) : Z := inSet w fun t => exZ fun x =>
  LaverReflection.ordered a t x ∧ₛ leastZ d t x

def occupiedZ (t d : T) : Z := exZ fun x => atZ d t x
def Serial (r : X → X → Prop) (m w k p d : X) :=
  ((∃ o, (∃ x, (Empty r o ∧ At r d o x))) ∧ (∀ t, (r t w → (∀ x, (At r d t x → (∃ u, (∃ y, (∃ f, (∃ b, (∃ z, (Succ r t u ∧ (At r p t f ∧ (Bound r k t m b ∧ (r x b ∧ (At r f x z ∧ (Trans r z ∧ (At r d u y ∧ r y z)))))))))))))))))

theorem view_Serial {tm tw tk tp td : T} {m w k p d : X}
    (hm : Slot i s tm m)
    (hw : Slot i s tw w)
    (hk : Slot i s tk k)
    (hp : Slot i s tp p)
    (hd : Slot i s td d)
    : View r i s (serialZ tm tw tk tp td) (Serial r m w k p d) := by
  apply View.both
  · apply View.ex
    intro o
    apply View.ex
    intro x
    apply View.both
    · exact view_Empty Slot.top.wk

    · exact view_At hd.wk.wk Slot.top.wk Slot.top

  · apply View.all
    intro t
    apply View.imp
    · exact View.mem Slot.top hw.wk

    · apply View.all
      intro x
      apply View.imp
      · exact view_At hd.wk.wk Slot.top.wk Slot.top

      · apply View.ex
        intro u
        apply View.ex
        intro y
        apply View.ex
        intro f
        apply View.ex
        intro b
        apply View.ex
        intro z
        apply View.both
        · exact view_Succ Slot.top.wk.wk.wk.wk.wk.wk Slot.top.wk.wk.wk.wk

        · apply View.both
          · exact view_At hp.wk.wk.wk.wk.wk.wk.wk Slot.top.wk.wk.wk.wk.wk.wk Slot.top.wk.wk

          · apply View.both
            · exact view_Bound hk.wk.wk.wk.wk.wk.wk.wk Slot.top.wk.wk.wk.wk.wk.wk hm.wk.wk.wk.wk.wk.wk.wk Slot.top.wk

            · apply View.both
              · exact View.mem Slot.top.wk.wk.wk.wk.wk Slot.top.wk

              · apply View.both
                · exact view_At Slot.top.wk.wk Slot.top.wk.wk.wk.wk.wk Slot.top

                · apply View.both
                  · exact view_Trans Slot.top

                  · apply View.both
                    · exact view_At hd.wk.wk.wk.wk.wk.wk.wk Slot.top.wk.wk.wk.wk Slot.top.wk.wk.wk

                    · exact View.mem Slot.top.wk.wk.wk Slot.top

def NoSerial (r : X → X → Prop) (m : X) :=
  (NatSet r m ∧ ((¬ Empty r m) ∧ (∃ w, (∃ l, (∃ v, (∃ j, (∃ k, (∃ p, (Core r w l v j k p ∧ (¬ (∃ d, Serial r m w k p d)))))))))))

theorem view_NoSerial {tm : T} {m : X}
    (hm : Slot i s tm m)
    : View r i s (noSerialZ tm) (NoSerial r m) := by
  apply View.both
  · exact view_NatSet hm

  · apply View.both
    · apply View.neg
      exact view_Empty hm

    · apply View.ex
      intro w
      apply View.ex
      intro l
      apply View.ex
      intro v
      apply View.ex
      intro j
      apply View.ex
      intro k
      apply View.ex
      intro p
      apply View.both
      · exact view_Core Slot.top.wk.wk.wk.wk.wk Slot.top.wk.wk.wk.wk Slot.top.wk.wk.wk Slot.top.wk.wk Slot.top.wk Slot.top

      · apply View.neg
        apply View.ex
        intro d
        exact view_Serial hm.wk.wk.wk.wk.wk.wk.wk Slot.top.wk.wk.wk.wk.wk.wk Slot.top.wk.wk Slot.top.wk Slot.top

def Least (r : X → X → Prop) (d t x : X) :=
  (At r d t x ∧ (∀ y, (r y x → (¬ At r d t y))))

theorem view_Least {td tt tx : T} {d t x : X}
    (hd : Slot i s td d)
    (ht : Slot i s tt t)
    (hx : Slot i s tx x)
    : View r i s (leastZ td tt tx) (Least r d t x) := by
  apply View.both
  · exact view_At hd ht hx

  · apply View.all
    intro y
    apply View.imp
    · exact View.mem Slot.top hx.wk

    · apply View.neg
      exact view_At hd.wk ht.wk Slot.top

def Select (r : X → X → Prop) (a d w : X) :=
  (∃ t, (r t w ∧ (∃ x, (OP r a t x ∧ Least r d t x))))

theorem view_Select {ta td tw : T} {a d w : X}
    (ha : Slot i s ta a)
    (hd : Slot i s td d)
    (hw : Slot i s tw w)
    : View r i s (selectZ ta td tw) (Select r a d w) := by
  apply View.ex
  intro t
  apply View.both
  · exact View.mem Slot.top hw.wk

  · apply View.ex
    intro x
    apply View.both
    · exact view_OP ha.wk.wk Slot.top.wk Slot.top

    · exact view_Least hd.wk.wk Slot.top.wk Slot.top

def Occupied (r : X → X → Prop) (t d : X) :=
  (∃ x, At r d t x)

theorem view_Occupied {tt td : T} {t d : X}
    (ht : Slot i s tt t)
    (hd : Slot i s td d)
    : View r i s (occupiedZ tt td) (Occupied r t d) := by
  apply View.ex
  intro x
  exact view_At hd.wk ht.wk Slot.top

end
end F1PA.Sets
