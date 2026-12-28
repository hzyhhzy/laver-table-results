import F1PA.Critical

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

def Times (r : X → X → Prop) (x y z : X) :=
  (∃ d, (∃ f, (∃ o, (Succ r y d ∧ (Fn r f d ∧ (Empty r o ∧ ((∃ b, (Empty r b ∧ At r f o b)) ∧ (At r f y z ∧ (∀ i₀, (r i₀ y → (∃ j, (∃ u, (∃ v, (Succ r i₀ j ∧ (At r f i₀ u ∧ (At r f j v ∧ Sum r u x v))))))))))))))))

theorem view_Times {tx ty tz : T} {x y z : X}
    (hx : Slot i s tx x)
    (hy : Slot i s ty y)
    (hz : Slot i s tz z)
    : View r i s (LaverReflection.mulZ tx ty tz) (Times r x y z) := by
  apply View.ex
  intro d
  apply View.ex
  intro f
  apply View.ex
  intro o
  apply View.both
  · exact view_Succ hy.wk.wk.wk Slot.top.wk.wk

  · apply View.both
    · exact view_Fn Slot.top.wk Slot.top.wk.wk

    · apply View.both
      · exact view_Empty Slot.top

      · apply View.both
        · apply View.ex
          intro b
          apply View.both
          · exact view_Empty Slot.top

          · exact view_At Slot.top.wk.wk Slot.top.wk Slot.top

        · apply View.both
          · exact view_At Slot.top.wk hy.wk.wk.wk hz.wk.wk.wk

          · apply View.all
            intro i₀
            apply View.imp
            · exact View.mem Slot.top hy.wk.wk.wk.wk

            · apply View.ex
              intro j
              apply View.ex
              intro u
              apply View.ex
              intro v
              apply View.both
              · exact view_Succ Slot.top.wk.wk.wk Slot.top.wk.wk

              · apply View.both
                · exact view_At Slot.top.wk.wk.wk.wk.wk Slot.top.wk.wk.wk Slot.top.wk

                · apply View.both
                  · exact view_At Slot.top.wk.wk.wk.wk.wk Slot.top.wk.wk Slot.top

                  · exact view_Sum Slot.top.wk hx.wk.wk.wk.wk.wk.wk.wk Slot.top

def Exponent (r : X → X → Prop) (x y z : X) :=
  (∃ d, (∃ f, (∃ o, (Succ r y d ∧ (Fn r f d ∧ (Empty r o ∧ ((∃ b, ((∃ e, (Empty r e ∧ Succ r e b)) ∧ At r f o b)) ∧ (At r f y z ∧ (∀ i₀, (r i₀ y → (∃ j, (∃ u, (∃ v, (Succ r i₀ j ∧ (At r f i₀ u ∧ (At r f j v ∧ Times r u x v))))))))))))))))

theorem view_Exponent {tx ty tz : T} {x y z : X}
    (hx : Slot i s tx x)
    (hy : Slot i s ty y)
    (hz : Slot i s tz z)
    : View r i s (LaverReflection.powZ tx ty tz) (Exponent r x y z) := by
  apply View.ex
  intro d
  apply View.ex
  intro f
  apply View.ex
  intro o
  apply View.both
  · exact view_Succ hy.wk.wk.wk Slot.top.wk.wk

  · apply View.both
    · exact view_Fn Slot.top.wk Slot.top.wk.wk

    · apply View.both
      · exact view_Empty Slot.top

      · apply View.both
        · apply View.ex
          intro b
          apply View.both
          · apply View.ex
            intro e
            apply View.both
            · exact view_Empty Slot.top

            · exact view_Succ Slot.top Slot.top.wk

          · exact view_At Slot.top.wk.wk Slot.top.wk Slot.top

        · apply View.both
          · exact view_At Slot.top.wk hy.wk.wk.wk hz.wk.wk.wk

          · apply View.all
            intro i₀
            apply View.imp
            · exact View.mem Slot.top hy.wk.wk.wk.wk

            · apply View.ex
              intro j
              apply View.ex
              intro u
              apply View.ex
              intro v
              apply View.both
              · exact view_Succ Slot.top.wk.wk.wk Slot.top.wk.wk

              · apply View.both
                · exact view_At Slot.top.wk.wk.wk.wk.wk Slot.top.wk.wk.wk Slot.top.wk

                · apply View.both
                  · exact view_At Slot.top.wk.wk.wk.wk.wk Slot.top.wk.wk Slot.top

                  · exact view_Times Slot.top.wk hx.wk.wk.wk.wk.wk.wk.wk Slot.top

end
end F1PA.Sets
