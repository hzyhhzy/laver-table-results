import LTF.HUGE.Set.Interpret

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

def Sub (r : X → X → Prop) (a b : X) :=
  (∀ x, (r x a → r x b))

theorem view_Sub {ta tb : T} {a b : X}
    (ha : Slot i s ta a)
    (hb : Slot i s tb b)
    : View r i s (LaverReflection.subSet ta tb) (Sub r a b) := by
  apply View.all
  intro x
  apply View.imp
  · exact View.mem Slot.top ha.wk

  · exact View.mem Slot.top hb.wk

def Empty (r : X → X → Prop) (a : X) :=
  (∀ x, (¬ r x a))

theorem view_Empty {ta : T} {a : X}
    (ha : Slot i s ta a)
    : View r i s (LaverReflection.emptyZ ta) (Empty r a) := by
  apply View.all
  intro x
  apply View.neg
  exact View.mem Slot.top ha.wk

def Succ (r : X → X → Prop) (a b : X) :=
  (∀ x, (r x b ↔ (r x a ∨ (x = a))))

theorem view_Succ {ta tb : T} {a b : X}
    (ha : Slot i s ta a)
    (hb : Slot i s tb b)
    : View r i s (LaverReflection.succZ ta tb) (Succ r a b) := by
  apply View.all
  intro x
  apply View.iff
  · exact View.mem Slot.top hb.wk

  · apply View.either
    · exact View.mem Slot.top ha.wk

    · exact View.eq Slot.top ha.wk

def Pair (r : X → X → Prop) (p x y : X) :=
  (∀ z, (r z p ↔ ((z = x) ∨ (z = y))))

theorem view_Pair {tp tx ty : T} {p x y : X}
    (hp : Slot i s tp p)
    (hx : Slot i s tx x)
    (hy : Slot i s ty y)
    : View r i s (LaverReflection.pairZ tp tx ty) (Pair r p x y) := by
  apply View.all
  intro z
  apply View.iff
  · exact View.mem Slot.top hp.wk

  · apply View.either
    · exact View.eq Slot.top hx.wk

    · exact View.eq Slot.top hy.wk

def OP (r : X → X → Prop) (p x y : X) :=
  (∃ u, (∃ v, (Pair r u x x ∧ (Pair r v x y ∧ Pair r p u v))))

theorem view_OP {tp tx ty : T} {p x y : X}
    (hp : Slot i s tp p)
    (hx : Slot i s tx x)
    (hy : Slot i s ty y)
    : View r i s (LaverReflection.ordered tp tx ty) (OP r p x y) := by
  apply View.ex
  intro u
  apply View.ex
  intro v
  apply View.both
  · exact view_Pair Slot.top.wk hx.wk.wk hx.wk.wk

  · apply View.both
    · exact view_Pair Slot.top hx.wk.wk hy.wk.wk

    · exact view_Pair hp.wk.wk Slot.top.wk Slot.top

def At (r : X → X → Prop) (f x y : X) :=
  (∃ p, (r p f ∧ OP r p x y))

theorem view_At {tf tx ty : T} {f x y : X}
    (hf : Slot i s tf f)
    (hx : Slot i s tx x)
    (hy : Slot i s ty y)
    : View r i s (LaverReflection.atZ tf tx ty) (At r f x y) := by
  apply View.ex
  intro p
  apply View.both
  · exact View.mem Slot.top hf.wk

  · exact view_OP Slot.top hx.wk hy.wk

def Fn (r : X → X → Prop) (f d : X) :=
  ((∀ p, (r p f → (∃ x, (r x d ∧ (∃ y, OP r p x y))))) ∧ (∀ x, (r x d → (∃ y, (At r f x y ∧ (∀ z, (At r f x z → (y = z))))))))

theorem view_Fn {tf td : T} {f d : X}
    (hf : Slot i s tf f)
    (hd : Slot i s td d)
    : View r i s (LaverReflection.functionOn tf td) (Fn r f d) := by
  apply View.both
  · apply View.all
    intro p
    apply View.imp
    · exact View.mem Slot.top hf.wk

    · apply View.ex
      intro x
      apply View.both
      · exact View.mem Slot.top hd.wk.wk

      · apply View.ex
        intro y
        exact view_OP Slot.top.wk.wk Slot.top.wk Slot.top

  · apply View.all
    intro x
    apply View.imp
    · exact View.mem Slot.top hd.wk

    · apply View.ex
      intro y
      apply View.both
      · exact view_At hf.wk.wk Slot.top.wk Slot.top

      · apply View.all
        intro z
        apply View.imp
        · exact view_At hf.wk.wk.wk Slot.top.wk.wk Slot.top

        · exact View.eq Slot.top.wk Slot.top

def Maps (r : X → X → Prop) (f d u : X) :=
  (Fn r f d ∧ (∀ x, (∀ y, (At r f x y → r y u))))

theorem view_Maps {tf td tu : T} {f d u : X}
    (hf : Slot i s tf f)
    (hd : Slot i s td d)
    (hu : Slot i s tu u)
    : View r i s (LaverReflection.maps tf td tu) (Maps r f d u) := by
  apply View.both
  · exact view_Fn hf hd

  · apply View.all
    intro x
    apply View.all
    intro y
    apply View.imp
    · exact view_At hf.wk.wk Slot.top.wk Slot.top

    · exact View.mem Slot.top hu.wk.wk

def Ind (r : X → X → Prop) (a : X) :=
  ((∃ x, (r x a ∧ Empty r x)) ∧ (∀ x, (r x a → (∃ y, (r y a ∧ Succ r x y)))))

theorem view_Ind {ta : T} {a : X}
    (ha : Slot i s ta a)
    : View r i s (LaverReflection.inductiveSet ta) (Ind r a) := by
  apply View.both
  · apply View.ex
    intro x
    apply View.both
    · exact View.mem Slot.top ha.wk

    · exact view_Empty Slot.top

  · apply View.all
    intro x
    apply View.imp
    · exact View.mem Slot.top ha.wk

    · apply View.ex
      intro y
      apply View.both
      · exact View.mem Slot.top ha.wk.wk

      · exact view_Succ Slot.top.wk Slot.top

def NatSet (r : X → X → Prop) (x : X) :=
  (∀ a, (Ind r a → r x a))

theorem view_NatSet {tx : T} {x : X}
    (hx : Slot i s tx x)
    : View r i s (LaverReflection.natZ tx) (NatSet r x) := by
  apply View.all
  intro a
  apply View.imp
  · exact view_Ind Slot.top

  · exact View.mem hx.wk Slot.top

def Omega (r : X → X → Prop) (w : X) :=
  (∀ x, (r x w ↔ NatSet r x))

theorem view_Omega {tw : T} {w : X}
    (hw : Slot i s tw w)
    : View r i s (LaverReflection.omegaZ tw) (Omega r w) := by
  apply View.all
  intro x
  apply View.iff
  · exact View.mem Slot.top hw.wk

  · exact view_NatSet Slot.top

def Sum (r : X → X → Prop) (x y z : X) :=
  (∃ d, (∃ f, (∃ o, (Succ r y d ∧ (Fn r f d ∧ (Empty r o ∧ ((∃ b, ((x = b) ∧ At r f o b)) ∧ (At r f y z ∧ (∀ i₀, (r i₀ y → (∃ j, (∃ u, (∃ v, (Succ r i₀ j ∧ (At r f i₀ u ∧ (At r f j v ∧ Succ r u v))))))))))))))))

theorem view_Sum {tx ty tz : T} {x y z : X}
    (hx : Slot i s tx x)
    (hy : Slot i s ty y)
    (hz : Slot i s tz z)
    : View r i s (LaverReflection.addZ tx ty tz) (Sum r x y z) := by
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
          · exact View.eq hx.wk.wk.wk.wk Slot.top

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

                  · exact view_Succ Slot.top.wk Slot.top

def Trans (r : X → X → Prop) (a : X) :=
  (∀ b, (r b a → Sub r b a))

theorem view_Trans {ta : T} {a : X}
    (ha : Slot i s ta a)
    : View r i s (LaverReflection.transZ ta) (Trans r a) := by
  apply View.all
  intro b
  apply View.imp
  · exact View.mem Slot.top ha.wk

  · exact view_Sub Slot.top ha.wk

def Ordinal (r : X → X → Prop) (a : X) :=
  (Trans r a ∧ ((∀ b, (r b a → Trans r b)) ∧ (∀ x, (r x a → (∀ y, (r y a → (r x y ∨ ((x = y) ∨ r y x))))))))

theorem view_Ordinal {ta : T} {a : X}
    (ha : Slot i s ta a)
    : View r i s (LaverReflection.ordinal ta) (Ordinal r a) := by
  apply View.both
  · exact view_Trans ha

  · apply View.both
    · apply View.all
      intro b
      apply View.imp
      · exact View.mem Slot.top ha.wk

      · exact view_Trans Slot.top

    · apply View.all
      intro x
      apply View.imp
      · exact View.mem Slot.top ha.wk

      · apply View.all
        intro y
        apply View.imp
        · exact View.mem Slot.top ha.wk.wk

        · apply View.either
          · exact View.mem Slot.top.wk Slot.top

          · apply View.either
            · exact View.eq Slot.top.wk Slot.top

            · exact View.mem Slot.top Slot.top.wk

def Limit (r : X → X → Prop) (a : X) :=
  (Ordinal r a ∧ ((¬ Empty r a) ∧ (∀ j, (r j a → (∃ k, (r k a ∧ r j k))))))

theorem view_Limit {ta : T} {a : X}
    (ha : Slot i s ta a)
    : View r i s (LaverReflection.limitZ ta) (Limit r a) := by
  apply View.both
  · exact view_Ordinal ha

  · apply View.both
    · apply View.neg
      exact view_Empty ha

    · apply View.all
      intro j
      apply View.imp
      · exact View.mem Slot.top ha.wk

      · apply View.ex
        intro k
        apply View.both
        · exact View.mem Slot.top ha.wk.wk

        · exact View.mem Slot.top.wk Slot.top

def Level (r : X → X → Prop) (l v : X) :=
  (∃ d, (∃ f, (Succ r l d ∧ (Fn r f d ∧ (At r f l v ∧ (∀ j, (∀ a, (At r f j a → (∀ x, (r x a ↔ (∃ k, (r k j ∧ (∃ b, (At r f k b ∧ Sub r x b))))))))))))))

theorem view_Level {tl tv : T} {l v : X}
    (hl : Slot i s tl l)
    (hv : Slot i s tv v)
    : View r i s (LaverReflection.level tl tv) (Level r l v) := by
  apply View.ex
  intro d
  apply View.ex
  intro f
  apply View.both
  · exact view_Succ hl.wk.wk Slot.top.wk

  · apply View.both
    · exact view_Fn Slot.top Slot.top.wk

    · apply View.both
      · exact view_At Slot.top hl.wk.wk hv.wk.wk

      · apply View.all
        intro j
        apply View.all
        intro a
        apply View.imp
        · exact view_At Slot.top.wk.wk Slot.top.wk Slot.top

        · apply View.all
          intro x
          apply View.iff
          · exact View.mem Slot.top Slot.top.wk

          · apply View.ex
            intro k
            apply View.both
            · exact View.mem Slot.top Slot.top.wk.wk.wk

            · apply View.ex
              intro b
              apply View.both
              · exact view_At Slot.top.wk.wk.wk.wk.wk Slot.top.wk Slot.top

              · exact view_Sub Slot.top.wk.wk Slot.top

end
end F1PA.Sets
