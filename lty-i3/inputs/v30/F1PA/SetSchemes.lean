import F1PA.SetTruth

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

def Restricted (r : X → X → Prop) (g d f : X) :=
  (Fn r f d ∧ (∀ x, (∀ y, (At r f x y → At r g x y))))

theorem view_Restricted {tg td tf : T} {g d f : X}
    (hg : Slot i s tg g)
    (hd : Slot i s td d)
    (hf : Slot i s tf f)
    : View r i s (restricted tg td tf) (Restricted r g d f) := by
  apply View.both
  · exact view_Fn hf hd

  · apply View.all
    intro x
    apply View.all
    intro y
    apply View.imp
    · exact view_At hf.wk.wk Slot.top.wk Slot.top

    · exact view_At hg.wk.wk Slot.top.wk Slot.top

def Applied (r : X → X → Prop) (l j g h : X) :=
  (∀ p, (r p h ↔ (∃ a, (r a l ∧ (∃ d, (∃ f, (∃ u, (Level r a d ∧ (Restricted r g d f ∧ (At r j f u ∧ r p u))))))))))

theorem view_Applied {tl tj tg th : T} {l j g h : X}
    (hl : Slot i s tl l)
    (hj : Slot i s tj j)
    (hg : Slot i s tg g)
    (hh : Slot i s th h)
    : View r i s (applied tl tj tg th) (Applied r l j g h) := by
  apply View.all
  intro p
  apply View.iff
  · exact View.mem Slot.top hh.wk

  · apply View.ex
    intro a
    apply View.both
    · exact View.mem Slot.top hl.wk.wk

    · apply View.ex
      intro d
      apply View.ex
      intro f
      apply View.ex
      intro u
      apply View.both
      · exact view_Level Slot.top.wk.wk.wk Slot.top.wk.wk

      · apply View.both
        · exact view_Restricted hg.wk.wk.wk.wk.wk Slot.top.wk.wk Slot.top.wk

        · apply View.both
          · exact view_At hj.wk.wk.wk.wk.wk Slot.top.wk Slot.top

          · exact View.mem Slot.top.wk.wk.wk.wk Slot.top

def Orbit (r : X → X → Prop) (w l j k : X) :=
  (Maps r k w l ∧ ((∃ o, (∃ a, (Empty r o ∧ (At r k o a ∧ (Ordinal r a ∧ ((¬ At r j a a) ∧ (∀ b, (r b a → At r j b b)))))))) ∧ ((∀ t, (r t w → (∃ u, (∃ x, (∃ y, (Succ r t u ∧ (At r k t x ∧ (At r k u y ∧ At r j x y)))))))) ∧ (∀ a, (r a l → (∃ n, (r n w ∧ (∃ b, (At r k n b ∧ r a b)))))))))

theorem view_Orbit {tw tl tj tk : T} {w l j k : X}
    (hw : Slot i s tw w)
    (hl : Slot i s tl l)
    (hj : Slot i s tj j)
    (hk : Slot i s tk k)
    : View r i s (orbit tw tl tj tk) (Orbit r w l j k) := by
  apply View.both
  · exact view_Maps hk hw hl

  · apply View.both
    · apply View.ex
      intro o
      apply View.ex
      intro a
      apply View.both
      · exact view_Empty Slot.top.wk

      · apply View.both
        · exact view_At hk.wk.wk Slot.top.wk Slot.top

        · apply View.both
          · exact view_Ordinal Slot.top

          · apply View.both
            · apply View.neg
              exact view_At hj.wk.wk Slot.top Slot.top

            · apply View.all
              intro b
              apply View.imp
              · exact View.mem Slot.top Slot.top.wk

              · exact view_At hj.wk.wk.wk Slot.top Slot.top

    · apply View.both
      · apply View.all
        intro t
        apply View.imp
        · exact View.mem Slot.top hw.wk

        · apply View.ex
          intro u
          apply View.ex
          intro x
          apply View.ex
          intro y
          apply View.both
          · exact view_Succ Slot.top.wk.wk.wk Slot.top.wk.wk

          · apply View.both
            · exact view_At hk.wk.wk.wk.wk Slot.top.wk.wk.wk Slot.top.wk

            · apply View.both
              · exact view_At hk.wk.wk.wk.wk Slot.top.wk.wk Slot.top

              · exact view_At hj.wk.wk.wk.wk Slot.top.wk Slot.top

      · apply View.all
        intro a
        apply View.imp
        · exact View.mem Slot.top hl.wk

        · apply View.ex
          intro n
          apply View.both
          · exact View.mem Slot.top hw.wk.wk

          · apply View.ex
            intro b
            apply View.both
            · exact view_At hk.wk.wk.wk Slot.top.wk Slot.top

            · exact View.mem Slot.top.wk.wk Slot.top

def Powers (r : X → X → Prop) (w l v j p : X) :=
  (Fn r p w ∧ ((∃ o, (Empty r o ∧ At r p o j)) ∧ (∀ t, (r t w → (∃ u, (∃ f, (∃ g, (Succ r t u ∧ (At r p t f ∧ (At r p u g ∧ (Elem r f v v ∧ Applied r l j f g)))))))))))

theorem view_Powers {tw tl tv tj tp : T} {w l v j p : X}
    (hw : Slot i s tw w)
    (hl : Slot i s tl l)
    (hv : Slot i s tv v)
    (hj : Slot i s tj j)
    (hp : Slot i s tp p)
    : View r i s (powers tw tl tv tj tp) (Powers r w l v j p) := by
  apply View.both
  · exact view_Fn hp hw

  · apply View.both
    · apply View.ex
      intro o
      apply View.both
      · exact view_Empty Slot.top

      · exact view_At hp.wk Slot.top hj.wk

    · apply View.all
      intro t
      apply View.imp
      · exact View.mem Slot.top hw.wk

      · apply View.ex
        intro u
        apply View.ex
        intro f
        apply View.ex
        intro g
        apply View.both
        · exact view_Succ Slot.top.wk.wk.wk Slot.top.wk.wk

        · apply View.both
          · exact view_At hp.wk.wk.wk.wk Slot.top.wk.wk.wk Slot.top.wk

          · apply View.both
            · exact view_At hp.wk.wk.wk.wk Slot.top.wk.wk Slot.top

            · apply View.both
              · exact view_Elem Slot.top.wk hv.wk.wk.wk.wk hv.wk.wk.wk.wk

              · exact view_Applied hl.wk.wk.wk.wk hj.wk.wk.wk.wk Slot.top.wk Slot.top

def Core (r : X → X → Prop) (w l v j k p : X) :=
  (Omega r w ∧ (Limit r l ∧ (r w l ∧ (Level r l v ∧ (Elem r j v v ∧ (Orbit r w l j k ∧ Powers r w l v j p))))))

theorem view_Core {tw tl tv tj tk tp : T} {w l v j k p : X}
    (hw : Slot i s tw w)
    (hl : Slot i s tl l)
    (hv : Slot i s tv v)
    (hj : Slot i s tj j)
    (hk : Slot i s tk k)
    (hp : Slot i s tp p)
    : View r i s (core tw tl tv tj tk tp) (Core r w l v j k p) := by
  apply View.both
  · exact view_Omega hw

  · apply View.both
    · exact view_Limit hl

    · apply View.both
      · exact View.mem hw hl

      · apply View.both
        · exact view_Level hl hv

        · apply View.both
          · exact view_Elem hj hv hv

          · apply View.both
            · exact view_Orbit hw hl hj hk

            · exact view_Powers hw hl hv hj hp

def Bound (r : X → X → Prop) (k t m b : X) :=
  (∃ n, (Sum r t m n ∧ At r k n b))

theorem view_Bound {tk tt tm tb : T} {k t m b : X}
    (hk : Slot i s tk k)
    (ht : Slot i s tt t)
    (hm : Slot i s tm m)
    (hb : Slot i s tb b)
    : View r i s (boundAt tk tt tm tb) (Bound r k t m b) := by
  apply View.ex
  intro n
  apply View.both
  · exact view_Sum ht.wk hm.wk Slot.top

  · exact view_At hk.wk Slot.top hb.wk

def Descent (r : X → X → Prop) (m w l k p a : X) :=
  (Maps r a w l ∧ (∀ t, (r t w → (∃ u, (∃ x, (∃ y, (∃ f, (∃ b, (∃ z, (Succ r t u ∧ (At r a t x ∧ (At r a u y ∧ (At r p t f ∧ (Bound r k t m b ∧ (r x b ∧ (At r f x z ∧ r y z))))))))))))))))

theorem view_Descent {tm tw tl tk tp ta : T} {m w l k p a : X}
    (hm : Slot i s tm m)
    (hw : Slot i s tw w)
    (hl : Slot i s tl l)
    (hk : Slot i s tk k)
    (hp : Slot i s tp p)
    (ha : Slot i s ta a)
    : View r i s (descending tm tw tl tk tp ta) (Descent r m w l k p a) := by
  apply View.both
  · exact view_Maps ha hw hl

  · apply View.all
    intro t
    apply View.imp
    · exact View.mem Slot.top hw.wk

    · apply View.ex
      intro u
      apply View.ex
      intro x
      apply View.ex
      intro y
      apply View.ex
      intro f
      apply View.ex
      intro b
      apply View.ex
      intro z
      apply View.both
      · exact view_Succ Slot.top.wk.wk.wk.wk.wk.wk Slot.top.wk.wk.wk.wk.wk

      · apply View.both
        · exact view_At ha.wk.wk.wk.wk.wk.wk.wk Slot.top.wk.wk.wk.wk.wk.wk Slot.top.wk.wk.wk.wk

        · apply View.both
          · exact view_At ha.wk.wk.wk.wk.wk.wk.wk Slot.top.wk.wk.wk.wk.wk Slot.top.wk.wk.wk

          · apply View.both
            · exact view_At hp.wk.wk.wk.wk.wk.wk.wk Slot.top.wk.wk.wk.wk.wk.wk Slot.top.wk.wk

            · apply View.both
              · exact view_Bound hk.wk.wk.wk.wk.wk.wk.wk Slot.top.wk.wk.wk.wk.wk.wk hm.wk.wk.wk.wk.wk.wk.wk Slot.top.wk

              · apply View.both
                · exact View.mem Slot.top.wk.wk.wk.wk Slot.top.wk

                · apply View.both
                  · exact view_At Slot.top.wk.wk Slot.top.wk.wk.wk.wk Slot.top

                  · exact View.mem Slot.top.wk.wk.wk Slot.top

def Cone (r : X → X → Prop) (m w k p : X) :=
  (∃ t, (∃ a, (∃ d, (Limit r t ∧ (Level r t a ∧ (Fn r d w ∧ (∀ i₀, (r i₀ w → (∃ u, (∃ f, (∃ b, (∃ v, (∃ g, (∃ h, (Succ r i₀ u ∧ (At r p i₀ f ∧ (Bound r k i₀ m b ∧ (Level r b v ∧ (At r d i₀ g ∧ (At r d u h ∧ (Elem r g v a ∧ (∀ x, (r x v → (∃ y, (∃ z, (At r f x y ∧ (At r h y z ∧ At r g x z)))))))))))))))))))))))))))

theorem view_Cone {tm tw tk tp : T} {m w k p : X}
    (hm : Slot i s tm m)
    (hw : Slot i s tw w)
    (hk : Slot i s tk k)
    (hp : Slot i s tp p)
    : View r i s (coneAt tm tw tk tp) (Cone r m w k p) := by
  apply View.ex
  intro t
  apply View.ex
  intro a
  apply View.ex
  intro d
  apply View.both
  · exact view_Limit Slot.top.wk.wk

  · apply View.both
    · exact view_Level Slot.top.wk.wk Slot.top.wk

    · apply View.both
      · exact view_Fn Slot.top hw.wk.wk.wk

      · apply View.all
        intro i₀
        apply View.imp
        · exact View.mem Slot.top hw.wk.wk.wk.wk

        · apply View.ex
          intro u
          apply View.ex
          intro f
          apply View.ex
          intro b
          apply View.ex
          intro v
          apply View.ex
          intro g
          apply View.ex
          intro h
          apply View.both
          · exact view_Succ Slot.top.wk.wk.wk.wk.wk.wk Slot.top.wk.wk.wk.wk.wk

          · apply View.both
            · exact view_At hp.wk.wk.wk.wk.wk.wk.wk.wk.wk.wk Slot.top.wk.wk.wk.wk.wk.wk Slot.top.wk.wk.wk.wk

            · apply View.both
              · exact view_Bound hk.wk.wk.wk.wk.wk.wk.wk.wk.wk.wk Slot.top.wk.wk.wk.wk.wk.wk hm.wk.wk.wk.wk.wk.wk.wk.wk.wk.wk Slot.top.wk.wk.wk

              · apply View.both
                · exact view_Level Slot.top.wk.wk.wk Slot.top.wk.wk

                · apply View.both
                  · exact view_At Slot.top.wk.wk.wk.wk.wk.wk.wk Slot.top.wk.wk.wk.wk.wk.wk Slot.top.wk

                  · apply View.both
                    · exact view_At Slot.top.wk.wk.wk.wk.wk.wk.wk Slot.top.wk.wk.wk.wk.wk Slot.top

                    · apply View.both
                      · exact view_Elem Slot.top.wk Slot.top.wk.wk Slot.top.wk.wk.wk.wk.wk.wk.wk.wk

                      · apply View.all
                        intro x
                        apply View.imp
                        · exact View.mem Slot.top Slot.top.wk.wk.wk

                        · apply View.ex
                          intro y
                          apply View.ex
                          intro z
                          apply View.both
                          · exact view_At Slot.top.wk.wk.wk.wk.wk.wk.wk Slot.top.wk.wk Slot.top.wk

                          · apply View.both
                            · exact view_At Slot.top.wk.wk.wk Slot.top.wk Slot.top

                            · exact view_At Slot.top.wk.wk.wk.wk Slot.top.wk.wk Slot.top

def HasCone (r : X → X → Prop) (m : X) :=
  (NatSet r m ∧ ((¬ Empty r m) ∧ (∃ w, (∃ l, (∃ v, (∃ j, (∃ k, (∃ p, (Core r w l v j k p ∧ Cone r m w k p)))))))))

theorem view_HasCone {tm : T} {m : X}
    (hm : Slot i s tm m)
    : View r i s (extra .cone tm) (HasCone r m) := by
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

      · exact view_Cone hm.wk.wk.wk.wk.wk.wk Slot.top.wk.wk.wk.wk.wk Slot.top.wk Slot.top

def HasSeg (r : X → X → Prop) (m : X) :=
  (NatSet r m ∧ ((¬ Empty r m) ∧ (∃ w, (∃ l, (∃ v, (∃ j, (∃ k, (∃ p, (Core r w l v j k p ∧ (¬ (∃ a, Descent r m w l k p a)))))))))))

theorem view_HasSeg {tm : T} {m : X}
    (hm : Slot i s tm m)
    : View r i s (extra .seg tm) (HasSeg r m) := by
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
        intro a
        exact view_Descent hm.wk.wk.wk.wk.wk.wk.wk Slot.top.wk.wk.wk.wk.wk.wk Slot.top.wk.wk.wk.wk.wk Slot.top.wk.wk Slot.top.wk Slot.top

end
end F1PA.Sets
