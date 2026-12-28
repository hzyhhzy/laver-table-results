import F1PA.SetBase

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

def Zero (r : X → X → Prop) (a : X) :=
  (∀ x, (¬ r x a))

theorem view_Zero {ta : T} {a : X}
    (ha : Slot i s ta a)
    : View r i s (LaverReflection.finiteZ 0 ta) (Zero r a) := by
  apply View.all
  intro x
  apply View.neg
  exact View.mem Slot.top ha.wk

def F1 (r : X → X → Prop) (a : X) :=
  (∃ x, (Zero r x ∧ Succ r x a))

theorem view_F1 {ta : T} {a : X}
    (ha : Slot i s ta a)
    : View r i s (LaverReflection.finiteZ 1 ta) (F1 r a) := by
  apply View.ex
  intro x
  apply View.both
  · exact view_Zero Slot.top

  · exact view_Succ Slot.top ha.wk

def F2 (r : X → X → Prop) (a : X) :=
  (∃ x, (F1 r x ∧ Succ r x a))

theorem view_F2 {ta : T} {a : X}
    (ha : Slot i s ta a)
    : View r i s (LaverReflection.finiteZ 2 ta) (F2 r a) := by
  apply View.ex
  intro x
  apply View.both
  · exact view_F1 Slot.top

  · exact view_Succ Slot.top ha.wk

def F3 (r : X → X → Prop) (a : X) :=
  (∃ x, (F2 r x ∧ Succ r x a))

theorem view_F3 {ta : T} {a : X}
    (ha : Slot i s ta a)
    : View r i s (LaverReflection.finiteZ 3 ta) (F3 r a) := by
  apply View.ex
  intro x
  apply View.both
  · exact view_F2 Slot.top

  · exact view_Succ Slot.top ha.wk

def F4 (r : X → X → Prop) (a : X) :=
  (∃ x, (F3 r x ∧ Succ r x a))

theorem view_F4 {ta : T} {a : X}
    (ha : Slot i s ta a)
    : View r i s (LaverReflection.finiteZ 4 ta) (F4 r a) := by
  apply View.ex
  intro x
  apply View.both
  · exact view_F3 Slot.top

  · exact view_Succ Slot.top ha.wk

def Tag0 (r : X → X → Prop) (p a : X) :=
  (∃ t, (Zero r t ∧ OP r p t a))

theorem view_Tag0 {tp ta : T} {p a : X}
    (hp : Slot i s tp p)
    (ha : Slot i s ta a)
    : View r i s (LaverReflection.unaryZ 0 tp ta) (Tag0 r p a) := by
  apply View.ex
  intro t
  apply View.both
  · exact view_Zero Slot.top

  · exact view_OP hp.wk Slot.top ha.wk

def Node0 (r : X → X → Prop) (p a b : X) :=
  (∃ u, (OP r u a b ∧ Tag0 r p u))

theorem view_Node0 {tp ta tb : T} {p a b : X}
    (hp : Slot i s tp p)
    (ha : Slot i s ta a)
    (hb : Slot i s tb b)
    : View r i s (LaverReflection.binaryZ 0 tp ta tb) (Node0 r p a b) := by
  apply View.ex
  intro u
  apply View.both
  · exact view_OP Slot.top ha.wk hb.wk

  · exact view_Tag0 hp.wk Slot.top

def Tag1 (r : X → X → Prop) (p a : X) :=
  (∃ t, (F1 r t ∧ OP r p t a))

theorem view_Tag1 {tp ta : T} {p a : X}
    (hp : Slot i s tp p)
    (ha : Slot i s ta a)
    : View r i s (LaverReflection.unaryZ 1 tp ta) (Tag1 r p a) := by
  apply View.ex
  intro t
  apply View.both
  · exact view_F1 Slot.top

  · exact view_OP hp.wk Slot.top ha.wk

def Node1 (r : X → X → Prop) (p a b : X) :=
  (∃ u, (OP r u a b ∧ Tag1 r p u))

theorem view_Node1 {tp ta tb : T} {p a b : X}
    (hp : Slot i s tp p)
    (ha : Slot i s ta a)
    (hb : Slot i s tb b)
    : View r i s (LaverReflection.binaryZ 1 tp ta tb) (Node1 r p a b) := by
  apply View.ex
  intro u
  apply View.both
  · exact view_OP Slot.top ha.wk hb.wk

  · exact view_Tag1 hp.wk Slot.top

def Tag2 (r : X → X → Prop) (p a : X) :=
  (∃ t, (F2 r t ∧ OP r p t a))

theorem view_Tag2 {tp ta : T} {p a : X}
    (hp : Slot i s tp p)
    (ha : Slot i s ta a)
    : View r i s (LaverReflection.unaryZ 2 tp ta) (Tag2 r p a) := by
  apply View.ex
  intro t
  apply View.both
  · exact view_F2 Slot.top

  · exact view_OP hp.wk Slot.top ha.wk

def Tag3 (r : X → X → Prop) (p a : X) :=
  (∃ t, (F3 r t ∧ OP r p t a))

theorem view_Tag3 {tp ta : T} {p a : X}
    (hp : Slot i s tp p)
    (ha : Slot i s ta a)
    : View r i s (LaverReflection.unaryZ 3 tp ta) (Tag3 r p a) := by
  apply View.ex
  intro t
  apply View.both
  · exact view_F3 Slot.top

  · exact view_OP hp.wk Slot.top ha.wk

def Node3 (r : X → X → Prop) (p a b : X) :=
  (∃ u, (OP r u a b ∧ Tag3 r p u))

theorem view_Node3 {tp ta tb : T} {p a b : X}
    (hp : Slot i s tp p)
    (ha : Slot i s ta a)
    (hb : Slot i s tb b)
    : View r i s (LaverReflection.binaryZ 3 tp ta tb) (Node3 r p a b) := by
  apply View.ex
  intro u
  apply View.both
  · exact view_OP Slot.top ha.wk hb.wk

  · exact view_Tag3 hp.wk Slot.top

def Tag4 (r : X → X → Prop) (p a : X) :=
  (∃ t, (F4 r t ∧ OP r p t a))

theorem view_Tag4 {tp ta : T} {p a : X}
    (hp : Slot i s tp p)
    (ha : Slot i s ta a)
    : View r i s (LaverReflection.unaryZ 4 tp ta) (Tag4 r p a) := by
  apply View.ex
  intro t
  apply View.both
  · exact view_F4 Slot.top

  · exact view_OP hp.wk Slot.top ha.wk

def Node4 (r : X → X → Prop) (p a b : X) :=
  (∃ u, (OP r u a b ∧ Tag4 r p u))

theorem view_Node4 {tp ta tb : T} {p a b : X}
    (hp : Slot i s tp p)
    (ha : Slot i s ta a)
    (hb : Slot i s tb b)
    : View r i s (LaverReflection.binaryZ 4 tp ta tb) (Node4 r p a b) := by
  apply View.ex
  intro u
  apply View.both
  · exact view_OP Slot.top ha.wk hb.wk

  · exact view_Tag4 hp.wk Slot.top

def Closed (r : X → X → Prop) (n l : X) :=
  ((∀ j, (∀ k, (∀ p, ((r j n ∧ (r k n ∧ (Node0 r p j k ∨ Node1 r p j k))) → r p l)))) ∧ ((∀ a, (∀ p, ((r a l ∧ Tag2 r p a) → r p l))) ∧ ((∀ a, (∀ b, (∀ p, ((r a l ∧ (r b l ∧ Node3 r p a b)) → r p l)))) ∧ (∀ j, (∀ a, (∀ p, ((r j n ∧ (r a l ∧ Node4 r p j a)) → r p l)))))))

theorem view_Closed {tn tl : T} {n l : X}
    (hn : Slot i s tn n)
    (hl : Slot i s tl l)
    : View r i s (LaverReflection.closedUnder tn tl) (Closed r n l) := by
  apply View.both
  · apply View.all
    intro j
    apply View.all
    intro k
    apply View.all
    intro p
    apply View.imp
    · apply View.both
      · exact View.mem Slot.top.wk.wk hn.wk.wk.wk

      · apply View.both
        · exact View.mem Slot.top.wk hn.wk.wk.wk

        · apply View.either
          · exact view_Node0 Slot.top Slot.top.wk.wk Slot.top.wk

          · exact view_Node1 Slot.top Slot.top.wk.wk Slot.top.wk

    · exact View.mem Slot.top hl.wk.wk.wk

  · apply View.both
    · apply View.all
      intro a
      apply View.all
      intro p
      apply View.imp
      · apply View.both
        · exact View.mem Slot.top.wk hl.wk.wk

        · exact view_Tag2 Slot.top Slot.top.wk

      · exact View.mem Slot.top hl.wk.wk

    · apply View.both
      · apply View.all
        intro a
        apply View.all
        intro b
        apply View.all
        intro p
        apply View.imp
        · apply View.both
          · exact View.mem Slot.top.wk.wk hl.wk.wk.wk

          · apply View.both
            · exact View.mem Slot.top.wk hl.wk.wk.wk

            · exact view_Node3 Slot.top Slot.top.wk.wk Slot.top.wk

        · exact View.mem Slot.top hl.wk.wk.wk

      · apply View.all
        intro j
        apply View.all
        intro a
        apply View.all
        intro p
        apply View.imp
        · apply View.both
          · exact View.mem Slot.top.wk.wk hn.wk.wk.wk

          · apply View.both
            · exact View.mem Slot.top.wk hl.wk.wk.wk

            · exact view_Node4 Slot.top Slot.top.wk.wk Slot.top.wk

        · exact View.mem Slot.top hl.wk.wk.wk

def Lang (r : X → X → Prop) (n l : X) :=
  (Closed r n l ∧ (∀ u, (Closed r n u → Sub r l u)))

theorem view_Lang {tn tl : T} {n l : X}
    (hn : Slot i s tn n)
    (hl : Slot i s tl l)
    : View r i s (LaverReflection.language tn tl) (Lang r n l) := by
  apply View.both
  · exact view_Closed hn hl

  · apply View.all
    intro u
    apply View.imp
    · exact view_Closed hn.wk Slot.top

    · exact view_Sub hl.wk Slot.top

def Atom0 (r : X → X → Prop) (n d a : X) :=
  (∀ j, (∀ k, (∀ p, ((r j n ∧ (r k n ∧ Node0 r p j k)) → (At r d p a ↔ (∃ x, (∃ y, (At r a j x ∧ (At r a k y ∧ (x = y))))))))))

theorem view_Atom0 {tn td ta : T} {n d a : X}
    (hn : Slot i s tn n)
    (hd : Slot i s td d)
    (ha : Slot i s ta a)
    : View r i s (LaverReflection.atomClause tn td ta 0 LaverReflection.eqZ) (Atom0 r n d a) := by
  apply View.all
  intro j
  apply View.all
  intro k
  apply View.all
  intro p
  apply View.imp
  · apply View.both
    · exact View.mem Slot.top.wk.wk hn.wk.wk.wk

    · apply View.both
      · exact View.mem Slot.top.wk hn.wk.wk.wk

      · exact view_Node0 Slot.top Slot.top.wk.wk Slot.top.wk

  · apply View.iff
    · exact view_At hd.wk.wk.wk Slot.top ha.wk.wk.wk

    · apply View.ex
      intro x
      apply View.ex
      intro y
      apply View.both
      · exact view_At ha.wk.wk.wk.wk.wk Slot.top.wk.wk.wk.wk Slot.top.wk

      · apply View.both
        · exact view_At ha.wk.wk.wk.wk.wk Slot.top.wk.wk.wk Slot.top

        · exact View.eq Slot.top.wk Slot.top

def Atom1 (r : X → X → Prop) (n d a : X) :=
  (∀ j, (∀ k, (∀ p, ((r j n ∧ (r k n ∧ Node1 r p j k)) → (At r d p a ↔ (∃ x, (∃ y, (At r a j x ∧ (At r a k y ∧ r x y)))))))))

theorem view_Atom1 {tn td ta : T} {n d a : X}
    (hn : Slot i s tn n)
    (hd : Slot i s td d)
    (ha : Slot i s ta a)
    : View r i s (LaverReflection.atomClause tn td ta 1 LaverReflection.memZ) (Atom1 r n d a) := by
  apply View.all
  intro j
  apply View.all
  intro k
  apply View.all
  intro p
  apply View.imp
  · apply View.both
    · exact View.mem Slot.top.wk.wk hn.wk.wk.wk

    · apply View.both
      · exact View.mem Slot.top.wk hn.wk.wk.wk

      · exact view_Node1 Slot.top Slot.top.wk.wk Slot.top.wk

  · apply View.iff
    · exact view_At hd.wk.wk.wk Slot.top ha.wk.wk.wk

    · apply View.ex
      intro x
      apply View.ex
      intro y
      apply View.both
      · exact view_At ha.wk.wk.wk.wk.wk Slot.top.wk.wk.wk.wk Slot.top.wk

      · apply View.both
        · exact view_At ha.wk.wk.wk.wk.wk Slot.top.wk.wk.wk Slot.top

        · exact View.mem Slot.top.wk Slot.top

def Agree (r : X → X → Prop) (j a b : X) :=
  (∀ k, (∀ x, (((¬ (j = k)) ∧ At r a k x) → At r b k x)))

theorem view_Agree {tj ta tb : T} {j a b : X}
    (hj : Slot i s tj j)
    (ha : Slot i s ta a)
    (hb : Slot i s tb b)
    : View r i s (LaverReflection.agreeExcept tj ta tb) (Agree r j a b) := by
  apply View.all
  intro k
  apply View.all
  intro x
  apply View.imp
  · apply View.both
    · apply View.neg
      exact View.eq hj.wk.wk Slot.top.wk

    · exact view_At ha.wk.wk Slot.top.wk Slot.top

  · exact view_At hb.wk.wk Slot.top.wk Slot.top

def Table (r : X → X → Prop) (n v l d : X) :=
  ((∀ u, (r u d → (∃ p, (r p l ∧ (∃ t, (Maps r t n v ∧ OP r u p t)))))) ∧ (∀ t, (Maps r t n v → (Atom0 r n d t ∧ (Atom1 r n d t ∧ ((∀ a, (∀ p, ((r a l ∧ Tag2 r p a) → (At r d p t ↔ (¬ At r d a t))))) ∧ ((∀ a, (∀ b, (∀ p, ((r a l ∧ (r b l ∧ Node3 r p a b)) → (At r d p t ↔ (At r d a t → At r d b t)))))) ∧ (∀ j, (∀ a, (∀ p, ((r j n ∧ (r a l ∧ Node4 r p j a)) → (At r d p t ↔ (∀ u, ((Maps r u n v ∧ Agree r j t u) → At r d a u))))))))))))))

theorem view_Table {tn tv tl td : T} {n v l d : X}
    (hn : Slot i s tn n)
    (hv : Slot i s tv v)
    (hl : Slot i s tl l)
    (hd : Slot i s td d)
    : View r i s (LaverReflection.satisfaction tn tv tl td) (Table r n v l d) := by
  apply View.both
  · apply View.all
    intro u
    apply View.imp
    · exact View.mem Slot.top hd.wk

    · apply View.ex
      intro p
      apply View.both
      · exact View.mem Slot.top hl.wk.wk

      · apply View.ex
        intro t
        apply View.both
        · exact view_Maps Slot.top hn.wk.wk.wk hv.wk.wk.wk

        · exact view_OP Slot.top.wk.wk Slot.top.wk Slot.top

  · apply View.all
    intro t
    apply View.imp
    · exact view_Maps Slot.top hn.wk hv.wk

    · apply View.both
      · exact view_Atom0 hn.wk hd.wk Slot.top

      · apply View.both
        · exact view_Atom1 hn.wk hd.wk Slot.top

        · apply View.both
          · apply View.all
            intro a
            apply View.all
            intro p
            apply View.imp
            · apply View.both
              · exact View.mem Slot.top.wk hl.wk.wk.wk

              · exact view_Tag2 Slot.top Slot.top.wk

            · apply View.iff
              · exact view_At hd.wk.wk.wk Slot.top Slot.top.wk.wk

              · apply View.neg
                exact view_At hd.wk.wk.wk Slot.top.wk Slot.top.wk.wk

          · apply View.both
            · apply View.all
              intro a
              apply View.all
              intro b
              apply View.all
              intro p
              apply View.imp
              · apply View.both
                · exact View.mem Slot.top.wk.wk hl.wk.wk.wk.wk

                · apply View.both
                  · exact View.mem Slot.top.wk hl.wk.wk.wk.wk

                  · exact view_Node3 Slot.top Slot.top.wk.wk Slot.top.wk

              · apply View.iff
                · exact view_At hd.wk.wk.wk.wk Slot.top Slot.top.wk.wk.wk

                · apply View.imp
                  · exact view_At hd.wk.wk.wk.wk Slot.top.wk.wk Slot.top.wk.wk.wk

                  · exact view_At hd.wk.wk.wk.wk Slot.top.wk Slot.top.wk.wk.wk

            · apply View.all
              intro j
              apply View.all
              intro a
              apply View.all
              intro p
              apply View.imp
              · apply View.both
                · exact View.mem Slot.top.wk.wk hn.wk.wk.wk.wk

                · apply View.both
                  · exact View.mem Slot.top.wk hl.wk.wk.wk.wk

                  · exact view_Node4 Slot.top Slot.top.wk.wk Slot.top.wk

              · apply View.iff
                · exact view_At hd.wk.wk.wk.wk Slot.top Slot.top.wk.wk.wk

                · apply View.all
                  intro u
                  apply View.imp
                  · apply View.both
                    · exact view_Maps Slot.top hn.wk.wk.wk.wk.wk hv.wk.wk.wk.wk.wk

                    · exact view_Agree Slot.top.wk.wk.wk Slot.top.wk.wk.wk.wk Slot.top

                  · exact view_At hd.wk.wk.wk.wk.wk Slot.top.wk.wk Slot.top

def Transport (r : X → X → Prop) (e n a b : X) :=
  (∀ j, (r j n → (∃ x, (∃ y, (At r a j x ∧ (At r b j y ∧ At r e x y))))))

theorem view_Transport {te tn ta tb : T} {e n a b : X}
    (he : Slot i s te e)
    (hn : Slot i s tn n)
    (ha : Slot i s ta a)
    (hb : Slot i s tb b)
    : View r i s (LaverReflection.transport te tn ta tb) (Transport r e n a b) := by
  apply View.all
  intro j
  apply View.imp
  · exact View.mem Slot.top hn.wk

  · apply View.ex
    intro x
    apply View.ex
    intro y
    apply View.both
    · exact view_At ha.wk.wk.wk Slot.top.wk.wk Slot.top.wk

    · apply View.both
      · exact view_At hb.wk.wk.wk Slot.top.wk.wk Slot.top

      · exact view_At he.wk.wk.wk Slot.top.wk Slot.top

def Elem (r : X → X → Prop) (e v w : X) :=
  (Maps r e v w ∧ (∀ n, (NatSet r n → (∃ l, (∃ d, (∃ u, (Lang r n l ∧ (Table r n v l d ∧ (Table r n w l u ∧ (∀ a, (Maps r a n v → (∃ b, (Maps r b n w ∧ (Transport r e n a b ∧ (∀ p, (r p l → (At r d p a ↔ At r u p b)))))))))))))))))

theorem view_Elem {te tv tw : T} {e v w : X}
    (he : Slot i s te e)
    (hv : Slot i s tv v)
    (hw : Slot i s tw w)
    : View r i s (LaverReflection.elementary te tv tw) (Elem r e v w) := by
  apply View.both
  · exact view_Maps he hv hw

  · apply View.all
    intro n
    apply View.imp
    · exact view_NatSet Slot.top

    · apply View.ex
      intro l
      apply View.ex
      intro d
      apply View.ex
      intro u
      apply View.both
      · exact view_Lang Slot.top.wk.wk.wk Slot.top.wk.wk

      · apply View.both
        · exact view_Table Slot.top.wk.wk.wk hv.wk.wk.wk.wk Slot.top.wk.wk Slot.top.wk

        · apply View.both
          · exact view_Table Slot.top.wk.wk.wk hw.wk.wk.wk.wk Slot.top.wk.wk Slot.top

          · apply View.all
            intro a
            apply View.imp
            · exact view_Maps Slot.top Slot.top.wk.wk.wk.wk hv.wk.wk.wk.wk.wk

            · apply View.ex
              intro b
              apply View.both
              · exact view_Maps Slot.top Slot.top.wk.wk.wk.wk.wk hw.wk.wk.wk.wk.wk.wk

              · apply View.both
                · exact view_Transport he.wk.wk.wk.wk.wk.wk Slot.top.wk.wk.wk.wk.wk Slot.top.wk Slot.top

                · apply View.all
                  intro p
                  apply View.imp
                  · exact View.mem Slot.top Slot.top.wk.wk.wk.wk.wk

                  · apply View.iff
                    · exact view_At Slot.top.wk.wk.wk.wk Slot.top Slot.top.wk.wk

                    · exact view_At Slot.top.wk.wk.wk Slot.top Slot.top.wk

end
end F1PA.Sets
