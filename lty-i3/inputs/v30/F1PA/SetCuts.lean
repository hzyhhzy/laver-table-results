import F1PA.SetAxioms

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


open LaverReflection (joinZ andS orS eqZ memZ exZ notZ emptyZ succZ transZ subSet atZ)
open LTF.HUGE.Standard (PureZF)
open LTF.B.Fm (setAt)

def niceZ (z w : T) := joinZ andS (transZ z) (joinZ andS (subSet z w)
  (joinZ orS (emptyZ z) (exZ fun a => succZ a z)))

def rankZ (z f : T) := exZ fun a => joinZ andS (atZ f z a) (notZ (subSet z a))

def diffZ (z f g : T) := exZ fun a => exZ fun b => joinZ andS (atZ f z a)
  (joinZ andS (atZ g z b) (notZ (eqZ a b)))

def imageZ (z w a d : T) := exZ fun t => joinZ andS (memZ t w)
  (exZ fun x => exZ fun g => joinZ andS (atZ a t x)
    (joinZ andS (atZ d t g) (atZ g x z)))

def Nice (r : X → X → Prop) (z w : X) :=
  (Trans r z ∧ (Sub r z w ∧ (Empty r z ∨ (∃ a, Succ r a z))))

theorem view_Nice {tz tw : T} {z w : X}
    (hz : Slot i s tz z)
    (hw : Slot i s tw w)
    : View r i s (niceZ tz tw) (Nice r z w) := by
  apply View.both
  · exact view_Trans hz

  · apply View.both
    · exact view_Sub hz hw

    · apply View.either
      · exact view_Empty hz

      · apply View.ex
        intro a
        exact view_Succ Slot.top hz.wk

theorem cut_Nice (U : PureZF r) (u w : X) :
    ∃ c, ∀ z, r z c ↔ r z u ∧ Nice r z w := by
  apply cut U u (i := N 2) (s := (setAt (fun _ => u) 1 w))
    (φ := niceZ (N 0) (N 1))
  intro z
  apply view_Nice
  all_goals exact ⟨by decide,rfl⟩

def BadRank (r : X → X → Prop) (z f : X) :=
  (∃ a, (At r f z a ∧ (¬ Sub r z a)))

theorem view_BadRank {tz tf : T} {z f : X}
    (hz : Slot i s tz z)
    (hf : Slot i s tf f)
    : View r i s (rankZ tz tf) (BadRank r z f) := by
  apply View.ex
  intro a
  apply View.both
  · exact view_At hf.wk hz.wk Slot.top

  · apply View.neg
    exact view_Sub hz.wk Slot.top

theorem cut_BadRank (U : PureZF r) (u f : X) :
    ∃ c, ∀ z, r z c ↔ r z u ∧ BadRank r z f := by
  apply cut U u (i := N 2) (s := (setAt (fun _ => u) 1 f))
    (φ := rankZ (N 0) (N 1))
  intro z
  apply view_BadRank
  all_goals exact ⟨by decide,rfl⟩

def Diff (r : X → X → Prop) (z f g : X) :=
  (∃ a, (∃ b, (At r f z a ∧ (At r g z b ∧ (¬ (a = b))))))

theorem view_Diff {tz tf tg : T} {z f g : X}
    (hz : Slot i s tz z)
    (hf : Slot i s tf f)
    (hg : Slot i s tg g)
    : View r i s (diffZ tz tf tg) (Diff r z f g) := by
  apply View.ex
  intro a
  apply View.ex
  intro b
  apply View.both
  · exact view_At hf.wk.wk hz.wk.wk Slot.top.wk

  · apply View.both
    · exact view_At hg.wk.wk hz.wk.wk Slot.top

    · apply View.neg
      exact View.eq Slot.top.wk Slot.top

theorem cut_Diff (U : PureZF r) (u f g : X) :
    ∃ c, ∀ z, r z c ↔ r z u ∧ Diff r z f g := by
  apply cut U u (i := N 3) (s := (setAt (setAt (fun _ => u) 1 f) 2 g))
    (φ := diffZ (N 0) (N 1) (N 2))
  intro z
  apply view_Diff
  all_goals exact ⟨by decide,rfl⟩

def Image (r : X → X → Prop) (z w a d : X) :=
  (∃ t, (r t w ∧ (∃ x, (∃ g, (At r a t x ∧ (At r d t g ∧ At r g x z))))))

theorem view_Image {tz tw ta td : T} {z w a d : X}
    (hz : Slot i s tz z)
    (hw : Slot i s tw w)
    (ha : Slot i s ta a)
    (hd : Slot i s td d)
    : View r i s (imageZ tz tw ta td) (Image r z w a d) := by
  apply View.ex
  intro t
  apply View.both
  · exact View.mem Slot.top hw.wk

  · apply View.ex
    intro x
    apply View.ex
    intro g
    apply View.both
    · exact view_At ha.wk.wk.wk Slot.top.wk.wk Slot.top.wk

    · apply View.both
      · exact view_At hd.wk.wk.wk Slot.top.wk.wk Slot.top

      · exact view_At Slot.top Slot.top.wk hz.wk.wk.wk

theorem cut_Image (U : PureZF r) (u w a d : X) :
    ∃ c, ∀ z, r z c ↔ r z u ∧ Image r z w a d := by
  apply cut U u (i := N 4) (s := (setAt (setAt (setAt (fun _ => u) 1 w) 2 a) 3 d))
    (φ := imageZ (N 0) (N 1) (N 2) (N 3))
  intro z
  apply view_Image
  all_goals exact ⟨by decide,rfl⟩

end
end F1PA.Sets
