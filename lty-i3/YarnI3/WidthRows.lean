import YarnI3.WidthLimit

/-! Checking the high-cut, critical-point and square conditions in the original v30 Rows interface for width one. -/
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

namespace Interval
open LTF.A.Model (Ops IsPA num add S mul lt le pair pow le_refl le_trans zero_le lt_succ_self)
variable {M I : Type} [Ops M] {w v k u b f g x y z l D V : X} {Γ : Scope I X}
  {A : F1PA.Sets.Presentation r w M}

namespace Scheme
variable (D : Scheme A) [IsPA M]

structure Levels (D : Scheme A) where
  high : X
  exact : ∀ i, le i (S (num 1)) → ∀ y, At r high (A.bar i) y ↔ y = D.capAt i

theorem levels : Nonempty D.Levels := by
  obtain ⟨d,h⟩ := three_values A D.capAt
  exact ⟨⟨d,h⟩⟩

omit [IsPA M] in
theorem cap0 : D.capAt (num 0) = D.a := cap_zero _ _ _
theorem cap1 : D.capAt (num 1) = D.b := cap_one _ _ _
theorem cap2 : D.capAt (num 2) = D.second := cap_two _ _ _

theorem contains (t : M) (l : le t (num 1)) : Sub r (D.capAt t) D.src := by
  have m : r (D.capAt t) D.c := by
    rcases at_most_one l with rfl|rfl
    · rw [D.cap0]
      exact D.lc.1.1 _ D.bc _ D.ab
    rw [D.cap1]
    exact D.bc
  exact fun x h => D.sourceRank.contains A.U D.lc.1.1 _ (D.lc.1.1 _ m _ h)

theorem advance (i n t : M) (l : le t (num 1)) :
    At r (D.row i n) (D.capAt t) (D.capAt (S t)) := by
  rcases at_most_one l with rfl|rfl
  · rw [D.cap0,← A.numeral 0,D.cap1]
    exact (D.jump i n).1
  rw [D.cap1,← A.numeral 1,D.cap2]
  exact (D.jump i n).2

variable {D}

def rows (B : D.Peak) (L : D.Levels) : (D.grid L.high).Rows (num 1) B.l B.k where
  src := D.src
  dst := D.dst
  cap := D.capAt
  high := fun i t => (L.exact i t _).mpr rfl
  height := fun i t x => (L.exact i t x).mp
  startBelow := by rw [D.cap0]; exact B.sup.below
  contains := D.contains
  present := fun _ _ _ => ⟨_,(D.entry _ _ _ _).mpr rfl⟩
  unique := fun _ _ _ _ a b => ((D.entry _ _ _ _).mp a).trans ((D.entry _ _ _ _).mp b).symm
  elementary := by
    intro i n f t
    rw [(D.entry _ _ _ _).mp t]
    exact D.elem _ _
  advance := by
    intro i n f t
    rw [(D.entry _ _ _ _).mp t]
    exact D.advance i n
  commute := by
    intro i n t f g b _ e h j k x y z u v l
    rw [(D.entry _ _ _ _).mp h,(D.entry _ _ _ _).mp j,(D.entry _ _ _ _).mp k]
    rw [below_one e,D.cap0] at l
    exact D.square i n x y z u v (D.baseRank.contains A.U D.la.1.1 _ l)
  fixed := by
    intro i f a t h x p
    rw [(B.at_iff _ _).mp h] at p
    rw [(D.entry _ _ _ _).mp t]
    exact D.fixed i _ _ ((D.rank i).contains A.U (D.la.1.lower (D.low i)).1 _ p)
  shift := by
    intro i n f d t e a b h k
    rw [(D.entry _ _ _ _).mp d,(B.at_iff _ _).mp h,(B.at_iff _ _).mp k]
    exact D.move i n t e

end Scheme

end Interval

end
end YarnI3
