import F1PA.OldRankFrame
import F1PA.SegmentTruth
/-! Truth in the entire quotient. Together with Segment.test this
gives the ordinary membership elementarity needed by the rank proof. -/
namespace F1PA.Labels
open F1PA.Sets Board
open LTF.B (Fm)
open LTF.B.Fm (Holds setAt)
noncomputable section
set_option maxRecDepth 6000
set_option maxHeartbeats 2400000
variable {X Z : Type} {B : Board X} {r : Z → Z → Prop}

theorem Collapse.test (D : Collapse B r) {s : Nat → X} {t : Nat → Z}
    (e : ∀ i, B.W (s i) ∧ D.toSet (s i) = t i) (p : Fm) :
    B.test s p ↔ Holds r t p := by
  induction p generalizing s t with
  | eq i j =>
    rw [Board.test,Holds,← D.eq (e i).1 (e j).1,(e i).2,(e j).2]
  | mem i j =>
    rw [Board.test,Holds,← D.mem (e i).1 (e j).1,(e i).2,(e j).2]
  | neg a ih => exact not_congr (ih e)
  | imp a b h k => exact imp_congr (h e) (k e)
  | all i a ih =>
    rw [Board.test,Holds]
    have aux : ∀ x, B.W x → ∀ y, D.toSet x = y →
        (B.test (setAt s i x) a ↔ Holds r (setAt t i y) a) := by
      intro x h y u
      apply ih
      intro j
      by_cases q : j = i
      · simp [setAt,q,h,u]
      simp [setAt,q,e j]
    constructor
    · intro g y
      obtain ⟨x,w,b⟩ := D.onto y
      exact (aux x w y b).mp (g x w)
    intro g x w
    exact (aux x w _ rfl).mpr (g _)

end
end F1PA.Labels
