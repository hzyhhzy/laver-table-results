import F1PA.SyntaxExists
/-! Interpret each ordinary formula on a label segment and pass it
through the mirror theorem. Variables bound inside the formula get
the well-foundedness guard. -/
namespace F1PA.Labels
open F1PA.Sets
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 6000
variable {X Y Z : Type} {x y z a b c d u v s t p q w : X}
variable {r : Z → Z → Prop} {D E U V g h : Z}
open Board

open LTF.B (Fm)
open LTF.B.Fm (setAt Holds)
variable {B : Board X} {C : Board Y} {f : X → Y} {P : X → X → Prop} {Q : Y → Y → Prop}


def Board.test (B : Board X) (s : Nat → X) : Fm → Prop
  | .eq i j => B.Sim (s i) (s j)
  | .mem i j => B.Member (s i) (s j)
  | .neg p => ¬ B.test s p
  | .imp p q => B.test s p → B.test s q
  | .all i p => ∀ x, B.W x → B.test (setAt s i x) p

theorem Segment.test (L : Segment B r U) {s : Nat → X} {t : Nat → InSet r U}
    (e : ∀ i, B.W (s i) ∧ L.val (s i) = (t i).val) (p : Fm) :
    B.test s p ↔ Holds (Rel r U) t p := by
  induction p generalizing s t with
  | eq i j =>
    rw [Board.test,Holds,← L.eq (e i).1 (e j).1,(e i).2,(e j).2]
    exact ⟨Subtype.ext,congrArg Subtype.val⟩
  | mem i j =>
    rw [Board.test,Holds,← L.mem (e i).1 (e j).1,(e i).2,(e j).2]
    rfl
  | neg a ih => exact not_congr (ih e)
  | imp a b h k => exact imp_congr (h e) (k e)
  | all i a ih =>
    rw [Board.test,Holds]
    have aux : ∀ x, B.W x → ∀ y : InSet r U, L.val x = y.val →
        (B.test (setAt s i x) a ↔ Holds (Rel r U) (setAt t i y) a) := by
      intro x h y u
      apply ih
      intro j
      by_cases q : j = i
      · simp [setAt,q,h,u]
      simp [setAt,q,e j]
    constructor
    · intro g y
      obtain ⟨x,w,b⟩ := L.onto _ y.property
      exact (aux x w y b).mp (g x w)
    intro g x w
    exact (aux x w ⟨_,L.inside w⟩ rfl).mpr (g _)

theorem Board.Mirror.test {n : Nat} {s : Vars X n → Nat → X} {t : Vars Y n → Nat → Y}
    (e : ∀ i, Parallel f (fun a => s a i) (fun b => t b i)) (p : Fm) :
    B.Mirror C f P Q (fun a => B.test (s a) p) (fun b => C.test (t b) p) := by
  induction p generalizing n s t with
  | eq i j => exact Mirror.same (e i) (e j)
  | mem i j => exact Mirror.member (e i) (e j)
  | neg p d => exact Mirror.neg (d e)
  | imp p q d g => exact Mirror.arr (d e) (g e)
  | all i p d =>
    simp only [Board.test]
    apply Mirror.all
    apply Mirror.arr (Mirror.good (.pos 0))
    apply d
    intro j
    by_cases h : j = i
    · simp only [setAt,h,ite_true]
      exact .pos 0
    simp only [setAt,h,ite_false]
    exact Mirror.wk (e j)

theorem Board.Elementary.test (e : B.Elementary C f P Q) (s : Nat → X) (p : Fm) :
    B.test s p ↔ C.test (fun i => f (s i)) p := by
  apply e
  exact Board.Mirror.test (s:=fun _ => s) (t:=fun _ i => f (s i)) (fun i => .lit _) p

end
end F1PA.Labels
