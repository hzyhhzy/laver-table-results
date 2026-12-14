import IBLP030

/-!
# The initial segment through I[0][3][0] is a strict successor

The two orders and the comparison between them are internal to Lean.
The supremum of the order types provably well-ordered by a theory is
taken outside that theory.
-/
set_option autoImplicit false

namespace IBLP.WF030

abbrev Open030 := {X : Diagram // Standard X ∧ keys X < keys D}
def OpenLt (x y : Open030) := keys x.val < keys y.val

def endpoint030 : Initial030 := ⟨D, (initial030 D).mpr (.here _)⟩

def include030 (x : Open030) : Initial030 :=
  ⟨x.val, x.property.1, fun h => List.lt_irrefl _ (List.lt_trans h x.property.2)⟩

/-- Every point of the closed segment except the endpoint comes from
    the open one. Trichotomy on diagrams rules out extra copies of D. -/
theorem split030 (y : Initial030) : y = endpoint030 ∨ ∃ x, include030 x = y := by
  rcases initialWellOrder030.tri y endpoint030 with lt | eq | gt
  · exact .inr ⟨⟨y.val, y.property.1, lt⟩, rfl⟩
  · exact .inl eq
  · exact (y.property.2 gt).elim

/-- A strictly increasing self-map of a well-order cannot move a point
    down. Composing a reverse embedding with the inclusion would move D down. -/
theorem noReverse030 :
    ¬ ∃ g : Initial030 → Open030, ∀ x y, InitialLt x y → OpenLt (g x) (g y) := by
  rintro ⟨g, hg⟩
  have fixedBelow (x : Initial030) : ¬ InitialLt (include030 (g x)) x := by
    induction x using initialWellOrder030.wf.induction with
    | h x ih =>
      intro lt
      exact ih _ lt (hg _ _ lt)
  exact fixedBelow endpoint030 (g endpoint030).property.2

/-- Both orders are well-orders. The inclusion is an order isomorphism
    onto everything before the last point. There is no embedding back. -/
theorem successor030 :
    StrictWO OpenLt ∧ StrictWO InitialLt ∧
    Function.Injective include030 ∧
    (∀ x y, OpenLt x y ↔ InitialLt (include030 x) (include030 y)) ∧
    (∀ x, InitialLt (include030 x) endpoint030) ∧
    (∀ y, y = endpoint030 ∨ ∃ x, include030 x = y) ∧
    ¬ ∃ g : Initial030 → Open030, ∀ x y, InitialLt x y → OpenLt (g x) (g y) := by
  refine ⟨strictlyBelow030, initialWellOrder030, ?_, fun _ _ => Iff.rfl,
    fun x => x.property.2, split030, noReverse030⟩
  intro x y h
  exact Subtype.ext (congrArg (fun z : Initial030 => z.val) h)

end IBLP.WF030

#check IBLP.WF030.successor030
#print axioms IBLP.WF030.successor030
