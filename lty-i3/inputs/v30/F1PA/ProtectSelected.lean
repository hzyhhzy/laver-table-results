import F1PA.ProtectRecord
import F1PA.Answers
/-! Convert a comparison on synchronized pairs into the equivalence
of the selected signs in the open construction (§13). -/
namespace F1PA.Protect
open LTF.A.Model
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 6000
variable {M W X Y : Type} [Ops M]
variable {k n m g d h t : M} {x y z u : W}
variable {P Q R T U V : W → Prop}

open Path
variable {F : Path M W}

variable {e : Bool}

open F1PA.Reading

variable [IsPA M] {G : Path M X} {H : Path M Y}

/-- A realization of the *atomic* read at U and the formula
at T on large trials. 'cost' covers the initial moves, the
qualification of the record, and the required height. -/
structure Selected (Z : Record F G H g) (T : Trials M) where
  read : Bool → M
  formula : Bool → M
  cost : M
  atHead : ∀ w n, T.large w (add cost n) →
    ∃ a b, G.step (S (num 0)) a b ∧ G.room b n ∧
      (∀ e, T.satisfies w (read e) → Z.read e a) ∧
      (∀ e, T.satisfies w (formula e) → Z.cells.pack (Z.formula.yes e) b)

namespace Selected
variable {Z : Record F G H g} {T : Trials M} {A : Agenda M} (Sg : Selected Z T)

theorem clash (e : Bool) : Agenda.Clash T (Sg.read e) (Sg.formula (!e)) := by
  refine ⟨add Sg.cost (S (denTime g)),?_⟩
  intro w m u p
  obtain ⟨a,b,s,r,k,t⟩ := Sg.atHead w _ m
  exact Z.predecessor s r (k e u) (t _ p)

/-- Complementarity comes from sign induction for the open
language. The read comparison itself is derived above. -/
theorem law {B : A.Feasible T}
    (read_dual : Agenda.chosen B (Sg.read false) ↔ ¬Agenda.chosen B (Sg.read true))
    (formula_dual : Agenda.chosen B (Sg.formula false) ↔ ¬Agenda.chosen B (Sg.formula true)) :
    Agenda.chosen B (Sg.read true) ↔ Agenda.chosen B (Sg.formula true) := by
  constructor
  · intro p
    exact Classical.byContradiction fun h =>
      (Sg.clash true).impossible p (formula_dual.mpr h)
  intro p
  exact Classical.byContradiction fun h =>
    (Sg.clash false).impossible (read_dual.mpr h) p

end Selected
end
end F1PA.Protect
