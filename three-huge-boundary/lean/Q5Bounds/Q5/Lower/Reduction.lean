import Q5Bounds.Q5.Lower.Clock
import Q5Bounds.Q5.Lower.Graph

/-! # From a certified program to a standard numerical witness -/

namespace Q5Bounds.Q5.Lower
open LaverWA0 MoveLive
open YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open NumericalEndpoint (translate)
open MovePullFunding (Base)

variable {p : Matrix} {V d rank child m : Nat}

/-- A single fixed piece of code checked with a formal continuation
for the guarded numerical result in any admissible frame. -/
def ProgramAt (p : Matrix) (V d rank child : Nat) (j : Fin (V+1)) (code : Op) : Prop :=
  ∀ (m : Nat) (s : Base m V) (E : Evidence m V),
    Keeps tables E → Reserve tables d s → Services tables s j rank child (cutCost d 18) →
    ∀ k, E s (.kont (Clock.result m (translate p))) k →
      Checked tables Clock.Only E s code [k]

end Q5Bounds.Q5.Lower
