import Q5Bounds.Q5.Lower.GraphFacts
import Hub.GraphRank

-- BEGIN Q5Bounds.Q5.Lower.GraphRegion
section


namespace Q5Bounds.Q5.Lower.GraphKit
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus
open MoveLive (formulaRank)
open RawAccessibleNames (guard)

def levelPattern : Form Two :=
  ((member (.fvar .here) (.fvar (.there .here))).iff
    ((below (.fvar .here) (.fvar (.there (.there .here)))).conj (guard (.fvar .here))))
      |>.forallFreeTop Kind.raw

def levelReflection : Test :=
  .reflect (U := [.raw]) levelPattern (fun i => by cases i with | there j => cases j)

def levelTransfer : Test := moves levelPattern
def levelTests := [levelReflection,levelTransfer]

theorem levelReflection_size : levelReflection.size = 52 := by
  change 0 + 2 * formulaRank (reflectTest (U := [.raw]) levelPattern) + 10 = _
  rw [reflectRank]
  rfl

theorem levelTransfer_size : levelTransfer.size = 68 := by
  change 0 + 2 * formulaRank (moveTest levelPattern) + 10 = _
  rw [moveRank]
  rfl

end Q5Bounds.Q5.Lower.GraphKit
end
-- END Q5Bounds.Q5.Lower.GraphRegion

-- BEGIN Q5Bounds.Q5.Lower.GraphHierarchy
section



namespace Q5Bounds.Q5.Lower.GraphKit
open LaverWA0 VonNeumannArithmetic

def functionTests (φ : HF.Formula 2) : List Test :=
  [failureTest (.imp φ .bot),ambientTest φ]

def singleFormula : HF.Formula 2 := doubleton 1 1 0

/-- R and L are graph formulas for the rank function and x ↦ V_rank(x).
All tests are specified in advance of the model. -/
def hierarchyTests (R L : HF.Formula 2) : List Test :=
  levelTests ++ functionTests R ++ functionTests L ++ functionTests singleFormula

end Q5Bounds.Q5.Lower.GraphKit
end
-- END Q5Bounds.Q5.Lower.GraphHierarchy
