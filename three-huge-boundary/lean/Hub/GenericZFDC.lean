import Q5Bounds.Choice.AtomicConstruction
import Q5Bounds.Choice.Dependent
import Hub.GraphHierarchyZF
import Hub.GraphRank

-- BEGIN Q5Bounds.Q5.Lower.Frontend.GenericZFDC
section



/-! # Dependent choice at each smaller coordinate -/
noncomputable section
namespace Q5Bounds.Frontend.Source.Forcing.Realize
open LaverWA0
open Q5Bounds.Choice.SetForcing
open Q5Bounds.Choice (dcFormula)

def allForceDC : HF.Formula 3 :=
  .all (.imp (.mem 0 1) (atomic.translate dcFormula 0 1 2 Atomic.slots))

end Q5Bounds.Frontend.Source.Forcing.Realize
end
-- END Q5Bounds.Q5.Lower.Frontend.GenericZFDC

-- BEGIN Q5Bounds.Q5.Lower.GraphChecks
section



/-! # A single check-name formula for all stages

An empty tag makes the contribution of a ground member unconditional. -/

noncomputable section
namespace Q5Bounds.Q5.Lower.GraphKit.Checks
open LaverWA0 VonNeumannArithmetic
open SetArithmetic (two rename)

/-- The three slots hold the output, the input and the unused stage. -/
def formula : HF.Formula 3 :=
  rename (two 0 1) (computation (ex (andF (empty 0) (ordered 2 0 1))))

theorem small : depth formula ≤ 430 := by
  rw [formula,depth_rename]
  decide +kernel

end Q5Bounds.Q5.Lower.GraphKit.Checks
end
-- END Q5Bounds.Q5.Lower.GraphChecks
