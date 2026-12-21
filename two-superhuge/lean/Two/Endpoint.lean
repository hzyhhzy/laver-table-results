import Hub.ContextProof
import Two.Tower




/-!
The sole endpoint input needed for the reflection argument is a supply of
postcards at every active height and width. This separates the finite
Laver table computation from proof extraction. The default supplier uses
the period-32 hypothesis, but the final numeral need not be q(5).
-/

noncomputable section
namespace Q5Bounds.Q5.Lower
open FiniteTable LaverWA0
open MovePullFunding (Base)

/-- A supply with its actual proof budget B. -/
def Two.Pays (m B : Nat) : Prop :=
  ∀ {n s : Nat}, n ≤ bill B → 2 ≤ s → s < n → Two.Diagram tables m n s

def Two.Funded (m : Nat) : Prop := Two.Pays m symbolLimit

open private below_bill from Q5Bounds.Q5.Lower.Epsilon
variable {B : Nat}

variable {m V d rank child : Nat}

theorem Two.fromPeriod (hm : PeriodAtLeast32 (tables m)) : Two.Funded m :=
  fun hn lo hi => Two.funded hm hn lo hi

theorem prepareFunded (hm : Two.Pays m B) (wide : rank+2 ≤ V) (sub : child+2 ≤ V)
    (cost : last V (d+11) + 1 ≤ bill B) :
    ∃ t : Base m V, Ready tables t ⟨rank+2,by omega⟩ rank child d := by
  let k : Fin (V+1) := ⟨rank+2,by omega⟩
  have lo : 2 ≤ k.val := by unfold k; simp
  have data := hm cost lo (by unfold last k; simp; omega)
  obtain ⟨s,p,w,q,r,J,G,funds,win,relay⟩ := initialise (j := k) data lo
  obtain ⟨t,u,a,fs,run,_,rows,key,fit,slot,_,plan,crit,_⟩ := funds.install wide sub
  exact ⟨t,run,s.coords,a,p,w,q,r,_,_,J,u,key,fit,
    publish win relay rows crit (fit 0),slot,plan⟩

open MoveLive YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open NumericalEndpoint (translate)
variable {p : Matrix}

theorem ProgramAt.witnessFunded {code : Op} {j : Fin (V+1)}
    (prg : ProgramAt p V d rank child j code)
    (hp : RawEndpoint.Bounded p) (wide : 12 ≤ V)
    (fits : formulaRank (translate p) + 1 ≤ V)
    (point : j.val = rank+2) (sub : child+2 ≤ V)
    (cost : last V (cutCost d 18 + 11) + 1 ≤ bill B)
    (hm : Two.Pays m B) :
    ∃ n, n < m ∧ witnessed p n := by
  have ok : rank+2 ≤ V := by omega
  have eq : j = ⟨rank+2,by omega⟩ := Fin.ext point
  obtain ⟨s,ready⟩ := prepareFunded hm ok sub cost
  rw [← eq] at ready
  apply Clock.witness (C := fun t => Services tables t j rank child (cutCost d 18)) hp wide fits ready.1 ready.2
  · intro u t fs services rows
    exact services.keep rows
  · intro t E keep money services k caller
    exact ⟨code,[k],prg _ t E keep money services k caller⟩

open CutoffCompactness ScopeCalculus
open WholenessProof (lang)
variable {T : Theory lang} {L : Nat}

namespace FiniteTest
open private programAt from Q5Bounds.Q5.Lower.FiniteReflection

theorem boundForFunded {R : GuardedInput.Relation}
    (h : Two.Pays m B) (len : L ≤ B) (pr : ProgramFor R L)
    (ar : Arithmetic R) (rankTest : formulaRank (GuardedInput.statement R) + 12 ≤ capCost L)
    (correct : ∀ {p : Matrix}, RawEndpoint.Bounded p → ∀ D : Request T p, proofSize D ≤ L →
      ∀ n, GuardedInput.holds R n (ProofCode.input D) → witnessed p n) :
    WitnessBound T m L := by
  intro p hp D short
  obtain ⟨_,_,_,_,wide,rank,entry,sub,cost,prg⟩ :=
    programAt pr ar rankTest hp D short (correct hp D short)
  exact prg.witnessFunded hp wide rank entry sub (below_bill len le_rfl cost) h

end FiniteTest

namespace Fixed
open GuardedInput (Relation statement holds)
open Replay (localLimit)
variable {a : Sentence language} {R : Relation}

theorem boundFunded (h : Two.Pays m B) (len : L ≤ B)
    (test : Reads T R) (ready : FiniteTest.Install a L)
    (D : Proof a R) (small : RawKernel.cost D ≤ localLimit L - 6) :
    WitnessBound T m L :=
  FiniteTest.boundForFunded h len (FiniteTest.install_reply ready D small) test.1
    (width D small) (fun hp E _ => test.2 hp E)

end Fixed
end Q5Bounds.Q5.Lower

namespace Q5Bounds.Frontend.Source.Forcing.Realize.Critical
open Q5Bounds.Q5 Q5Bounds.Q5.Lower
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive

variable {k m : Nat}

set_option exponentiation.threshold 512 in
theorem positiveBudget {B : Nat} (h : Two.Pays m B) (rise : allowance ≤ B)
    (small : k + 5 ≤ allowance) (valid : Deduction context conclusion k k) :
    WitnessBound ZFCsuperTwo m B := by
  have room : 5960 ≤ allowance := by decide
  obtain ⟨D,paid⟩ := boundedScript (small.trans rise) (room.trans rise) valid
  intro p hp
  exact Fixed.boundFunded h le_rfl
    ⟨MoveDynamicNumericalExit.translatedArithmetic _ (MatrixEval.shape MatrixEval.reject).arithmetic,
      MatrixEval.answers MatrixEval.reject_safe⟩ (install _) D paid hp

theorem positiveFunded (h : Two.Funded m) (small : k + 5 ≤ allowance)
    (valid : Deduction context conclusion k k) :
    WitnessBound ZFCsuperTwo m symbolLimit :=
  positiveBudget h allowance_le_limit small valid

#print axioms positiveBudget
#print axioms positiveFunded
end Q5Bounds.Frontend.Source.Forcing.Realize.Critical
