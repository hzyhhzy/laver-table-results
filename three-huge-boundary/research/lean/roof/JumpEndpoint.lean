import Two.Endpoint
noncomputable section
namespace Q5Bounds.Q5.Lower
open FiniteTable LaverWA0
open MovePullFunding (Base)

def Two.FundedAt (m l : Nat) : Prop :=
  ∀ {n s : Nat}, n ≤ bill l → 2 ≤ s → s < n → Third.DiagramU tables m n s

variable {m V d rank child l : Nat}

theorem prepareBig (hm : Two.FundedAt m l) (wide : rank+2 ≤ V) (sub : child+2 ≤ V)
    (cost : last V (d+11) + 1 ≤ bill l) :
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

theorem ProgramAt.witnessBig {code : Op} {j : Fin (V+1)}
    (prg : ProgramAt p V d rank child j code)
    (hp : RawEndpoint.Bounded p) (wide : 12 ≤ V)
    (fits : formulaRank (translate p) + 1 ≤ V)
    (point : j.val = rank+2) (sub : child+2 ≤ V)
    (cost : last V (cutCost d 18 + 11) + 1 ≤ bill l)
    (hm : Two.FundedAt m l) :
    ∃ n, n < m ∧ witnessed p n := by
  have ok : rank+2 ≤ V := by omega
  have eq : j = ⟨rank+2,by omega⟩ := Fin.ext point
  obtain ⟨s,ready⟩ := prepareBig hm ok sub cost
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
open private Q5Bounds.Q5.Lower.below_bill from Q5Bounds.Q5.Lower.Epsilon
open private programAt from Q5Bounds.Q5.Lower.FiniteReflection

theorem boundForBig {R : GuardedInput.Relation}
    (h : Two.FundedAt m l) (len : L ≤ l) (pr : ProgramFor R L)
    (ar : Arithmetic R) (rankTest : formulaRank (GuardedInput.statement R) + 12 ≤ capCost L)
    (correct : ∀ {p : Matrix}, RawEndpoint.Bounded p → ∀ D : Request T p, proofSize D ≤ L →
      ∀ n, GuardedInput.holds R n (ProofCode.input D) → witnessed p n) :
    WitnessBound T m L := by
  intro p hp D short
  obtain ⟨_,_,_,_,wide,rank,entry,sub,cost,prg⟩ :=
    programAt pr ar rankTest hp D short (correct hp D short)
  exact prg.witnessBig hp wide rank entry sub (Q5Bounds.Q5.Lower.below_bill len le_rfl cost) h

end FiniteTest

namespace Fixed
open GuardedInput (Relation statement holds)
open Replay (localLimit)
variable {a : Sentence language} {R : Relation}

theorem boundBig (h : Two.FundedAt m l) (len : L ≤ l)
    (test : Reads T R) (ready : FiniteTest.Install a L)
    (D : Proof a R) (small : RawKernel.cost D ≤ localLimit L - 6) :
    WitnessBound T m L :=
  FiniteTest.boundForBig h len (FiniteTest.install_reply ready D small) test.1
    (width D small) (fun hp E _ => test.2 hp E)

end Fixed
end Q5Bounds.Q5.Lower

namespace Q5Bounds.Frontend.Source.Forcing.Realize.Critical
open Q5Bounds.Q5 Q5Bounds.Q5.Lower
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive

variable {k m l : Nat}

set_option exponentiation.threshold 512 in
theorem positiveBig (h : Two.FundedAt m l) (rise : allowance ≤ l) (small : k + 5 ≤ allowance)
    (valid : Deduction context conclusion k k) :
    WitnessBound ZFCthreeHuge m l := by
  have room : 5960 ≤ allowance := by decide
  obtain ⟨D,paid⟩ := boundedScript (small.trans rise) (room.trans rise) valid
  intro p hp
  exact Fixed.boundBig h le_rfl
    ⟨MoveDynamicNumericalExit.translatedArithmetic _ (MatrixEval.shape MatrixEval.reject).arithmetic,
      MatrixEval.answers MatrixEval.reject_safe⟩ (install _) D paid hp

#print axioms positiveBig
end Q5Bounds.Frontend.Source.Forcing.Realize.Critical
