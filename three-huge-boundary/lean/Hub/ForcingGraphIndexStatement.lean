import Hub.ForcingGraphIndexScope
import Hub.ForcingMeasureRegistryUnique

-- BEGIN Q5Bounds.Q5.Lower.Frontend.ForcingGraphIndexStatement
section


/-! Packing the two chosen ranks, graph facts and stage deductions into the
actual two-witness part of the finite reflection argument. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early
open Q5Bounds.Q5 Q5Bounds.Q5.Lower
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Source (Deduction)
open Source.Forcing.Realize.Critical
open CodeInduction CodeInduction.Quot
open RawAccessibleNames (guard)
open Proof
open RawUnion (Idx lower)
open Uniform (inputScope)
open Graph (C up)
open GraphKit (ambient depth Clause levelFormula stageAbove boundedStage)
open ForcedFinish.Link.Accept.Natural (ambientCost)
open ForcedFinish.Link (both)
open VonNeumannArithmetic (entry andF)
open Force (K)
open Stored (H D J imageOf six)
open GraphKit.Premise (aboveOmega)
open RawCollect (guardRank)
open Source.Forcing.Realize (dcStage)
variable {F : Ctx} {Γ : Assumptions F} {d h k n : Nat}
  {a c t : Idx F}

namespace Index
open GraphKit (rankFormula)
open SetArithmetic (two)
open private Stored.guardedForall from Q5Bounds.Q5.Lower.Frontend.ForcingGraphFunction
open private Stored.grow from Hub.ForcingGraphEntrySet
variable {G : Ctx} {x y u v e b : Idx F}

private structure Paid (P : Form frame) (d : Nat) : Prop where
  make : formulaRank P ≤ 4000 → D scope P d

private theorem takeFact {P : Form frame} (p : D scope P d) : Paid P d := ⟨fun _ => p⟩

private theorem join {P Q : Form frame} (a : Paid P d) (b : Paid Q h) :
    Paid (P.conj Q) (max d h + 2) := by
  refine ⟨fun price => ?_⟩
  rw [formulaRank] at price
  obtain ⟨p,q⟩ := max_le_iff.mp price
  apply ((a.make p).andI (b.make q)).enlarge _ (by omega)
  simp only [formulaRank,K]; omega

structure Boundary : Prop where
  below : D scope (mem kappa (arrive W)) (ceiling+2000)
  high : D scope (mem lambda (arrive R)) (ceiling+2000)
  edge : D scope (Stored.J2 (arrive E) kappa lambda) (ceiling+2000)

structure SegmentFacts : Prop where
  compare : D scope (Stored.axisLaw frame) ceiling
  cut : D scope (boundLaw (arrive W) lambda) ceiling
  stage : D scope (atGraph kappa dcStage) (ceiling+5000)
  level : D scope (levelLaw (arrive L) kappa) ceiling
  infinity : D scope (atGraph kappa aboveOmega) ceiling

theorem statement (r : Existence) (v : Boundary) (f : SegmentFacts) : Ranks := by
  have names := join (takeFact hW) (join (takeFact hK) (join (takeFact hT) (takeFact hL)))
  have bounds := join (takeFact f.cut) (join (join (takeFact wr) (takeFact f.compare))
      (join (takeFact v.below) (takeFact v.high)))
  have ranks := join (takeFact v.edge) (join (takeFact f.stage) (join (takeFact f.level)
      (join (takeFact fixed) (takeFact f.infinity))))
  exact close r (((join names (join bounds ranks)).make (priceDescription ..)).enlarge
    le_rfl (by decide))

end Index
end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early
end
end
-- END Q5Bounds.Q5.Lower.Frontend.ForcingGraphIndexStatement

-- BEGIN Q5Bounds.Q5.Lower.Frontend.ForcingGraphIndexTable
section



/-! The images of the ranks come from the registered graph of the rank
function. No simultaneous choice of the two outputs is needed. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early
open Q5Bounds.Q5 Q5Bounds.Q5.Lower
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Source (Deduction)
open Source.Forcing.Realize.Critical
open CodeInduction CodeInduction.Quot
open RawAccessibleNames (guard)
open Proof
open RawUnion (Idx lower)
open Uniform (inputScope)
open Graph (C up)
open GraphKit (ambient depth Clause levelFormula stageAbove boundedStage)
open ForcedFinish.Link.Accept.Natural (ambientCost)
open ForcedFinish.Link (both)
open VonNeumannArithmetic (entry andF)
open Force (K)
open Stored (H D J imageOf six)
open GraphKit.Premise (aboveOmega)
open RawCollect (guardRank)
open Source.Forcing.Realize (dcStage)
variable {F : Ctx} {Γ : Assumptions F} {d h k n : Nat}
  {a c t : Idx F}

namespace Index
open GraphKit (rankFormula)
open SetArithmetic (two)
open private Stored.guardedForall from Q5Bounds.Q5.Lower.Frontend.ForcingGraphFunction
open private Stored.grow from Hub.ForcingGraphEntrySet
variable {G : Ctx} {x y u v e b : Idx F}

open private Stored.readAll Stored.readImp from Q5Bounds.Q5.Lower.Frontend.ForcingGraphFunction
open private Stored.readMember Stored.readExists from Hub.ForcingGraphDownBase
open Measure.Pinned (binary registered)
open SetArithmetic (rename)
open Force (Pf get)

private def slots : Fin 7 → Idx frame :=
  Fin.cases (arrive E) (six (arrive W) (arrive R) (arrive L) target kappa lambda)
private def localInputs : List (HF.Formula 7) :=
  [rename Fin.elim0 (univalent rankFormula), registered 0 (.move rankFormula),
    registered 0 (.reflect rankFormula), total 0 2, covered 0 2,
    registered 0 (.move (.mem 0 1 : HF.Formula 2)), canopy 0 1 2, VonNeumannArithmetic.threeStep 0 3 4, .mem 4 2,
    binary rankFormula 5 3, binary rankFormula 6 4]
private def theory := localInputs ++ Stored.theory 7

def Unique : Prop := D scope (ambient (univalent rankFormula) Fin.elim0) ceiling

private theorem supply (u : Unique) : Stored.S scope slots theory ceiling := by
  have v : ∀ i, H scope (slots i) ceiling := Fin.cases (Stored.grow prior.graph)
    (Fin.cases hW <| Fin.cases (Stored.grow prior.region) <| Fin.cases hL <| Fin.cases hY <|
      Fin.cases hK <| Fin.cases hT fun i => i.elim0)
  have s := Stored.init eqLaws (d:=ceiling) (by decide) slots v
  refine ⟨v,?_⟩
  intro p hp
  rcases List.mem_append.mp hp with h|h
  · rw [Line.read_ambient]
    simp only [localInputs,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · rw [Local.ambientRename,
        show (nm ∘ slots) ∘ (Fin.elim0 : Fin 0 → Fin 7) = Fin.elim0 from funext fun i => i.elim0]
      exact u
    · rw [registered,Local.ambientRename]; exact saved ranksRegistered.move
    · rw [registered,Local.ambientRename]; exact saved (Stored.grow ranksRegistered.pull)
    · rw [total,Measure.Pinned.image,Stored.readAll,Stored.readImp,Stored.readMember,
        Stored.readExists,Stored.readEntry]
      exact Stored.grow prior.domain
    · rw [covered,Measure.Pinned.image,Stored.readAll,Stored.readImp,Stored.readMember,
        Stored.readExists,Stored.readEntry]
      exact Stored.grow prior.inside
    · rw [registered,Local.ambientRename]; exact Stored.grow prior.tests.relate
    · rw [Stored.readCanopy]; exact wr
    · rw [Stored.readStep]; exact ly
    · exact yr
    · rw [binary,Local.ambientRename,SetArithmetic.two_map]; exact kL
    · rw [binary,Local.ambientRename,SetArithmetic.two_map]; exact tY
  · exact s.facts _ h

theorem boundary (u : Unique) : Boundary := by
  have eq : Order.EqEnv theory :=
    (Stored.env 7).weaken fun _ i => List.mem_append_right _ i
  have A : FunctionAt theory 0 rankFormula := ⟨eq,(by decide +kernel),
    (get (.head _)),(get (.tail _ (.head _))),(get (.tail _ (.tail _ (.head _))))⟩
  have r := A.doubleRanks (W:=1) (R:=2) (x:=3) (y:=4) (u:=5) (v:=6)
    (get (.tail _ (.tail _ (.tail _ (.head _)))))
    (get (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
    (get (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))
    (get (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))
    (get (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))
    (get (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))
    (get (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))
    (get (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))
  have s := supply u
  have v := r.1.transport le_rfl s
  have b := r.2.1.transport le_rfl s
  have c := r.2.2.transport le_rfl s
  rw [Line.read_ambient,Stored.readStep] at v
  rw [Line.read_ambient] at b c
  exact ⟨Stored.grow b,Stored.grow c,Stored.grow v⟩

end Index
end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early
end
end
-- END Q5Bounds.Q5.Lower.Frontend.ForcingGraphIndexTable
