import Hub.ForcingGraphIndexScope
import Hub.ForcingGraphIndexNewLevel
import Hub.ForcingHierarchyTable
import Hub.CodeComposeRank
import Hub.ForcingCheckLowRules
import Q5Bounds.Q5.Lower.Frontend.ForcingGraphIndexClosedInput
import Hub.CodeInitialRegularMove
import Hub.CodeInitialFour

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeInitialRawSection
section


/-! # A single seven-name assignment for the stage and regularity deductions

Use the original guard and entry deductions before they were enlarged to
the rank computation's ceiling. This leaves room for a further transport.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early
open Q5Bounds.Q5 Q5Bounds.Q5.Lower
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open CodeInduction CodeInduction.Quot
open Proof
open RawUnion (Idx)
open Graph (up)
open Stored (H D J)
open private Stored.grow from Hub.ForcingGraphEntrySet
open private Stored.putMember from Hub.ForcingGraphGapDomain
namespace Index
open private keepJ keepFixed from Hub.ForcingGraphIndexScope
namespace DC

def seven : Fin 7 → Idx frame :=
  Fin.cases (arrive E) (Fin.cases (arrive W) (Fin.cases (arrive R) (Fin.cases (arrive L)
    (SetArithmetic.three target kappa lambda))))

private theorem shortGuard {x : Idx env} (h : H Early.scope x 200) :
    H scope (arrive x) (2^253+2^243) :=
  Stored.grow (((((h.lift .raw).weaken Third.law).lift .raw).weaken (ranked (up L))).lift .raw
    |>.weaken (ranked (up Third.Y)))

private theorem shortY : H scope target 100000 :=
  Stored.grow ((((Third.live.lift .raw).weaken (ranked (up L))).lift .raw).weaken (ranked (up Third.Y)))

theorem liveSeven : ∀ i, H scope (seven i) (2^253+2^243) := by
  have hk := ((readRank (P:=Third.scope) (up L)).1.lift .raw).weaken (ranked (up Third.Y))
  have ht := (readRank (P:=leftCtx) (up Third.Y)).1
  exact Fin.cases (Stored.grow prior.graph) (Fin.cases (shortGuard liveW) <|
    Fin.cases (Stored.grow prior.region) <| Fin.cases (shortGuard liveL) <|
    Fin.cases (Stored.grow shortY) <| Fin.cases (Stored.grow hk) <|
    Fin.cases (Stored.grow ht) fun i => i.elim0)

theorem shortWr : D scope (Stored.JC (arrive E) (arrive W) (arrive R)) (2^253+2^243) :=
  Stored.grow (Stored.keepCanopy (Stored.keepCanopy (Stored.keepCanopy Early.arrow)))

theorem shortLy : D scope (Stored.J2 (arrive E) (arrive L) target) (2^253+2^243) :=
  Stored.grow (Stored.keepStep (Stored.keepStep Third.arrow))

theorem shortYr : D scope (mem target (arrive R)) (2^253+2^243) := by
  have a : D scope (lit target (arrive R)) 100002 :=
    Stored.grow ((((Third.literal.lift .raw).weaken (ranked (up L))).lift .raw).weaken (ranked (up Third.Y)))
  exact Stored.grow (Stored.putMember a (Stored.reflexive eqLaws (by decide) shortY))

theorem shortFixed : D scope (fixedLaw (arrive E) (arrive L)) (2^253+2^243) :=
  Stored.grow (keepFixed (keepFixed (keepFixed firstFixed)))

theorem shortK : D scope (value kappa (arrive L)) (2^253+2^243) := by
  have h := ((readRank (P:=Third.scope) (up L)).2.lift .raw).weaken (ranked (up Third.Y))
  rw [Compose.weaken,value,binaryMap] at h
  exact Stored.grow h

theorem shortT : D scope (value lambda target) (2^253+2^243) :=
  Stored.grow (readRank (P:=leftCtx) (up Third.Y)).2

end DC
end Index
end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeInitialRawSection

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeInitialRawUpper
section



/-! # Reindex the level computation in the seven-name context

The earlier level argument used the two names L and its rank. Send those
slots to 3 and 5. All its input formulas then read exactly as before.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC
open LaverWA0
open CodeInduction CodeInduction.Quot
open SetArithmetic (rename two)
open Force (get)
open Order.Compose.Enclose (Upper)
open private Stored.grow from Hub.ForcingGraphEntrySet
open private inputs frameTheory sites proofInputs
  from Hub.ForcingGraphIndexNewLevel

private theorem originalUpper : Upper frameTheory 0 := by
  have eq : Order.EqEnv frameTheory :=
    (Stored.env 2).weaken fun _ i => List.mem_append_right _ i
  exact ⟨eq,
    get (.head _),
    get (.tail _ (.head _)),
    get (.tail _ (.tail _ (.head _))),
    get (.tail _ (.tail _ (.tail _ (.head _)))),
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))),
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))),
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))⟩

theorem rawUpper :
    ∃ Θ : List (HF.Formula 7), Θ.length ≤ 128 ∧ (∀ p ∈ Θ, price p ≤ Force.K) ∧
    Stored.S scope seven Θ (2^253+2^243) ∧ Upper Θ 3 := by
  let f := two (3 : Fin 7) 5
  let Θ := frameTheory.map (rename f)
  have i : Force.extend f frameTheory Θ := fun _ h => List.mem_map_of_mem h
  refine ⟨Θ,by decide,by decide +kernel,⟨liveSeven,?_⟩,originalUpper.map i⟩
  intro p hp
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
  have eq : (nm ∘ seven) ∘ f = nm ∘ sites :=
    funext (Fin.cases rfl (Fin.cases rfl fun j => j.elim0))
  rw [Line.read_rename,eq]
  exact Stored.grow ((proofInputs firstTrans levelUniqueLow singleUniqueLow).facts q hq)

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeInitialRawUpper

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeInitialRawOrd
section





/-! # Supplying both ordinal rank laws in the same seven-slot context

Transport the closed induction proof first. The rank laws then need no
free representatives when installed in the seven-slot assignment.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC
open Q5Bounds.Q5 Q5Bounds.Q5.Lower
open LaverWA0 CutoffCompactness ScopeCalculus MoveLive
open CodeInduction CodeInduction.Quot
open GraphKit (ambient)
open RawUnion (Idx)
open Order.Compose
open SetArithmetic (rename)
open private Stored.grow from Hub.ForcingGraphEntrySet
open private rankLaws rankEnv rankInputs from Hub.ForcingHierarchyTable

private theorem rankIdentity :
    Stored.D scope (ambient (.all (Rho.F 0)) Fin.elim0) (2^253+6150) := by
  let X := Order.closed 0 (Line.Ground.inductionF (Rho.F 0))
  have supply : Stored.S scope (Fin.elim0 : Fin 0 → Idx frame) (X :: rankLaws)
      (2^253+4650) := by
    refine ⟨rankInputs.live, ?_⟩
    intro p hp
    rcases List.mem_cons.mp hp with rfl|h
    · rw [show X = Order.closed 0 _ from rfl, Order.closed,Line.read_rename,Line.read_ambient,
        show (nm ∘ (Fin.elim0 : Fin 0 → Idx frame)) ∘
          (Fin.elim0 : Fin 0 → Fin 0) = Fin.elim0 from funext fun i => i.elim0]
      have i := Hierarchy.inductionGround (Rho.F 0) ((Rho.fSize _).trans (by decide))
      exact atRanks (i.enlarge (by decide) le_rfl)
    exact rankInputs.facts p h
  have law := Rho.fixed Rho.fixedPoint Rho.contained (rankEnv.push X)
    (.tail _ (.tail _ (.head _))) (.head _)
  have h := law.transport le_rfl supply
  rw [Line.read_ambient,show (nm ∘ (Fin.elim0 : Fin 0 → Idx frame)) = Fin.elim0
    from funext fun i => i.elim0] at h
  exact h

theorem rawOrd : ∃ Θ : List (HF.Formula 7), Θ.length ≤ 128 ∧ (∀ p ∈ Θ, price p ≤ Force.K) ∧
    Stored.S scope seven Θ (2^253+2^243) ∧
    Force.Pf Θ (.all (Rho.value 0)) 0 ∧ Force.Pf Θ (.all (Rho.F 0)) 0 := by
  let laws : List (HF.Formula 7) :=
    [Order.closed 7 (.all (Rho.value 0)), Order.closed 7 (.all (Rho.F 0))]
  refine ⟨laws,by decide,by decide +kernel, ⟨liveSeven, ?_⟩, ?_, ?_⟩
  · intro p hp
    simp only [laws,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl|rfl
    · rw [Order.closed,Line.read_rename,Line.read_ambient,
        show (nm ∘ seven) ∘ (Fin.elim0 : Fin 0 → Fin 7) = Fin.elim0
          from funext fun i => i.elim0]
      exact Stored.grow rankOrdinal
    · rw [Order.closed,Line.read_rename,Line.read_ambient,
        show (nm ∘ seven) ∘ (Fin.elim0 : Fin 0 → Fin 7) = Fin.elim0
          from funext fun i => i.elim0]
      exact Stored.grow rankIdentity
  · have v : Force.Pf laws (Order.closed 7 (.all (Rho.value 0))) 0 := Force.get (.head _)
    rw [Order.closed,rename,Rho.renValue] at v
    exact v
  · have i : Force.Pf laws (Order.closed 7 (.all (Rho.F 0))) 0 := Force.get (.tail _ (.head _))
    rw [Order.closed,rename,Rho.renF] at i
    exact i

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeInitialRawOrd

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeInitialRawFunctions
section




/-! # Rank, level and singleton at the same seven names

Each block supplies uniqueness in the ambient structure and the two
registered tests at graph slot zero. The three blocks share the original
assignment and the same equality laws.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC
open Q5Bounds.Q5 Q5Bounds.Q5.Lower
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Source.Forcing.Realize.Critical
open CodeInduction CodeInduction.Quot
open GraphKit (depth rankFormula levelFormula singleFormula)
open SetArithmetic (rename)
open Measure.Pinned (registered)
open Force (get)
open private Stored.grow from Hub.ForcingGraphEntrySet
open private activate from Q5Bounds.Q5.Lower.Frontend.ForcingGraphIndexClosedInput

private def functionLaws (P : HF.Formula 2) : List (HF.Formula 7) :=
  [rename Fin.elim0 (univalent P), registered 0 (.move P), registered 0 (.reflect P)]

private theorem atSeven {P : HF.Formula 2} (r : AvailableFunction P) (u : TightAt P) :
    Stored.S scope seven (functionLaws P) (2^253+2^243) := by
  refine ⟨liveSeven,?_⟩
  intro p hp
  rw [Line.read_ambient]
  simp only [functionLaws,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl|rfl
  · rw [Local.ambientRename, show (nm ∘ seven) ∘ (Fin.elim0 : Fin 0 → Fin 7) =
      Fin.elim0 from funext fun i => i.elim0]
    exact Stored.grow u
  · rw [registered,Local.ambientRename]
    exact Stored.grow (activate r.move)
  · rw [registered,Local.ambientRename]
    exact Stored.grow (activate (Stored.grow r.pull))

private theorem fromLaws {P : HF.Formula 2} {Θ : List (HF.Formula 7)}
    (eq : Order.EqEnv Θ) (sz : depth P ≤ 574)
    (inc : ∀ p ∈ functionLaws P, p ∈ Θ) : FunctionAt Θ 0 P :=
  ⟨eq,sz,get (inc _ (.head _)),get (inc _ (.tail _ (.head _))),
    get (inc _ (.tail _ (.tail _ (.head _))))⟩

theorem rawFunctions : ∃ Θ : List (HF.Formula 7), Θ.length ≤ 128 ∧ (∀ p ∈ Θ, price p ≤ Force.K) ∧
    Stored.S scope seven Θ (2^253+2^243) ∧
    FunctionAt Θ 0 rankFormula ∧ FunctionAt Θ 0 levelFormula ∧ FunctionAt Θ 0 singleFormula := by
  let Θ := (functionLaws rankFormula ++ functionLaws levelFormula ++
    functionLaws singleFormula) ++ Stored.theory 7
  have eq : Order.EqEnv Θ := (Stored.env 7).weaken (fun _ h => List.mem_append_right _ h)
  refine ⟨Θ,by decide,by decide +kernel, ⟨liveSeven,?_⟩, fromLaws eq (by decide +kernel) ?_,
    fromLaws eq (by decide +kernel) ?_, fromLaws eq (by decide +kernel) ?_⟩
  · intro p hp
    rcases List.mem_append.mp hp with h|h
    · rcases List.mem_append.mp h with t|t
      · rcases List.mem_append.mp t with i|i
        · exact (atSeven ranksRegistered rankTight).facts p i
        · exact (atSeven levelsRegistered levelUniqueLow).facts p i
      · exact (atSeven singletonRegistered singleUniqueLow).facts p t
    · exact (Stored.init eqLaws (by decide) seven liveSeven).facts p h
  · exact fun _ h => List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ h))
  · exact fun _ h => List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ h))
  · exact fun _ h => List.mem_append_left _ (List.mem_append_right _ h)

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeInitialRawFunctions

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeInitialRawAccess
section




/-! # All graph inputs needed at the two ranks -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC
open Q5Bounds.Q5 Q5Bounds.Q5.Lower
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Source.Forcing.Realize.Critical
open CodeInduction.Quot
open CodeInduction
open RawUnion (Idx)
open Graph (up)
open GraphKit (ambient rankFormula levelFormula singleFormula Clause)
open GraphKit.Premise (atIndex)
open RawAccessibleNames (guard)
open Measure.Pinned (binary registered)
open VonNeumannArithmetic (entry andF functional)
open SetArithmetic (rename two)
open Force (Pf K get)
open Order.Compose (sub)
open Stored (D)
open private Stored.grow from Hub.ForcingGraphEntrySet

open private Stored.readAll Stored.readImp from Q5Bounds.Q5.Lower.Frontend.ForcingGraphFunction
open private Stored.readMember Stored.readExists from Hub.ForcingGraphDownBase
open private activate from Q5Bounds.Q5.Lower.Frontend.ForcingGraphIndexClosedInput

abbrev Shared (Θ : List (HF.Formula 7)) :=
  Stored.S scope seven Θ (2^253+2^243)

theorem Shared.append {Θ Ψ : List (HF.Formula 7)}
    (t : Shared Θ) (u : Shared Ψ) : Shared (Θ ++ Ψ) := by
  refine ⟨t.live,?_⟩
  intro p hp
  exact (List.mem_append.mp hp).elim (t.facts p) (u.facts p)

private def relations : List (HF.Formula 7) :=
  [covered 0 2,registered 0 (.move (.mem 0 1 : HF.Formula 2)),
   canopy 0 1 2,VonNeumannArithmetic.threeStep 0 3 4,sub 1 4,fixedOn 0 3,total 0 2,.mem 4 2,
   binary rankFormula 5 3,binary rankFormula 6 4,
   atIndex GraphKit.Premise.downward 0, atIndex (functional 0) 0,
   atIndex (Binary.law GraphKit.Orders.badF) 2]

private theorem basic : Shared relations := by
  refine ⟨liveSeven,?_⟩
  intro p hp
  rw [Line.read_ambient]
  simp only [relations,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · rw [covered,Measure.Pinned.image,Stored.readAll,Stored.readImp,Stored.readMember,
      Stored.readExists,Stored.readEntry]
    exact Stored.grow prior.inside
  · rw [registered,Local.ambientRename]; exact Stored.grow prior.tests.relate
  · rw [Stored.readCanopy]; exact shortWr
  · rw [Stored.readStep]; exact shortLy
  · have i := belowImage
    rw [show two (nm (arrive W)) (nm target) = nm ∘ two (arrive W) target
        from (SetArithmetic.two_map ..).symm] at i
    rw [sub,Stored.readAll,Stored.readImp,Stored.readMember,Stored.readMember] at i ⊢
    exact Stored.grow i
  · rw [fixedOn,Stored.readAll,Stored.readImp,Stored.readMember,Stored.readEntry]
    exact shortFixed
  · rw [total,Measure.Pinned.image,Stored.readAll,Stored.readImp,Stored.readMember,
      Stored.readExists,Stored.readEntry]
    exact Stored.grow prior.domain
  · exact shortYr
  · rw [binary,Local.ambientRename,SetArithmetic.two_map]; exact shortK
  · rw [binary,Local.ambientRename,SetArithmetic.two_map]; exact shortT
  · rw [atIndex,Local.ambientRename]; exact Stored.grow prior.tests.lower
  · rw [atIndex,Local.ambientRename]
    exact Stored.grow (activate (q:=functional 0) (Stored.grow Stored.quotientFunctional))
  · rw [atIndex,Local.ambientRename]; exact Stored.grow Binary.regularityTest

private theorem moves : Shared (Initial.ops.map (registered 0)) := by
  refine ⟨liveSeven,?_⟩
  intro p hp
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
  rw [Line.read_ambient,registered,Local.ambientRename]
  exact Stored.grow (activate (Initial.initialLaw q hq))

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeInitialRawAccess
