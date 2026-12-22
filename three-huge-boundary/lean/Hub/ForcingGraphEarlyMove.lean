import Hub.ForcingGraphGapLift
import Hub.CodeQuotMergeEdge

-- BEGIN Q5Bounds.Q5.Lower.Frontend.ForcingGraphEarlyMove
section


/-! # Transport of a raw section under two edges
The result of the first edge need not be the designated representative
of the next level. Transport proves its defining law, which suffices for
quotient equality. -/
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

open private TestScope.move from Hub.ForcingGraphDownBase
open private Local.substAll from Hub.Domain
open private fwd from Hub.CodeCoordBase
open GraphKit (Two levelPattern)
open GraphSetup (names)

private def args (x y : Idx F) : Actual Two F :=
  VariableSubstitution.cons (nm x) (VariableSubstitution.cons (nm y) VariableSubstitution.empty)

private theorem typed (x y : Idx F) :
    inst levelPattern (args x y) = sectionAt x y := by
  erw [levelPattern,Local.substAll]
  apply congrArg (Formula.forallFreeTop (σ := language) Kind.raw)
  let t : Actual (.raw :: Two) (.raw :: F) :=
    VariableSubstitution.liftFree (σ := language) Kind.raw (args x y)
  exact congrArg₂ Formula.iff rfl (congrArg₂ Formula.conj rfl (subst_guard top t))

theorem carrySection {ι : VariableRenaming names F} {x y s t : Idx F}
    (h : TestScope Γ ι (118 + d)) (hd : d ≤ 6)
    (first : Deduction Γ (edge (.fvar (ι .here)) (nm x) (nm y)) 5961 200)
    (second : Deduction Γ (edge (.fvar (ι .here)) (nm s) (nm t)) 5961 200)
    (law : Deduction Γ (sectionAt x s) 16000 200) :
    Deduction Γ (sectionAt y t) 16000 500 := by
  have step := TestScope.move h (r:=5961) (h:=200) (P:=levelPattern)
    (closed := fun i => by cases i with | there j => cases j with | there k => cases k)
    (Local.inLevel (.tail _ (.head _))) (args x s) (args y t)
    (fun i => by cases i with | there j => cases j with | there k => cases k)
  have all : ∀ i : Variable Two .raw,
      Deduction Γ (edge (.fvar (ι .here)) (args x s i) (args y t i)) 5961 200 := by
    intro i
    cases i with
    | here => exact first
    | there j => cases j with
      | here => exact second
      | there k => cases k
  have m := step all
  rw [typed,typed] at m
  apply ((fwd m).mp law).enlarge _ (by
    change max 200 (max (118 + d + 2 * 4 + 1) 200 + 2 + 1) + 1 ≤ 500
    omega)
  have low (x y : Idx (.raw :: F)) : formulaRank (lower x y) = 0 := rfl
  simp only [sectionAt,formulaRank_all,formulaRank,Graph.litRank,guardRank,low]; decide

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early
end
end
-- END Q5Bounds.Q5.Lower.Frontend.ForcingGraphEarlyMove

-- BEGIN Q5Bounds.Q5.Lower.Frontend.ForcingGraphEarlyAgree
section



/-! # Sections at a common boundary agree in the quotient
The literal members agree pointwise. Each serves as its own representative
on the other side. The extension lemma combines these two inclusions. -/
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

open private fwd from Hub.CodeCoordBase

private theorem column (x y c : Idx F)
    (u : Deduction Γ (sectionAt x c) 16000 500)
    (v : Deduction Γ (sectionAt y c) 16000 500)
    (diagonal : Deduction (liftHyps .raw Γ) (ep .here .here) 16000 14000) :
    Deduction Γ (col x y) 16000 14010 := by
  let P := lit (.here : Idx (.raw :: F)) (up x)
  have p : Deduction (P :: liftHyps .raw Γ) P 0 0 := .hyp .here
  unfold sectionAt at u v
  have a := fwd ((Local.Owner.opened u).weaken P)
  have b := ((Local.Owner.opened v).weaken P).backward
  have w : Deduction (P :: liftHyps .raw Γ) (lit .here (up y)) 16000 14001 :=
    (b.mp (a.mp p)).enlarge (by
      have low (x y : Idx (.raw :: F)) : formulaRank (lower x y) = 0 := rfl
      simp only [formulaRank,Graph.litRank,guardRank,low]; decide) (by decide)
  apply (Quot.put w (diagonal.weaken _)).intro.allI.enlarge _ (by decide)
  have r := memRank (.here : Idx (.raw :: F)) (up y)
  simp only [P,formulaRank,Graph.litRank]; omega

theorem agree (x y c : Idx F) (pairs : Merge.pairs Γ 141)
    (len : F.length ≤ 99) (short : Γ.length ≤ 98)
    (u : Deduction Γ (sectionAt x c) 16000 500)
    (v : Deduction Γ (sectionAt y c) 16000 500) :
    Deduction Γ (ep x y) 16000 14012 := by
  have diag := Diagonal.reflexive .here (by simp only [List.length_cons]; omega)
    (Γ:=liftHyps .raw Γ) (by simp only [liftHyps,List.length_map]; omega)
    ((Compose.liftPairs .raw pairs).enlarge le_rfl (by decide))
  have m := Merge.byColumns x y pairs (by omega) short
  exact ((m.mp (column x y c u v diag)).mp (column y x c v u diag)).enlarge
    (by decide) (by decide)

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early
end
end
-- END Q5Bounds.Q5.Lower.Frontend.ForcingGraphEarlyAgree

-- BEGIN Q5Bounds.Q5.Lower.Frontend.ForcingGraphEarlyLive
section


/-! # Both newly chosen levels are hereditary
A literal member of either owner satisfies the guard by its membership
law. Accessibility introduction yields the guard for the owner itself. -/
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
open private Stored.guardedForall Stored.readAll Stored.fresh Stored.readImp
  from Q5Bounds.Q5.Lower.Frontend.ForcingGraphFunction

open Compose (rConj rIff)
open private Local.Owner.renameGuard from Hub.CodeOwnerNames

theorem rSection {G : Ctx} (ρ : VariableRenaming F G) (a c : Idx F) :
    (sectionAt a c).renameFree ρ = sectionAt (ρ a) (ρ c) := by
  rw [sectionAt,rename_forall,rIff,rConj,Local.Owner.renameGuard]
  rfl

theorem rLocated {G : Ctx} (ρ : VariableRenaming F G) (a c t : Idx F) :
    (located a c t).renameFree ρ = located (ρ a) (ρ c) (ρ t) := by
  rw [located,rConj,rSection]
  rfl

theorem firstHere : D scope (located L p r) 4 := by
  have a : Deduction middle first 0 0 := .hyp .here
  have d := (a.lift .raw).weaken second
  rw [Compose.weaken,first,rLocated] at d
  exact d.enlarge (by decide) (by decide)

theorem secondHere : D scope (located W w r) 4 :=
  (show Deduction scope second 0 0 from .hyp .here).enlarge (by decide) (by decide)

open private fwd from Hub.CodeCoordBase

private theorem hereditaryOwner {Δ : Assumptions F} (c t : Idx (.raw :: F)) :
    Deduction (located .here c t :: liftHyps .raw Δ) (guard top) 100 33 := by
  let Γ := located .here c t :: liftHyps .raw Δ
  have raw : Deduction Γ (located .here c t) 0 0 := .hyp .here
  apply Local.RankStep.guardI
  let X := Local.RankStep.child F
  have member : Deduction (X :: liftHyps .raw Γ)
      ((lower .here (up c)).conj (guard top)) 100 10 := by
    have s := fwd ((Local.Owner.opened raw.right).weaken X)
    apply (s.mp (.hyp .here)).enlarge _ (by decide)
    have low (x y : Idx (Kind.raw :: Kind.raw :: F)) : formulaRank (lower x y) = 0 := rfl
    have low₀ : formulaRank (lower (.here : Idx (Kind.raw :: F)) t) = 0 := rfl
    simp only [sectionAt,formulaRank_all,formulaRank,guardRank,Graph.litRank,low,low₀]; decide
  apply member.right.intro.allI.enlarge _ (by decide)
  have low : formulaRank (lower (.here : Idx (Kind.raw :: Kind.raw :: F)) (up c)) = 0 := rfl
  have price : formulaRank X = 0 := rfl
  simp only [formulaRank,guardRank,low,price]; decide

theorem liveW : H scope W 200 :=
  (hereditaryOwner (Δ:=middle) w r).enlarge (by decide) (by decide)

theorem liveL : H scope L 200 := by
  have x : Deduction middle (guard top) 100 33 := hereditaryOwner _ _
  apply ((x.lift .raw).weaken second).enlarge <;> decide +kernel

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early
end
end
-- END Q5Bounds.Q5.Lower.Frontend.ForcingGraphEarlyLive

-- BEGIN Q5Bounds.Q5.Lower.Frontend.ForcingGraphEarlyDomain
section


/-! # The two levels are literal members of the graph's domain
Their guards come from accessibility introduction. Their smallness marks
are the ones supplied by the two reflections at r. -/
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

open Compose (atRaw rIff rConj)

theorem levelR : Deduction scope (sectionAt R r) 16000 200 := by
  have a : Deduction Local.GraphDomain.scope Local.GraphDomain.packet 0 0 := .hyp .here
  have b : Deduction Local.GraphDomain.scope
      (sectionAt .here (up initialR)) 100 10 := a.left.enlarge (by decide +kernel) (by decide)
  have c := (b.lift .raw).weaken (roster classKey .here)
  rw [Compose.weaken,rSection] at c
  have d := ((c.lift .raw).weaken first)
  rw [Compose.weaken,rSection] at d
  have e := (d.lift .raw).weaken second
  rw [Compose.weaken,rSection] at e
  exact e.enlarge (by decide) (by decide)

theorem liveR : H scope R 200 := by
  have a : Deduction Local.GraphDomain.scope Local.GraphDomain.packet 0 0 := .hyp .here
  have b : H Local.GraphDomain.scope .here 10 :=
    a.right.left.enlarge (of_decide_eq_true rfl) (by decide)
  have c := (b.lift .raw).weaken (roster classKey .here)
  exact ((((c.lift .raw).weaken first).lift .raw).weaken second).enlarge le_rfl (by decide)

private theorem inR {x y : Idx env} (s : D scope (located x y r) 4) (h : H scope x 200) :
    D scope (lit x R) 300 := by
  have a := levelR
  unfold sectionAt at a
  have b := a.allE (nm x)
  rw [atRaw,rIff,rConj] at b
  have c : Deduction scope ((lower x r).conj (guard (nm x))) K 220 := by
    apply (s.left.andI h).enlarge _ (by decide)
    have low : formulaRank (lower x r) = 0 := rfl
    have low' : formulaRank (lower (.here : Idx (.raw :: env)) (up y)) = 0 := rfl
    simp only [sectionAt,formulaRank_all,formulaRank,Graph.litRank,guardRank,low,low',K]
    decide
  have u : Deduction scope ((lit x R).iff ((lower x r).conj (guard (nm x)))) 16000 201 :=
    b.enlarge (by decide +kernel) le_rfl
  apply (u.backward.mp c).enlarge _ (by decide)
  have low : formulaRank (lower x r) = 0 := rfl
  simp only [formulaRank,Graph.litRank,guardRank,low,K]; decide

theorem litL : D scope (lit L R) 300 := inR firstHere liveL
theorem litW : D scope (lit W R) 300 := inR secondHere liveW

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early
end
end
-- END Q5Bounds.Q5.Lower.Frontend.ForcingGraphEarlyDomain

-- BEGIN Q5Bounds.Q5.Lower.Frontend.ForcingGraphEarlyArrow
section




/-! # The actual graph sends the middle level to its domain
Choose a raw image of W, transport its membership law along w → r,
and use quotient equality only for the final graph entry. -/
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

open Stored
open private Stored.getEdge from Hub.ForcingGraphDownBase
open private Stored.grow from Hub.ForcingGraphEntrySet
open GraphSetup (names)

abbrev ι : VariableRenaming names env := fun i => .there (.there (initial i))
abbrev g : C env := ι .here

theorem lowerScope : Lowering scope g R E 4 :=
  (loweringOpened.lift.weaken first).lift.weaken second

theorem pairProof : Merge.pairs scope 128 := by
  have p : Merge.pairs opened 112 :=
    ((((Quot.Input.pairsAtContext.lift .raw).weaken Local.GraphDomain.packet).lift .raw).weaken
      (roster classKey .here))
  have v := ((((p.lift .raw).weaken first).lift .raw).weaken second)
  exact v.enlarge le_rfl (by decide)


open private Stored.represented from Hub.ForcingGraphDownBase
open private graphLive from Hub.ForcingGraphDownBase
open private Quot.moveMem Quot.pickAt from Hub.CodeRankDown
open private Stored.readMember from Hub.ForcingGraphDownBase
open private Stored.readAll Stored.readImp from Q5Bounds.Q5.Lower.Frontend.ForcingGraphFunction
open Compose (atRaw rIff rConj)
open SetArithmetic (two)
variable {x y z b : Idx F}

private theorem putMember (w : Deduction Γ (lit z a) K d) (h : Deduction Γ (ep x z) K d) :
    Deduction Γ (mem x a) K (d+3) := by
  rw [memOpen]
  change Deduction Γ ((pick x a).existsFreeTop Kind.raw) K (d+3)
  have body : Deduction Γ ((pick x a).instantiateFreeTop (nm z)) K (d+2) := by
    rw [Quot.pickAt]
    have r := epRank x z
    have s : formulaRank (lit z a) = 0 := rfl
    exact (w.andI h).enlarge (by simp only [formulaRank,s,K]; omega) (by omega)
  obtain ⟨t,r,u⟩ := body
  refine ⟨.exI (pick x a) (nm z) t,?_,?_⟩
  · rw [rank_exI]
    exact max_le r ((Nat.add_le_add_right (max_le (by decide) (pickRank _ _)) 2).trans (by decide))
  · rw [height_exI]; omega


private theorem sectionLaw (law : D Γ (sectionAt a c) 510) (t : Idx F) :
    D Γ ((lit t a).iff ((lower t c).conj (guard (nm t)))) 515 := by
  unfold sectionAt at law
  have j := law.allE (nm t)
  rw [atRaw,rIff,rConj] at j
  exact j.enlarge (of_decide_eq_true rfl) (by decide)

open private fwd from Hub.CodeCoordBase

private theorem putHigher (l : D Γ (sectionAt a x) 510) (r : D Γ (sectionAt b y) 510)
    (low : D Γ (lit t a) 24)
    (rise : D Γ (lower t x) 520 → D Γ (lower t y) 700) :
    D Γ (lit t b) 750 := by
  have m := (fwd (sectionLaw l t)).mp low
  have low₀ (a b : Idx F) : formulaRank (lower a b) = 0 := rfl
  have k : D Γ (lower t x) 520 := by
    apply m.left.enlarge _ (by decide)
    simp only [formulaRank,guardRank,low₀,Graph.litRank,K]; omega
  have p : H Γ t 520 := by
    apply m.right.enlarge _ (by decide)
    simp only [formulaRank,guardRank,low₀,Graph.litRank,K]; omega
  apply ((sectionLaw r t).backward.mp ((rise k).andI p)).enlarge _ (by decide)
  simp only [formulaRank,guardRank,low₀,Graph.litRank,K]; omega


private def sends (a b : Idx F) := Formula.forallFreeTop (σ:=language) Kind.raw
  ((lit .here (up a)).imp (lit .here (up b)))


private theorem liftSends (a₀ : D Γ (sends a b) d) :
    D (liftHyps .raw Γ) (sends (up a) (up b)) (d+1) := by
  have t := a₀.lift .raw
  rw [sends,weaken_forall] at t
  exact t

/-- Keep the same representative and the same equivalence in both sections. -/
private theorem through (law : D Γ (sends a b) 900) (old : D Γ (mem x a) d) :
    D Γ (mem x b) (max d 1000+10) := by
  rw [memOpen] at old
  let P := pick x a
  let Δ := P :: liftHyps .raw Γ
  have row : D Δ P 0 := (Deduction.hyp .here).enlarge (by decide) le_rfl
  obtain ⟨raw,eq⟩ := Stored.splitBoth row ((pickRank ..).trans (by decide))
  have t := (liftSends law).weaken P
  unfold sends at t
  have send : D Δ ((lit .here (up a)).imp (lit .here (up b))) 903 :=
    (t.allE top).enlarge (of_decide_eq_true rfl) le_rfl
  have h : D Δ ((mem x b).weakenFree Kind.raw) 1000 := by
    rw [Quot.moveMem]
    have v : D Δ (lit .here (up b)) 997 := (send.mp raw).enlarge (of_decide_eq_true rfl) (by decide)
    exact putMember v (Stored.grow eq)
  apply (old.exE (b:=P) (q:=mem x b) h).enlarge _ (by omega)
  have i := memRank x b
  have j : formulaRank P ≤ 18 := pickRank _ _
  unfold K; omega


private def rawCover (x y : Idx F) : Form F :=
  Formula.forallFreeTop (σ:=language) Kind.raw ((lower .here (up x)).imp (lower .here (up y)))

private theorem coverSections (s : D Γ (sectionAt a x) 500)
    (u : D Γ (sectionAt b y) 500) (h : D Γ (rawCover x y) 400) :
    D Γ (sends a b) 800 := by
  let p := lit (.here : Idx (.raw :: F)) (up a)
  let Δ := p :: liftHyps .raw Γ
  have l := (s.lift .raw).weaken p
  have r := (u.lift .raw).weaken p
  rw [Compose.weaken,rSection] at l r
  have w : D Δ p 24 := (Deduction.hyp .here).enlarge (by decide) (by decide)
  have m := putHigher (Stored.grow l) (Stored.grow r) w (fun z => by
    have i := (h.lift .raw).weaken p
    rw [rawCover,weaken_forall] at i
    have j : D Δ ((lower .here (up x)).imp (lower .here (up y))) 410 :=
      (i.allE top).enlarge (of_decide_eq_true rfl) (by decide)
    exact (j.mp z).enlarge (of_decide_eq_true rfl) (by decide))
  exact m.intro.allI.enlarge (of_decide_eq_true rfl) (by decide)

private theorem ambientInclusion (h : D Γ (sends a b) 800) :
    D Γ (ambient (incCut 0 1) (two (nm a) (nm b))) 2000 := by
  let P := mem (.here : Idx (.raw :: F)) (up a)
  let Δ := P :: guard top :: liftHyps .raw Γ
  have l : D Δ P 0 := (Deduction.hyp .here).enlarge (by decide) le_rfl
  have z := through (Stored.grow (((liftSends h).weaken (guard top)).weaken P)) l
  rw [show two (nm a) (nm b) = nm ∘ two a b
      from (SetArithmetic.two_map ..).symm, incCut, Stored.readAll, Stored.readImp,
      Stored.readMember, Stored.readMember]
  apply z.intro.intro.allI.enlarge _ (by decide)
  have i := memRank (.here : Idx (.raw :: F)) (up a)
  have j := memRank (.here : Idx (.raw :: F)) (up b)
  simp only [P,formulaRank,guardRank,K]; omega

private abbrev point : Form (.raw :: env) := edge (.fvar (up g)) (nm (up w)) top
private abbrev extraPoint := point :: liftHyps .raw scope
private abbrev edgeW : Form (.raw :: .raw :: env) := liveEdge (up (up g)) (up (up W)) .here
private abbrev extraEdge := edgeW :: liftHyps .raw extraPoint

private theorem imageExists : Deduction scope (point.existsFreeTop Kind.raw) 5961 180 := by
  have i := Local.totality.allEBound Local.leftCut
  have j : Deduction context (Formula.existsFreeTop (σ:=language) Kind.raw
      (edge (key.weakenFree Kind.raw) (Local.leftCut.weakenFree Kind.raw) top)) 5961 130 := by
    exact (i.mp Local.markLeft).enlarge (by decide +kernel) (by decide)
  have p := (((j.lift .raw).weaken Local.GraphDomain.packet).lift .raw).weaken
    (roster classKey .here)
  have v := ((((p.lift .raw).weaken first).lift .raw).weaken second)
  exact v.enlarge le_rfl (by decide)

private theorem coverBound : D extraEdge (rawCover (up (up r)) (up .here)) 400 := by
  have p := (((Local.limits.lift .raw).weaken Local.GraphDomain.packet).lift .raw).weaken
    (roster classKey .here)
  have v := ((((p.lift .raw).weaken first).lift .raw).weaken second)
  have a : Deduction extraPoint point 0 0 := .hyp .here
  have h : Deduction extraPoint (point.imp (rawCover (up r) .here)) 5961 180 := by
    exact (((v.lift .raw).weaken point).allEBound top).enlarge (by decide +kernel) (by decide)
  have k := (((h.mp a).lift .raw).weaken edgeW)
  rw [rawCover,weaken_forall] at k
  exact k.enlarge (by decide +kernel) (by decide)

private theorem coveredSection : D extraEdge (sectionAt .here (up .here)) 500 := by
  have world := (World.start.lift.weaken first).lift.weaken second
  have src : Deduction scope (sectionAt W w) 16000 100 := by
    have h : Deduction scope second 0 0 := .hyp .here
    apply h.right.enlarge <;> decide +kernel
  have i := (src.lift .raw).weaken point
  rw [Compose.weaken,rSection] at i
  have j := (i.lift .raw).weaken edgeW
  rw [Compose.weaken,rSection] at j
  have t := ((world.scope.lift .raw).weaken point)
  have u := ((t.lift .raw).weaken edgeW)
  have a : Deduction extraPoint point 0 0 := .hyp .here
  have b : Deduction extraEdge edgeW 0 0 := .hyp .here
  have step := carrySection (ι:=fun i => .there (.there (ι i))) (x:=up (up W)) (y:=.here)
    (s:=up (up w)) (t:=up .here) (d:=2) u (by decide)
    (b.left.enlarge (of_decide_eq_true rfl) (by decide))
    (((a.lift .raw).weaken edgeW).enlarge (by decide) (by decide)) (j.enlarge le_rfl (by decide))
  exact step.enlarge (by decide) le_rfl

private theorem enclosing : D extraEdge (JC (up (up E)) (up (up W)) (up (up R))) 50900 := by
  have i := (levelR.lift .raw).weaken point
  rw [Compose.weaken,rSection] at i
  have j := (i.lift .raw).weaken edgeW
  rw [Compose.weaken,rSection] at j
  have high := ambientInclusion (coverSections (j.enlarge (by decide) (by decide)) coveredSection coverBound)
  have row : Deduction extraEdge edgeW 0 0 := .hyp .here
  have lt := (((litW.lift .raw).weaken point).lift .raw).weaken edgeW
  have live := (((liveW.lift .raw).weaken point).lift .raw).weaken edgeW
  have e := (((graphLive.lift .raw).weaken first).lift .raw).weaken second
  have ee := (((e.lift .raw).weaken point).lift .raw).weaken edgeW
  have rr := (((liveR.lift .raw).weaken point).lift .raw).weaken edgeW
  have lo := ((lowerScope.lift.weaken point).lift.weaken edgeW)
  have life : H extraEdge .here 50110 := row.right.enlarge (of_decide_eq_true rfl) (by decide)
  have hw : H extraEdge (up (up W)) 30000 := live.enlarge le_rfl (by decide)
  have xx := Stored.reflexive lo.m.l (by decide) hw
  have ed := Stored.represented (t:=up (up W)) (z:=up (up W)) (w:=.here) lo (by decide)
    (Stored.grow hw) (lt.enlarge le_rfl (by decide)) (Stored.grow xx) row
  exact Stored.grow (Stored.putCanopy (b:=up (up E)) (x:=up (up W)) (z:=up (up R))
    (ee.enlarge le_rfl (by decide)) (Stored.grow hw) life (rr.enlarge le_rfl (by decide)) ed
    (Stored.grow high))

theorem arrow : D scope (JC E W R) 51000 := by
  have ed := Stored.getEdge (lowerScope.lift.weaken point) (t:=up W) (by decide)
    (((litW.lift .raw).weaken point).enlarge le_rfl (by decide))
  have goal : D extraPoint (JC (up E) (up W) (up R)) 50950 := by
    have body : D extraEdge ((JC (up E) (up W) (up R)).weakenFree Kind.raw) 50900 := by
      rw [Compose.weaken,rCanopy]
      exact enclosing
    apply (ed.exE (b:=edgeW) (q:=JC (up E) (up W) (up R)) body).enlarge _ (by decide)
    have h := rankCanopy (up E) (up W) (up R)
    have k : formulaRank edgeW = 11 := rfl
    unfold K; omega
  have body : D extraPoint ((JC E W R).weakenFree Kind.raw) 50950 := by
    rw [Compose.weaken,rCanopy]
    exact goal
  apply (imageExists.exE (b:=point) (q:=JC E W R) body).enlarge _ (by decide)
  have h := rankCanopy E W R
  have k : formulaRank point = 0 := rfl
  unfold K; omega

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early
end
end
-- END Q5Bounds.Q5.Lower.Frontend.ForcingGraphEarlyArrow
