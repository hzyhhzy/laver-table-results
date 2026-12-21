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
    (h : TestScope Γ ι (118 + d)) (hd : d ≤ 4)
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

private theorem record {g : C F} {x z b y : Idx F}
    (h : Lowering Γ g z b d) (hd : d ≤ 10) (hx : H Γ x 500) (hz : H Γ y 500)
    (lt : D Γ (lit x z) 500) (row : Deduction Γ (liveEdge g x t) 0 0)
    (eq : Deduction Γ (ep y t) 16000 14012) :
    D Γ (J b x y) 50110 := by
  have ex := Stored.reflexive h.m.l (d:=30000) (by omega) (Stored.grow hx)
  have recd : D Γ (Stored.raw g z x y x t) 30200 := by
    apply (lt.andI (row.left.andI (row.right.andI (ex.andI eq)))).enlarge _ (by decide)
    have i := epRank x x
    have j := epRank y t
    have f : formulaRank (ScopeCalculus.edge (.fvar g) (nm x) (nm t)) = 0 := rfl
    simp only [formulaRank,Graph.litRank,guardRank,f,K]; omega
  have read := Stored.specialise (d:=50100) (Stored.grow h.lawProof (by omega)) (Stored.grow hx) (Stored.grow hz)
  apply (read.backward.mp (Stored.pack recd)).enlarge _ (by decide)
  have i := rankJ b x y
  have j := rankStored g z x y
  simp only [formulaRank,K]; omega

private theorem link {ρ : VariableRenaming names F} {x y z b u v : Idx F}
    (h : Lowering Γ (ρ .here) z b (4+d)) (hd : d ≤ 4)
    (tests : TestScope Γ ρ (116+d)) (pairs : Merge.pairs Γ 135)
    (len : F.length ≤ 90) (short : Γ.length ≤ 90)
    (source : Deduction Γ (sectionAt x u) 16000 100)
    (target : Deduction Γ (sectionAt y v) 16000 200)
    (edgeAt : Deduction Γ (edge (.fvar (ρ .here)) (nm u) (nm v)) 5961 180)
    (hx : H Γ x 250) (hy : H Γ y 200) (row : D Γ (lit x z) 350) :
    D Γ (J b x y) 51000 := by
  let Q := liveEdge (up (ρ .here)) (up x) .here
  let Δ := Q :: liftHyps .raw Γ
  have s : Deduction Δ Q 0 0 := .hyp .here
  have eq : Deduction Δ (ep (up y) .here) 16000 14012 := by
    have test := (tests.lift .raw).weaken Q
    have src := (source.lift .raw).weaken Q
    have dst := (target.lift .raw).weaken Q
    rw [Compose.weaken,rSection] at src dst
    have k := carrySection (ι:=fun i => .there (ρ i)) (x:=up x) (y:=.here) (s:=up u) (t:=up v) (d:=d)
      (by rw [show 118 + d = 116 + d + 1 + 1 by omega]; exact test) hd
      (s.left.enlarge (of_decide_eq_true rfl) (by decide))
      (((edgeAt.lift .raw).weaken Q).enlarge le_rfl (by decide)) (src.enlarge le_rfl (by decide))
    have i := (Merge.liftPairs .raw pairs).weaken Q
    exact agree (up y) .here (up v) (i.enlarge le_rfl (by decide))
      (by simp only [List.length_cons]; omega)
      (by simp only [Δ,liftHyps,List.length_map,List.length_cons]; omega)
      (dst.enlarge le_rfl (by decide)) k
  have body : D Δ ((J b x y).weakenFree Kind.raw) 50110 := by
    rw [Compose.weaken,rJ]
    exact record (t:=.here) (x:=up x) (y:=up y) (h.lift.weaken Q) (by omega)
      (Stored.grow ((hx.lift .raw).weaken _)) (Stored.grow ((hy.lift .raw).weaken _))
      (Stored.grow ((row.lift .raw).weaken _)) s eq
  have e := Stored.getEdge h (t:=x) (by omega) (Stored.grow row)
  apply (e.exE (b:=Q) (q:=J b x y) body).enlarge _ (by decide)
  have r := rankJ b x y
  have k : formulaRank Q = 11 := rfl
  unfold K; omega

abbrev ι : VariableRenaming names env := fun i => .there (.there (initial i))
abbrev g : C env := ι .here

theorem lowerScope : Lowering scope g R E 4 :=
  (loweringOpened.lift.weaken first).lift.weaken second

theorem pairProof : Merge.pairs scope 130 := by
  have p : Merge.pairs opened 112 :=
    ((((Quot.Input.pairsAtContext.lift .raw).weaken Local.GraphDomain.packet).lift .raw).weaken
      (roster classKey .here))
  have v := ((((p.lift .raw).weaken first).lift .raw).weaken second)
  exact v.enlarge le_rfl (by decide)

private theorem limitEdge :
    Deduction scope (edge (.fvar g) (nm w) (nm r)) 5961 180 := by
  have p := (((Local.limits.lift .raw).weaken Local.GraphDomain.packet).lift .raw).weaken
    (roster classKey .here)
  have v := ((((p.lift .raw).weaken first).lift .raw).weaken second)
  exact v.enlarge le_rfl (by decide)

theorem arrow : D scope (J E W R) 51000 := by
  have world := (World.start.lift.weaken first).lift.weaken second
  have src : Deduction scope (sectionAt W w) 16000 100 := by
    have h : Deduction scope second 0 0 := .hyp .here
    apply h.right.enlarge <;> decide +kernel
  exact link (ρ:=ι) (d:=0) lowerScope (by decide) world.scope (pairProof.enlarge le_rfl (by decide))
    (by decide) (by decide +kernel) src levelR limitEdge (Stored.grow liveW) liveR (Stored.grow litW)

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early
end
end
-- END Q5Bounds.Q5.Lower.Frontend.ForcingGraphEarlyArrow
