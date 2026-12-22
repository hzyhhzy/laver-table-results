import Hub.ForcingGraphBatch
import Hub.ForcingGraphGapLift
import Q5Bounds.Q5.Lower.Frontend.ForcingGraphDoubleRaw
import Hub.ForcingExplicitEdge
import Q5Bounds.Q5.Lower.Frontend.ForcingGraphEarlyBirth

-- BEGIN Q5Bounds.Q5.Lower.Frontend.ForcingGraphGapDomain
section


/-! # The collected graph has exactly the required domain
Open a representative of a member for totality. In the converse
direction read the source of the actual row and use its equality
with the argument to put the argument back in the domain. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect.Stored
open Q5Bounds.Q5 Q5Bounds.Q5.Lower
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Source (Deduction)
open Source.Forcing.Realize.Critical
open CodeInduction CodeInduction.Quot
open RawAccessibleNames (guard)
open Proof
open RawUnion (Idx)
open Graph (C up litRank)
open Compose (atRaw rConj rIff rImp rEp)
open GraphKit (ambient depth)
open ForcedFinish.Link.Accept.Natural (ambientCost)
open ForcedFinish.Link (both quantified)
open VonNeumannArithmetic (ordered entry)
open SetArithmetic (three)
open Force (K Pf)
variable {F : Ctx} {Γ : Assumptions F} {G : Ctx} {k d e n : Nat}
  {x y z u v w t p a b : Idx F} {g : C F}

open RawCollect (guardRank)
open private fwd from Hub.CodeCoordBase

open private grow rawParts from Hub.ForcingGraphEntrySet

open private sourceLive from Hub.ForcingGraphEntrySet
open private Quot.moveMem from Hub.CodeRankDown

open private Quot.pickAt from Hub.CodeRankDown
open private guardedForall from Q5Bounds.Q5.Lower.Frontend.ForcingGraphFunction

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

private theorem totalAt (h : Lowering Γ g a b d) (hd : d ≤ 54)
    (hx : H Γ x 100) (s : D Γ (mem x a) 100) : D Γ (imageOf b x) 50300 := by
  rw [memOpen] at s
  let q := Quot.pick x a
  let Δ := q :: liftHyps .raw Γ
  have w : D Δ ((lit .here (up a)).conj (ep (up x) .here)) 0 :=
    (Deduction.hyp .here).enlarge (by decide) le_rfl
  obtain ⟨i,j⟩ := splitBoth w ((pickRank x a).trans (by decide))
  have p : D Δ ((imageOf b x).weakenFree Kind.raw) 50200 := by
    rw [Compose.weaken,rImage]
    exact literalImage (z:=up x) (t:=.here) (h.lift.weaken q) (by omega)
      (grow ((hx.lift .raw).weaken q)) (grow i) (grow j)
  apply (s.exE (b:=q) (q:=imageOf b x) p).enlarge _ (by decide)
  have r := imageRank b x
  have e : formulaRank q ≤ 18 := pickRank x a
  unfold K; omega

private theorem contains (s : D Γ (stored g a x y) 50050) : D Γ (mem x a) 50058 := by
  refine useRow (P:=mem x a) (e:=31000) s ((memRank ..).trans (by decide)) ?_
  have row : D (rowScope Γ g a x y)
      (raw (up (up g)) (twice a) (twice x) (twice y) (xSlot F) .here) 0 :=
    (Deduction.hyp .here).enlarge (by decide) le_rfl
  have lt := (splitBoth row ((rankRaw ..).trans (by decide))).1
  have eq := (rawParts (grow row)).2.2.1
  rw [Quot.moveMem,Quot.moveMem]
  exact grow (putMember (grow lt) eq)

private theorem coveredAt (h : Lowering Γ g a b d) (hd : d ≤ 10)
    (hx : H Γ x 0) (m : D Γ (imageOf b x) 100) : D Γ (mem x a) 50500 := by
  let q := J (up b) (up x) .here
  let Δ := q :: guard top :: liftHyps .raw Γ
  have u := (h.lift.weaken (guard top)).weaken q
  have i : H Δ (up x) 100 := grow (((hx.lift .raw).weaken _).weaken _)
  have j : H Δ .here 100 := (Deduction.hyp (.there .here)).enlarge (by decide) (by decide)
  have t := toStored (grow u.lawProof (by omega)) i j
    ((Deduction.hyp .here).enlarge (by decide) (by decide))
  have v : D Δ ((mem x a).weakenFree Kind.raw) 50058 := by
    rw [Quot.moveMem]
    exact contains t
  have e : formulaRank q ≤ 150 := rankJ ..
  apply (ForcedFinish.Link.useBlock 1 q (mem x a) (Γ:=Γ) (k:=K)
    (by decide) ((Nat.add_le_add_right (Nat.add_le_add_right e 20) 8).trans (by decide))
    ((Nat.add_le_add_right (memRank ..) 20).trans (by decide)) m v).enlarge le_rfl (by decide)

open Assemble.Gap (totalLaw coveredLaw)

private theorem totalIn (h : Lowering Γ g a b 0) : D Γ (totalLaw b a) 51000 := by
  let p := mem .here (up a)
  have t := (h.lift.weaken (guard top)).weaken p
  have h := totalAt (x:=.here) t (by decide)
    ((Deduction.hyp (.there .here)).enlarge (by decide) (by decide))
    ((Deduction.hyp .here).enlarge (by decide) (by decide))
  apply h.intro.intro.allI.enlarge _ (by decide)
  have i := memRank (.here : Idx (.raw :: F)) (up a)
  have j := imageRank (up b) .here
  simp only [formulaRank,guardRank,K,p]
  omega

private theorem coveredIn (h : Lowering Γ g a b 0) : D Γ (coveredLaw b a) 51000 := by
  let p := imageOf (up b) .here
  have t := (h.lift.weaken (guard top)).weaken p
  have h := coveredAt (x:=.here) t (by decide)
    ((Deduction.hyp (.there .here)).enlarge (by decide) le_rfl)
    ((Deduction.hyp .here).enlarge (by decide) (by decide))
  apply h.intro.intro.allI.enlarge _ (by decide)
  have i := memRank (.here : Idx (.raw :: F)) (up a)
  have j := imageRank (up b) .here
  simp only [formulaRank,guardRank,K,p]
  omega

theorem domainAll : D opened (totalLaw .here (up .here)) 51000 := totalIn loweringOpened
theorem domainOnly : D opened (coveredLaw .here (up .here)) 51000 := coveredIn loweringOpened

end Q5Bounds.Frontend.SetProof.GraphCollect.Stored
end
end
-- END Q5Bounds.Q5.Lower.Frontend.ForcingGraphGapDomain

-- BEGIN Q5Bounds.Q5.Lower.Frontend.ForcingGraphGapNames
section


/-! # Eliminating the names of the critical segment -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap
open Q5Bounds.Q5 Q5Bounds.Q5.Lower
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Source (Deduction)
open Source.Forcing.Realize.Critical
open CodeInduction CodeInduction.Quot
open RawAccessibleNames (guard)
open Proof
open RawUnion (Idx)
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
  {E W R κ l L : Idx F}
open private Stored.guardedForall Stored.readAll Stored.fresh Stored.readImp
  from Q5Bounds.Q5.Lower.Frontend.ForcingGraphFunction

private structure Known (Γ : Assumptions F) (P : Form F) (d : Nat) : Prop where
  pf : D Γ P d
  price : formulaRank P ≤ 4000

variable {P Q : Form F}

private theorem Known.left (t : Known Γ (P.conj Q) d) : Known Γ P (d+1) := by
  have s := t.price
  rw [formulaRank] at s
  exact ⟨t.pf.left.enlarge (by simp only [formulaRank,K]; omega) le_rfl,by omega⟩

private theorem Known.right (t : Known Γ (P.conj Q) d) : Known Γ Q (d+1) := by
  have s := t.price
  rw [formulaRank] at s
  exact ⟨t.pf.right.enlarge (by simp only [formulaRank,K]; omega) le_rfl,by omega⟩

private theorem Known.atHeight (t : Known Γ P d) (e : d ≤ h) : D Γ P h :=
  t.pf.enlarge le_rfl e

theorem Prior.eliminate (s : Prior Γ E R d)
    (t : D Γ (description E W R κ l L) 0) :
    D Γ (result E) (d+1510) := by
  have x := Known.mk t (priceDescription ..)
  unfold description at x
  have y := x.left
  have z := x.right.left
  have u := x.right.right
  have a : Input Γ E W R κ l L (d+10) := by
    refine ⟨?_,s.domain.enlarge le_rfl (by omega),s.inside.enlarge le_rfl (by omega),
      z.left.atHeight (by omega),z.right.left.left.atHeight (by omega),z.right.left.right.atHeight (by omega),
      z.right.right.left.atHeight (by omega),z.right.right.right.atHeight (by omega),
      u.left.atHeight (by omega),u.right.left.atHeight (by omega),
      u.right.right.left.atHeight (by omega),u.right.right.right.left.atHeight (by omega),
      u.right.right.right.right.atHeight (by omega)⟩
    exact Fin.cases (s.graph.enlarge le_rfl (by omega)) <|
      Fin.cases (y.left.atHeight (by omega)) <|
      Fin.cases (s.region.enlarge le_rfl (by omega)) <|
      Fin.cases (y.right.left.atHeight (by omega)) <|
      Fin.cases (y.right.right.left.atHeight (by omega)) <|
      Fin.cases (y.right.right.right.atHeight (by omega)) fun i => i.elim0
  exact a.heightsOf (s.tests.pad (by omega))

theorem Prior.useNames (s : Prior Γ E R d) (h : D Γ (fourNames E R) k) :
    D Γ (result E) (max d k + 1550) := by
  have sz := priceNames E R
  unfold fourNames at sz h
  refine (s.obtainName (k:=d+1530) sz h ?_).enlarge le_rfl (by omega)
  intro a h₁
  rw [formulaRank_ex] at sz
  unfold threeNames at h₁
  refine (a.obtainName (k:=d+1526) ((le_max_right ..).trans sz) h₁ ?_).enlarge le_rfl (by omega)
  intro b h₂
  unfold threeNames at sz
  rw [formulaRank_ex] at sz
  unfold twoNames at h₂
  refine (b.obtainName (k:=d+1522) ((le_max_right ..).trans ((le_max_right ..).trans sz))
    h₂ ?_).enlarge le_rfl (by omega)
  intro c h₃
  unfold twoNames at sz
  rw [formulaRank_ex] at sz
  unfold lastName at h₃
  refine (c.obtainName (k:=d+1518)
    ((le_max_right ..).trans ((le_max_right ..).trans ((le_max_right ..).trans sz)))
    h₃ ?_).enlarge le_rfl (by omega)
  intro t h₄
  exact t.eliminate h₄

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap
end
end
-- END Q5Bounds.Q5.Lower.Frontend.ForcingGraphGapNames

-- BEGIN Q5Bounds.Q5.Lower.Frontend.ForcingGraphLevels
section



/-! # From the critical segment to every graph premise -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap
open Q5Bounds.Q5 Q5Bounds.Q5.Lower
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Source (Deduction)
open Source.Forcing.Realize.Critical
open CodeInduction CodeInduction.Quot
open RawAccessibleNames (guard)
open Proof
open RawUnion (Idx)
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
  {E W R κ l L : Idx F}
open private Stored.guardedForall Stored.readAll Stored.fresh Stored.readImp
  from Q5Bounds.Q5.Lower.Frontend.ForcingGraphFunction

open private graphLive from Hub.ForcingGraphDownBase

private theorem regionLive : H opened (up .here) 100 := by
  have a : Deduction Local.GraphDomain.scope Local.GraphDomain.packet 0 0 := .hyp .here
  have b : H Local.GraphDomain.scope .here 10 :=
    a.right.left.enlarge (of_decide_eq_true rfl) (by decide)
  exact ((b.lift .raw).weaken _).enlarge le_rfl (by decide)

theorem Prior.initial : Prior opened .here (up .here) (2^253+100) :=
  ⟨graphLive.enlarge le_rfl (by decide),regionLive.enlarge le_rfl (by decide),
    Stored.domainAll.enlarge le_rfl (by decide),Stored.domainOnly.enlarge le_rfl (by decide),
    Laws.initial⟩

abbrev Segment := D opened (fourNames .here (up .here)) (2^253+2^252)

theorem ofSegment (s : Segment) : Levels :=
  (Prior.initial.useNames s).enlarge le_rfl (by decide)

theorem conclude (s : Segment) : Local.GraphDomain.remaining :=
  finish (ofSegment s) registeredAll

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap
end
end
-- END Q5Bounds.Q5.Lower.Frontend.ForcingGraphLevels

-- BEGIN Q5Bounds.Q5.Lower.Frontend.ForcingGraphEarlyThird
section





/-! # Representatives for the three images of the critical level
Reflect the law of the section at q below r, then identify the chosen
owner with the image of L by transport along p → q. -/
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

open private birth keep from Q5Bounds.Q5.Lower.Frontend.ForcingGraphEarlyBirth
open private hereditaryOwner from Hub.ForcingGraphEarlyMove
open private link from Hub.ForcingExplicitEdge
open Compose (atRaw rIff rConj)

namespace Third

abbrev Y : Idx (.raw :: env) := .here
abbrev law := located Y (up q) (up r)
abbrev scope := law :: liftHyps .raw Early.scope

theorem existsY : D Early.scope (law.existsFreeTop Kind.raw) 200 := by
  have qr := Local.highBoundary.enlarge le_rfl (by decide : 114 ≤ 116)
  exact (keep (v:=second) (keep (v:=first) (keep (v:=roster classKey .here)
    (keep (v:=Local.GraphDomain.packet) (birth initialQ qr))))).enlarge le_rfl (by decide)

theorem live : H scope Y 200 :=
  (hereditaryOwner (Δ:=Early.scope) (up q) (up r)).enlarge (by decide) (by decide)

private theorem given : Deduction scope law 0 0 := .hyp .here

theorem sectionY : Deduction scope (sectionAt Y (up q)) 16000 200 :=
  given.right.enlarge (by decide +kernel) (by decide)

theorem literal : D scope (lit Y (up R)) 300 := by
  have i := (levelR.lift .raw).weaken law
  rw [Compose.weaken,rSection] at i
  unfold sectionAt at i
  have j := i.allE (nm Y)
  rw [atRaw,rIff,rConj] at j
  have b : Deduction scope
      ((lit Y (up R)).iff ((lower Y (up r)).conj (guard top))) 16000 203 :=
    j.enlarge (by decide +kernel) le_rfl
  apply (b.backward.mp (given.left.andI live)).enlarge <;> decide +kernel

private theorem source : Deduction scope (sectionAt (up L) (up p)) 16000 96 := by
  have i : Deduction middle first 0 0 := .hyp .here
  have a : Deduction middle (sectionAt .here (up (up (up initialP)))) 16000 10 :=
    i.right.enlarge (by decide +kernel) (by decide)
  have b := (a.lift .raw).weaken second
  rw [Compose.weaken,rSection] at b
  have c := (b.lift .raw).weaken law
  rw [Compose.weaken,rSection] at c
  exact c.enlarge le_rfl (by decide)

private theorem firstEdge :
    Deduction scope (edge (.fvar (up g)) (nm (up p)) (nm (up midPoint))) 5961 176 := by
  have i := (((startEdge.lift .raw).weaken Local.GraphDomain.packet).lift .raw).weaken
    (roster classKey .here)
  have v := ((((i.lift .raw).weaken first).lift .raw).weaken second)
  exact ((v.lift .raw).weaken law).enlarge le_rfl (by decide)

private theorem secondEdge :
    Deduction scope (edge (.fvar (up g)) (nm (up midPoint)) (nm (up latePoint))) 5961 176 := by
  have i := (((Local.penultEdge.lift .raw).weaken Local.GraphDomain.packet).lift .raw).weaken
    (roster classKey .here)
  have v := ((((i.lift .raw).weaken first).lift .raw).weaken second)
  exact ((v.lift .raw).weaken law).enlarge le_rfl (by decide)

private theorem thirdEdge :
    Deduction scope (edge (.fvar (up g)) (nm (up latePoint)) (nm (up q))) 5961 176 := by
  have i := (((Local.nextEdge.lift .raw).weaken Local.GraphDomain.packet).lift .raw).weaken
    (roster classKey .here)
  have v := ((((i.lift .raw).weaken first).lift .raw).weaken second)
  exact ((v.lift .raw).weaken law).enlarge le_rfl (by decide)

private abbrev middleLaw := located .here (up (up midPoint)) (up (up r))
private abbrev bothScope := middleLaw :: liftHyps .raw scope

private theorem existsMiddle : D scope (middleLaw.existsFreeTop Kind.raw) 202 := by
  have qr := imageBelow.enlarge le_rfl (by decide : 113 ≤ 116)
  exact (keep (v:=law) (keep (v:=second) (keep (v:=first) (keep (v:=roster classKey .here)
    (keep (v:=Local.GraphDomain.packet) (birth initialMid qr)))))).enlarge le_rfl (by decide)

private theorem middleLive : H bothScope .here 200 :=
  (hereditaryOwner (Δ:=scope) (up (up midPoint)) (up (up r))).enlarge (by decide) (by decide)

private theorem midGiven : Deduction bothScope middleLaw 0 0 := .hyp .here

private theorem midLiteral : D bothScope (lit .here (up (up R))) 300 := by
  have i := (((levelR.lift .raw).weaken law).lift .raw).weaken middleLaw
  rw [Compose.weaken,Compose.weaken,rSection,rSection] at i
  unfold sectionAt at i
  have j := i.allE top
  rw [atRaw,rIff,rConj] at j
  have b : Deduction bothScope
      ((lit .here (up (up R))).iff ((lower .here (up (up r))).conj (guard top))) 16000 205 :=
    j.enlarge (by decide +kernel) le_rfl
  apply (b.backward.mp (midGiven.left.andI middleLive)).enlarge <;> decide +kernel

open private Stored.grow from Hub.ForcingGraphEntrySet

private abbrev lateLaw := located .here (up (up (up latePoint))) (up (up (up r)))
private abbrev allScope := lateLaw :: liftHyps .raw bothScope

private theorem existsLate : D bothScope (lateLaw.existsFreeTop Kind.raw) 204 := by
  have qr := Local.penultBound.enlarge le_rfl (by decide : 114 ≤ 116)
  exact (keep (v:=middleLaw) (keep (v:=law) (keep (v:=second) (keep (v:=first)
    (keep (v:=roster classKey .here) (keep (v:=Local.GraphDomain.packet)
      (birth initialLate qr))))))).enlarge le_rfl (by decide)

private theorem lateLive : H allScope .here 200 :=
  (hereditaryOwner (Δ:=bothScope) (up (up (up latePoint))) (up (up (up r)))).enlarge
    (by decide) (by decide)

private theorem lateGiven : Deduction allScope lateLaw 0 0 := .hyp .here

private theorem lateLiteral : D allScope (lit .here (up (up (up R)))) 300 := by
  have i := (((((levelR.lift .raw).weaken law).lift .raw).weaken middleLaw).lift .raw).weaken lateLaw
  rw [Compose.weaken,Compose.weaken,Compose.weaken,rSection,rSection,rSection] at i
  unfold sectionAt at i
  have j := i.allE top
  rw [atRaw,rIff,rConj] at j
  have b : Deduction allScope
      ((lit .here (up (up (up R)))).iff ((lower .here (up (up (up r)))).conj (guard top)))
        16000 207 := j.enlarge (by decide +kernel) le_rfl
  apply (b.backward.mp (lateGiven.left.andI lateLive)).enlarge <;> decide +kernel

private theorem middleArrows :
    D allScope (J (up (up (up E))) (up (up (up L))) (up .here)) 51000 ∧
    D allScope (J (up (up (up E))) (up .here) .here) 51000 ∧
    D allScope (J (up (up (up E))) .here (up (up Y))) 51000 := by
  have world := ((((World.start.lift.weaken first).lift.weaken second).lift.weaken law).lift.weaken middleLaw).lift.weaken lateLaw
  have pairs := (Merge.liftPairs .raw ((Merge.liftPairs .raw pairProof).weaken law)).weaken middleLaw
  have pairs' := ((Merge.liftPairs .raw pairs).weaken lateLaw).enlarge le_rfl (by decide : 134 ≤ 135)
  have h := ((lowerScope.lift.weaken law).lift.weaken middleLaw).lift.weaken lateLaw
  let ρ : VariableRenaming GraphSetup.names (Kind.raw :: Kind.raw :: Kind.raw :: env) :=
    fun i => .there (.there (.there (ι i)))
  have md : Deduction bothScope (sectionAt .here (up (up midPoint))) 16000 96 :=
    midGiven.right.enlarge (by decide +kernel) (by decide)
  have mid := (md.lift .raw).weaken lateLaw
  rw [Compose.weaken,rSection] at mid
  have lt : Deduction allScope (sectionAt .here (up (up (up latePoint)))) 16000 100 :=
    lateGiven.right.enlarge (by decide +kernel) (by decide)
  have x := (((source.lift .raw).weaken middleLaw).lift .raw).weaken lateLaw
  rw [Compose.weaken,Compose.weaken,rSection,rSection] at x
  have y : Deduction scope (sectionAt Y (up q)) 16000 190 :=
    given.right.enlarge (by decide +kernel) (by decide)
  have y' := (((y.lift .raw).weaken middleLaw).lift .raw).weaken lateLaw
  rw [Compose.weaken,Compose.weaken,rSection,rSection] at y'
  have z : H scope Y 190 :=
    (hereditaryOwner (Δ:=Early.scope) (up q) (up r)).enlarge (by decide) (by decide)
  have m : H bothScope .here 190 :=
    (hereditaryOwner (Δ:=scope) (up (up midPoint)) (up (up r))).enlarge (by decide) (by decide)
  refine ⟨?_,?_,?_⟩
  · exact link (ρ:=ρ) (d:=6) h (by decide) world.scope pairs'
      (by decide) (by decide +kernel) (x.enlarge le_rfl (by decide)) (mid.enlarge le_rfl (by decide))
      (((((firstEdge.lift .raw).weaken middleLaw).lift .raw).weaken lateLaw).enlarge le_rfl (by decide))
      (Stored.grow ((((((liveL.lift .raw).weaken law).lift .raw).weaken middleLaw).lift .raw).weaken lateLaw))
      (Stored.grow ((m.lift .raw).weaken lateLaw))
      (Stored.grow ((((((litL.lift .raw).weaken law).lift .raw).weaken middleLaw).lift .raw).weaken lateLaw))
  · exact link (ρ:=ρ) (d:=6) h (by decide) world.scope pairs'
      (by decide) (by decide +kernel) (mid.enlarge le_rfl (by decide)) (lt.enlarge le_rfl (by decide))
      (((((secondEdge.lift .raw).weaken middleLaw).lift .raw).weaken lateLaw).enlarge le_rfl (by decide))
      (Stored.grow ((m.lift .raw).weaken lateLaw)) lateLive (Stored.grow ((midLiteral.lift .raw).weaken lateLaw))
  · exact link (ρ:=ρ) (d:=6) h (by decide) world.scope pairs'
      (by decide) (by decide +kernel) lt (y'.enlarge le_rfl (by decide))
      (((((thirdEdge.lift .raw).weaken middleLaw).lift .raw).weaken lateLaw).enlarge le_rfl (by decide))
      (Stored.grow lateLive) (Stored.grow ((((z.lift .raw).weaken middleLaw).lift .raw).weaken lateLaw))
      (Stored.grow lateLiteral)

private theorem threeEdges : D bothScope (Stored.J2 (up (up E)) (up (up L)) (up Y)) (2^253+400) := by
  have prior := ((((Prior.initial.enter first).enter second).enter law).enter middleLaw).enter lateLaw
  have body : D allScope ((Stored.J2 (up (up E)) (up (up L)) (up Y)).weakenFree Kind.raw)
      (2^253+372) := by
    rw [Compose.weaken,Stored.rStep]
    exact Stored.putStep (y:=up .here) (u:=.here) (d:=2^253+300) (Stored.grow prior.graph)
      (Stored.grow ((((((liveL.lift .raw).weaken law).lift .raw).weaken middleLaw).lift .raw).weaken lateLaw))
      (Stored.grow ((middleLive.lift .raw).weaken lateLaw)) (Stored.grow lateLive)
      (Stored.grow ((((live.lift .raw).weaken middleLaw).lift .raw).weaken lateLaw))
      (Stored.grow middleArrows.1) (Stored.grow middleArrows.2.1) (Stored.grow middleArrows.2.2)
  apply (existsLate.exE (b:=lateLaw) (q:=Stored.J2 (up (up E)) (up (up L)) (up Y)) body).enlarge _ (by decide)
  have p := Stored.rankStep (up (up E)) (up (up L)) (up Y)
  have z : formulaRank lateLaw ≤ 4000 := by decide +kernel
  unfold K
  omega

theorem arrow : D scope (Stored.J2 (up E) (up L) Y) (2^253+500) := by
  have body : D bothScope ((Stored.J2 (up E) (up L) Y).weakenFree Kind.raw) (2^253+400) := by
    rw [Compose.weaken,Stored.rStep]
    exact threeEdges
  apply (existsMiddle.exE (b:=middleLaw) (q:=Stored.J2 (up E) (up L) Y) body).enlarge _ (by decide)
  have p := Stored.rankStep (up E) (up L) Y
  have z : formulaRank middleLaw ≤ 4000 := by decide +kernel
  unfold K
  omega

theorem close (ranks : D scope ((twoNames E W R L).weakenFree Kind.raw)
    (2^253+2^250)) : Ranks := by
  apply (existsY.exE (q:=twoNames E W R L) ranks).enlarge _ (by decide)
  have t := priceNames (.here : Idx before) (up .here)
  simp only [fourNames,threeNames,formulaRank_ex,sortRank,Nat.zero_max] at t
  have k : formulaRank law ≤ 4000 := by decide +kernel
  change formulaRank (twoNames E W R L) ≤ 4000 at t
  unfold K; omega

end Third
end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early
end
end
-- END Q5Bounds.Q5.Lower.Frontend.ForcingGraphEarlyThird
