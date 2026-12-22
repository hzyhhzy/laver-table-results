import Hub.ForcingGraphBatch

-- BEGIN Q5Bounds.Q5.Lower.Frontend.ForcingGraphGapLift
section


/-! # Retaining the five graph laws under fresh level names -/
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

open Compose (rImp)
variable {G : Ctx} {P : HF.Formula 1}

theorem renameAtGraph (f : VariableRenaming F G) (E : Idx F) (P : HF.Formula 1) :
    (atGraph E P).renameFree f = atGraph (f E) P := by
  refine Eq.trans (Formula.substituteMapped_of_renaming f (atGraph E P)).symm ?_
  change inst (ambient P (fun _ => nm E)) (VariableSubstitution.of_renaming f) = _
  rw [Local.substAmbient]
  rfl

theorem liftAtGraph (v : D Γ (atGraph E P) d) :
    D (liftHyps .raw Γ) (atGraph (up E) P) (d+1) := by
  have k := v.lift .raw
  rw [Compose.weaken,renameAtGraph] at k
  exact k

theorem Laws.lift (r : Laws Γ E d) :
    Laws (liftHyps .raw Γ) (up E) (d+1) :=
  ⟨liftAtGraph r.lower,liftAtGraph r.send,liftAtGraph r.pass,
    liftAtGraph r.reflect,liftAtGraph r.relate⟩

theorem Laws.weaken (r : Laws Γ E d) (P : Form F) :
    Laws (P :: Γ) E (d+1) :=
  ⟨r.lower.weaken P,r.send.weaken P,r.pass.weaken P,r.reflect.weaken P,r.relate.weaken P⟩

theorem Laws.pad (r : Laws Γ E d) (h : d ≤ k) : Laws Γ E k :=
  ⟨r.lower.enlarge le_rfl h,r.send.enlarge le_rfl h,r.pass.enlarge le_rfl h,
    r.reflect.enlarge le_rfl h,r.relate.enlarge le_rfl h⟩

theorem rTotal (f : VariableRenaming F G) (E R : Idx F) :
    (totalLaw E R).renameFree f = totalLaw (f E) (f R) := by
  rw [totalLaw,Stored.guardedForall,rename_forall,rImp,rImp,Stored.rImage,RawCollect.rMem]
  rfl

theorem rCovered (f : VariableRenaming F G) (E R : Idx F) :
    (coveredLaw E R).renameFree f = coveredLaw (f E) (f R) := by
  rw [coveredLaw,Stored.guardedForall,rename_forall,rImp,rImp,Stored.rImage,RawCollect.rMem]
  rfl

theorem rFixed (f : VariableRenaming F G) (E L : Idx F) :
    (fixedLaw E L).renameFree f = fixedLaw (f E) (f L) := by
  rw [fixedLaw,Stored.guardedForall,rename_forall,rImp,rImp,Stored.rJ,RawCollect.rMem]
  rfl

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap
end
end
-- END Q5Bounds.Q5.Lower.Frontend.ForcingGraphGapLift

-- BEGIN Q5Bounds.Q5.Lower.Frontend.ForcingGraphGapFrame
section


/-! # The four witnesses still needed after the graph has been collected
Opening each witness preserves both domain implications and each of the
five tests. In particular the graph is the same one throughout.
-/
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

structure Prior (Γ : Assumptions F) (E R : Idx F) (d : Nat) : Prop where
  graph : H Γ E d
  region : H Γ R d
  domain : D Γ (totalLaw E R) d
  inside : D Γ (coveredLaw E R) d
  tests : Laws Γ E d

def result (E : Idx F) : Form F := atGraph E (heights dcStage)

theorem priceResult (E : Idx F) : formulaRank (result E) ≤ 3000 :=
  (ambientCost _ _).trans (by have := heightsDepth stageDepth; omega)

theorem Prior.enter (s : Prior Γ E R d) (P : Form (.raw :: F)) :
    Prior (P :: liftHyps .raw Γ) (up E) (up R) (d+2) := by
  have a := s.domain.lift .raw
  have b := s.inside.lift .raw
  rw [Compose.weaken,rTotal] at a
  rw [Compose.weaken,rCovered] at b
  exact ⟨(s.graph.lift .raw).weaken P,(s.region.lift .raw).weaken P,a.weaken P,b.weaken P,
    s.tests.lift.weaken P⟩

theorem Prior.obtainName (s : Prior Γ E R d) {P : Form (.raw :: F)}
    (sz : formulaRank (P.existsFreeTop Kind.raw) ≤ 4000)
    (w : D Γ (P.existsFreeTop Kind.raw) h)
    (body : Prior (P :: liftHyps .raw Γ) (up E) (up R) (d+2) →
      D (P :: liftHyps .raw Γ) P 0 →
      D (P :: liftHyps .raw Γ) (result (up E)) k) :
    D Γ (result E) (max h k+4) := by
  have t : D (P :: liftHyps .raw Γ) ((result E).weakenFree Kind.raw) k := by
    rw [result,Compose.weaken,renameAtGraph]
    exact body (s.enter P) ((Deduction.hyp .here).enlarge (Nat.zero_le _) le_rfl)
  rw [formulaRank_ex] at sz
  apply (w.exE (q:=result E) t).enlarge _ (by omega)
  have z := priceResult E
  unfold K
  omega

def description (E W R κ l L : Idx F) : Form F :=
  ((guard (nm W)).conj ((guard (nm κ)).conj ((guard (nm l)).conj (guard (nm L))))).conj
  (((boundLaw W l).conj (((Stored.JC E W R).conj (Stored.axisLaw F)).conj ((mem κ W).conj (mem l R)))).conj
    ((Stored.J2 E κ l).conj ((atGraph κ dcStage).conj ((levelLaw L κ).conj
      ((fixedLaw E L).conj (atGraph κ aboveOmega))))))

private theorem atCost (P : HF.Formula 1) (x : Idx F) (s : depth P ≤ 700) :
    formulaRank (atGraph x P) ≤ 3000 :=
  (ambientCost P _).trans (by omega)

private theorem twoPrice {A B : Form (.raw :: F)} (p : formulaRank A ≤ 3000)
    (q : formulaRank B ≤ 3000) : formulaRank (Stored.guardedForall (A.imp B)) ≤ 4000 := by
  simp only [Stored.guardedForall,formulaRank_all,formulaRank,guardRank]
  omega

private theorem threePrice {A B C : Form (.raw :: F)} (p : formulaRank A ≤ 3000)
    (q : formulaRank B ≤ 3000) (r : formulaRank C ≤ 3000) :
    formulaRank (Stored.guardedForall (A.imp (B.imp C))) ≤ 4000 := by
  simp only [Stored.guardedForall,formulaRank_all,formulaRank,guardRank]
  omega

theorem priceDescription (E W R κ l L : Idx F) :
    formulaRank (description E W R κ l L) ≤ 4000 := by
  have a := atCost dcStage κ (stageDepth.trans (by decide))
  have b := atCost dcStage (.here : Idx (.raw :: F)) (stageDepth.trans (by decide))
  have c := atCost aboveOmega κ (by decide +kernel)
  have d : formulaRank (levelLaw L κ) ≤ 3000 := (ambientCost levelFormula (SetArithmetic.two (nm L) (nm κ))).trans (by decide +kernel)
  have e := memRank .here (up W)
  have g := memRank .here (up l)
  have h := memRank .here (up L)
  have i := memRank κ W
  have j := memRank l R
  have m := Stored.rankStep E κ l
  have n := Stored.rankCanopy E W R
  have r := Stored.rankJ (up E) .here .here
  have c₁ : formulaRank (boundLaw W l) ≤ 4000 :=
    threePrice (e.trans (by decide)) b (g.trans (by decide))
  have c₂ : formulaRank (fixedLaw E L) ≤ 4000 :=
    twoPrice (h.trans (by decide)) (r.trans (by decide))
  have conj {P Q : Form F} (p : formulaRank P ≤ 4000) (q : formulaRank Q ≤ 4000) :
      formulaRank (P.conj Q) ≤ 4000 := by rw [formulaRank]; exact max_le p q
  have gc (x : Idx F) : formulaRank (guard (nm x)) ≤ 4000 := (guardRank _).le.trans (by decide)
  exact conj (conj (gc W) (conj (gc κ) (conj (gc l) (gc L))))
    (conj (conj c₁ (conj (conj (n.trans (by decide)) ((Stored.rankAxis F).trans (by decide))) (conj (i.trans (by decide)) (j.trans (by decide)))))
      (conj (m.trans (by decide)) (conj (a.trans (by decide)) (conj (d.trans (by decide))
        (conj c₂ (c.trans (by decide)))))))

def lastName (E W R κ L : Idx F) : Form F :=
  (description (up E) (up W) (up R) (up κ) .here (up L)).existsFreeTop Kind.raw

def twoNames (E W R L : Idx F) : Form F :=
  (lastName (up E) (up W) (up R) .here (up L)).existsFreeTop Kind.raw

def threeNames (E R L : Idx F) : Form F :=
  (twoNames (up E) .here (up R) (up L)).existsFreeTop Kind.raw

def fourNames (E R : Idx F) : Form F :=
  (threeNames (up E) (up R) .here).existsFreeTop Kind.raw

theorem priceNames (E R : Idx F) : formulaRank (fourNames E R) ≤ 4000 := by
  simp only [fourNames,threeNames,twoNames,lastName,formulaRank_ex,sortRank,Nat.zero_max]
  exact priceDescription ..

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap
end
end
-- END Q5Bounds.Q5.Lower.Frontend.ForcingGraphGapFrame

-- BEGIN Q5Bounds.Q5.Lower.Frontend.ForcingGraphEarly
section


/-! # The names for the two initial sections
The input has p ≺ image ≺ w ≺ q ≺ r. The graph E and its domain R have
already been introduced. We add L at p followed by W at w.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early
open Q5Bounds.Q5 Q5Bounds.Q5.Lower
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Source.Forcing.Realize.Critical
open CodeInduction CodeInduction.Quot
open RawAccessibleNames (guard)
open Proof
open RawUnion (Idx lower)
open Uniform (inputScope)
open Graph (up)
open Stored (D)
variable {F : Ctx}

def sectionAt (a c : Idx F) : Form F := Formula.forallFreeTop (σ:=language) Kind.raw ((lit .here (up a)).iff
  ((lower .here (up c)).conj (guard top)))

def located (a c r : Idx F) := (lower a r).conj (sectionAt a c)

def initialP : Idx inputScope := .there (.there (.there (.there (.there (.there .here)))))
def initialW : Idx inputScope := .there (.there (.there (.there (.there .here))))
def initialMid : Idx inputScope := .there (.there (.there (.there .here)))
def initialQ : Idx inputScope := .there (.there (.there (.there (.there (.there (.there .here))))))
def initialLate : Idx inputScope := .there (.there (.there (.there (.there (.there (.there (.there .here)))))))
def initialR : Idx inputScope := .there (.there (.there .here))

abbrev before := Kind.raw :: Kind.raw :: inputScope
abbrev afterL := Kind.raw :: before
abbrev env := Kind.raw :: afterL

abbrev raise (a : Idx inputScope) : Idx env := up (up (up (up a)))
abbrev p : Idx env := raise initialP
abbrev w : Idx env := raise initialW
abbrev midPoint : Idx env := raise initialMid
abbrev latePoint : Idx env := raise initialLate
abbrev q : Idx env := raise initialQ
abbrev r : Idx env := raise initialR
abbrev W : Idx env := .here
abbrev L : Idx env := up .here
abbrev E : Idx env := up (up .here)
abbrev R : Idx env := up (up (up .here))

abbrev first : Form afterL := located .here (up (up (up initialP))) (up (up (up initialR)))
abbrev second : Form env := located W w r
abbrev middle := first :: liftHyps .raw opened
abbrev scope := second :: liftHyps .raw middle

abbrev Ranks := D scope (twoNames E W R L) (2^253+2^251)

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early
end
end
-- END Q5Bounds.Q5.Lower.Frontend.ForcingGraphEarly
