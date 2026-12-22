import Hub.CodeSiteMeasureSupportRank
import Two.Theory
import Hub.CodeSiteNumericBinderRows
import Hub.CodeSiteMeasureGraphBounds
import Hub.CodeJointProjectedRank
import Hub.CodePermutationCarrierRow
import Hub.CodeSiteRankCollectionLogic
import Hub.ForcingSignedBase
import Hub.CodeSiteRankCollectionListedNames
import Hub.CodeSiteRankOmegaRules
import Hub.ForcingMeasureSimplify
import Hub.CodeSetOrderPairs
import Hub.ForcingSignedForward
import Hub.CodeSiteMeasureMovesRead

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureSupportConclude
section




/-! # The seed lies in the image of the intersection

For each entry of the image graph, indexedness gives a short index.
At this index choose an original entry that hits the seed. The bridge
and functionality of the two graphs put the seed in the given image
value. The acceptance law now applies to the seed itself. -/
set_option pp.maxSteps 1000
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.SeedTests
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename)
open Measure (Pr take ap move specialize pad)
open Measure.Seed (indexed inAll atEach hasHit traced sliced hit mapHit mapEach)
open private Slices.rowHit from Hub.CodeSiteMeasureSupportRank
open private Fiber.unique from Hub.CodeSiteMeasureSupportRank
open private Line.rename_and Line.rename_ex from Hub.ClassCost

namespace SupportedIndex

variable {n : Nat} {Γ : List (HF.Formula n)}
  {a b i g G J δ s y : Fin n}

private theorem atBridge (eq : Order.EqEnv Γ)
    (fj : Pr Γ (functional J) 0) (fg : Pr Γ (functional G) 0)
    (v : Pr Γ (value J G i a) 25) (yes : Pr Γ (hit J s a) 24)
    (row : Pr Γ (entry G i y) 0) : Pr Γ (.mem s y) 400 := by
  let P := andF (entry J.succ a.succ 0) (entry G.succ i.succ 0)
  let Θ := P :: Γ.map (rename Fin.succ)
  have e := Order.added P Γ
  have pair : Pr Θ P 0 := take List.mem_cons_self
  have f : Pr Θ (functional G.succ) 0 := move e fg
  have r : Pr Θ (entry G.succ i.succ y.succ) 0 := move e row
  have first : Pr Θ (entry J.succ a.succ 0) 24 := pair.left (by intersection_bound)
  have second : Pr Θ (entry G.succ i.succ 0) 24 := pair.right (by intersection_bound)
  have same := Fiber.unique f r second
  let H := hit J.succ s.succ a.succ
  let A := entry J.succ a.succ 0
  have inc : ∀ p ∈ Θ, p ∈ H :: A :: Θ := fun _ h => .tail _ (.tail _ h)
  have fn : Pr Θ (functional J.succ) 0 := move e fj
  have m := hitOnRow (a:=a.succ) (a':=0) (s:=s.succ)
    (((eq.map e).push A).push H) (fn.weaken inc) (take (.tail _ List.mem_cons_self))
    (take List.mem_cons_self)
  have h := move e yes
  rw [mapHit] at h
  have mem := (m.inlineProof (Order.AtRank.extra A h)).inlineProof first
  have id := Order.AtRank.refl (k:=Measure.R) (by decide) (eq.map e) s.succ
  have z := ap (Order.AtRank.mem (by decide) (eq.map e) id same) mem
  exact pad (v.exE (p:=P) (q:=.mem s y) z (by unfold P; intersection_bound) (of_decide_eq_true rfl))
    (by decide)

private theorem fromBridge (law : Pr Γ (bridge g G J) 0) (i a : Fin n) :
    Pr Γ (.imp (entry g i a) (value J G i a)) 4 := by
  have first := specialize law i (by unfold value; intersection_bound)
  simp only [rename,Order.renameEntry,value,Line.rename_ex,Line.rename_and] at first
  have second := specialize first a (by intersection_bound)
  simp only [rename,Order.renameEntry,Line.rename_ex,Line.rename_and] at second
  exact second

private theorem atEntry (eq : Order.EqEnv Γ)
    (fj : Pr Γ (functional J) 0) (fg : Pr Γ (functional G) 0)
    (short : Pr Γ (indexed G δ) 0) (law : Pr Γ (bridge g G J) 0)
    (hits : Pr Γ (atEach g δ J s) 0)
    (row : Pr Γ (entry G i y) 0) : Pr Γ (.mem s y) 500 := by
  have cut : Pr Γ (.imp (entry G i y) (.mem i δ)) 4 :=
    specialize (specialize short i (by intersection_bound)) y (by intersection_bound)
  have ask : Pr Γ (.imp (.mem i δ) (hasHit g i J s)) 2 := by
    have k := specialize hits i (by intersection_bound)
    simp only [rename,hasHit,Line.rename_ex,Line.rename_and,Order.renameEntry,mapHit] at k
    exact k
  have found := ap ask (ap cut row)
  let P := andF (entry g.succ i.succ 0) (hit J.succ s.succ 0)
  let Θ := P :: Γ.map (rename Fin.succ)
  have e := Order.added P Γ
  have a : Pr Θ P 0 := take List.mem_cons_self
  have h : Pr Θ (bridge g.succ G.succ J.succ) 0 := by
    have k := move e law
    simp only [bridge,value,rename,Line.rename_ex,Line.rename_and,Order.renameEntry] at k
    exact k
  have step := fromBridge h i.succ 0
  have out := atBridge (a:=0) (i:=i.succ) (y:=y.succ) (s:=s.succ)
    (J:=J.succ) (G:=G.succ) (eq.map e) (move e fj) (move e fg)
    (ap step (a.left (by intersection_bound))) (a.right (by intersection_bound)) (move e row)
  exact pad (found.exE (p:=P) (q:=.mem s y) out (by unfold P; intersection_bound)
    (of_decide_eq_true rfl)) (by decide)

private theorem atEvery (eq : Order.EqEnv Γ)
    (fj : Pr Γ (functional J) 0) (fg : Pr Γ (functional G) 0)
    (short : Pr Γ (indexed G δ) 0) (law : Pr Γ (bridge g G J) 0)
    (hits : Pr Γ (atEach g δ J s) 0) : Pr Γ (every s G) 510 := by
  let P := entry G.succ.succ 1 0
  let Δ := Γ.map (rename Fin.succ)
  let Θ := P :: Δ.map (rename Fin.succ)
  have j : Force.extend Fin.succ Γ Δ := fun _ h => List.mem_map_of_mem h
  have e := Force.comp j (Order.added P Δ)
  have all := move e hits
  rw [mapEach] at all
  have v := atEntry (Γ:=Θ) (s:=s.succ.succ) (G:=G.succ.succ)
    (J:=J.succ.succ) (g:=g.succ.succ) (δ:=δ.succ.succ) (y:=0) (i:=1)
    (eq.map e) (move e fj) (move e fg) (move e short) (move e law) all
    (take List.mem_cons_self)
  exact v.impI.allI.allI.enlarge (by unfold P; intersection_bound) (by decide)

theorem conclude : Measure.Pr receipt (goal 5 2 3 0 1) 10000 := by
  let Θ := atEach 3 2 0 1 :: hit 0 1 5 :: receipt
  have inc : ∀ p ∈ receipt, p ∈ Θ := fun _ h => .tail _ (.tail _ h)
  have eq : Order.EqEnv Θ :=
    ⟨inc _ (List.get_mem receipt (0 : Fin 12)),inc _ (List.get_mem receipt (1 : Fin 12)),
      inc _ (List.get_mem receipt (2 : Fin 12)),inc _ (List.get_mem receipt (3 : Fin 12))⟩
  have fj : Pr Θ (functional 0) 0 := take (inc _ (List.get_mem receipt (4 : Fin 12)))
  have fg : Pr Θ (functional 8) 0 := take (inc _ (List.get_mem receipt (5 : Fin 12)))
  have short : Pr Θ (indexed 8 2) 0 := take (inc _ (List.get_mem receipt (8 : Fin 12)))
  have br : Pr Θ (bridge 3 8 0) 0 := take (inc _ (List.get_mem receipt (9 : Fin 12)))
  have yes := atEvery (s:=1) eq fj fg short br (take List.mem_cons_self)
  have seed := hitOnRow (s:=1) (a:=5) (a':=7) eq fj
    (take (inc _ (List.get_mem receipt (7 : Fin 12)))) (take (.tail _ List.mem_cons_self))
  have law : Pr Θ (accept 6 7 8) 0 := take (inc _ (List.get_mem receipt (10 : Fin 12)))
  have step : Pr Θ (.imp (.mem 1 7) (.imp (every 1 8) (.mem 1 6))) 2 :=
    specialize law 1 (of_decide_eq_true rfl)
  have mem := ap (ap step seed) yes
  have trace := Slices.rowHit (J:=0) (a:=4) (a':=6) (s:=1)
    (take (inc _ (List.get_mem receipt (6 : Fin 12)))) mem
  have needed : Pr receipt (.imp (hit 0 1 5) (.imp (atEach 3 2 0 1) (hit 0 1 4))) 600 :=
    trace.impI.impI.enlarge (of_decide_eq_true rfl) (by decide)
  have sl : Pr receipt (sliced 4 5 2 3) 0 := take (List.get_mem receipt (11 : Fin 12))
  have result : Pr receipt (traced 4 5 2 3 0 1) 624 := sl.andI needed (of_decide_eq_true rfl)
  unfold goal
  refine pad (Deriv.exI 4 (d:=624) ?_ (of_decide_eq_true rfl)) (by decide)
  exact result

end SupportedIndex
end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.SeedTests
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureSupportConclude

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureSupport
section



/-! # The support test in a trace frame -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.SeedTests
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
namespace SupportedIndex

theorem required {ps : List (HF.Formula 5)} (paid : test ∈ ps) (run : Collection.Cross.Run)
    (rooms : Collection.Cross.ReadyRooms (Funded.inputs ps))
    (payment : Collection.Payment (Funded.inputs ps)) :
    Required ps (Measure.Seed.Support.test 1 3 4 5 6) :=
  fromProof conclude paid ⟨run,rooms,payment⟩

end SupportedIndex
end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.SeedTests
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureSupport

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureResidueCardinal
section



/-! # The initial ordinal at the second check

Only ordinality and initiality are transferred through the cut.
An ordinal above κ contains the same set of natural numbers as κ.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.SeedTests
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename two three)
open GraphKit (depth)
open Measure.Pinned (targetSite validAt)
open Prepared.Bearing.HeadSite (expanded)
open Force (Pf T get pad comp carry checkAt named tr Bundle)
open private Listing.basis from Hub.CodeSiteBuildRows
open private Force.trRename from Hub.CodeSiteTagRank

variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {ps : List (HF.Formula 5)} {f : Fin n → Fin m} {α : Fin 19 → Fin n}
  {B W M L H k z J s j : Fin n} {t : Fin 6 → Fin n} {ρ : Fin 7 → Fin n}

attribute [local irreducible] Force.tr Force.checkAt

open Superhuge (subset both)
open Two (domain orderType)
open Force (edge carryValid carryEdge carryTr)
open Atoms.EqLogic (memAt eqAt active carryEq carryActive)
open Collection.Cross (Run ReadyRooms Boxes Up Down)
variable {x y p q S u : Fin n}

attribute [local irreducible] memAt eqAt

open Q5Bounds.Theory (ordinalFormula transitiveFormula)
open Superhuge (uncountableCardinal bijective)
open Checked.Card (initial numbersBelow)
namespace Larger
open Measure (Pr take specialize move)
open Collection.Cross (upMem downMem upEx downNot downImp downAnd)

def claim (k : Fin n) : HF.Formula n := andF (ordinalFormula k) (Checked.Card.initial k)

def BijUp : Prop := Up (bijective (0 : Fin 5) 1 2) (60*T)

private theorem transitive (k : Fin n) : Down (transitiveFormula k) (9*T) :=
  Down.raise (Collection.Cross.downAll (downImp (upMem 0 k.succ)
    (Collection.Cross.downAll (downImp (upMem 0 (1 : Fin (n+2)))
      (downMem 0 k.succ.succ) (of_decide_eq_true rfl)) (of_decide_eq_true rfl))
      (of_decide_eq_true rfl)) (of_decide_eq_true rfl)) (by decide)

theorem ordinal (k : Fin n) : Down (ordinalFormula k) (10*T) :=
  Down.raise (downAnd (transitive k) (Collection.Cross.downAll
    (downImp (upMem 0 k.succ) (transitive 0) (of_decide_eq_true rfl)) (of_decide_eq_true rfl))
      (of_decide_eq_true rfl)) (by decide)

theorem downward (bij : BijUp) : Down (claim (0 : Fin 3)) (61*T) :=
  Down.raise (downAnd (ordinal (0 : Fin 3)) (Collection.Cross.downAll
    (downImp (upMem 0 (1 : Fin 4))
      (downNot (upEx bij (by decide +kernel)) (by decide +kernel))
      (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide)

theorem project : Pr [uncountableCardinal (0 : Fin 3)] (claim 0) 72 := by
  have h : Pr [uncountableCardinal (0 : Fin 3)] (uncountableCardinal 0) 0 :=
    take List.mem_cons_self
  exact (h.left (by decide +kernel)).andI
    ((h.right (by decide +kernel)).right (by decide +kernel)) (by decide +kernel)

def facts : List (HF.Formula 7) := [uncountableCardinal 1, .mem 1 2, claim 2]

theorem above : Pr facts (numbersBelow 2) 160 := by
  have k : Pr facts (uncountableCardinal 1) 0 := take List.mem_cons_self
  have h : Pr facts (numbersBelow 1) 48 :=
    (k.right (by decide +kernel)).left (by decide +kernel)
  let P : HF.Formula 8 := andF (.mem 0 2) (.all (both (.mem 0 1) (number 0)))
  let Ξ := P :: facts.map (rename Fin.succ)
  have w : Pr Ξ P 0 := take List.mem_cons_self
  have e : Pr Ξ (.mem 2 3) 0 := take (.tail _ (.tail _ List.mem_cons_self))
  have c : Pr Ξ (claim 3) 0 := take (.tail _ (.tail _ (.tail _ List.mem_cons_self)))
  have t : Pr Ξ (transitiveFormula 3) 48 :=
    (c.left (by decide +kernel)).left (by decide)
  have incl : Pr Ξ (subset 2 3) 51 := Measure.ap (specialize t 2 (by decide)) e
  have m : Pr Ξ (.mem 0 3) 54 :=
    Measure.ap (specialize incl 0 (by decide)) (w.left (by decide +kernel))
  let Q : HF.Formula 9 := andF (.mem 0 4) (.all (both (.mem 0 1) (number 0)))
  have a : Pr Ξ (ex Q) 90 :=
    Deriv.exI 0 (m.andI (w.right (by decide +kernel)) (by decide +kernel)) (by decide +kernel)
  exact Measure.pad (h.exE (q:=numbersBelow 2) a (by decide +kernel) (by decide +kernel)) (by decide)

theorem combine : Pr facts (uncountableCardinal 2) 220 := by
  have h : Pr facts (claim 2) 0 := take (.tail _ (.tail _ List.mem_cons_self))
  exact Measure.pad ((h.left (by decide +kernel)).andI
    (above.andI (h.right (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide)

end Larger

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.SeedTests
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureResidueCardinal

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureResidueLarger
section



/-! # Lifting initiality on the checked edge

The ordinary deduction projecting initiality has nearly the full cost
of the assertion for κ. Cutting it into the transfer argument keeps the
two proof heights independent.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.SeedTests
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename two three)
open GraphKit (depth)
open Measure.Pinned (targetSite validAt)
open Prepared.Bearing.HeadSite (expanded)
open Force (Pf T get pad comp carry checkAt named tr Bundle)
open private Listing.basis from Hub.CodeSiteBuildRows
open private Force.trRename from Hub.CodeSiteTagRank

variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {ps : List (HF.Formula 5)} {f : Fin n → Fin m} {α : Fin 19 → Fin n}
  {B W M L H k z J s j : Fin n} {t : Fin 6 → Fin n} {ρ : Fin 7 → Fin n}

attribute [local irreducible] Force.tr Force.checkAt

open Superhuge (subset both)
open Two (domain orderType)
open Force (edge carryValid carryEdge carryTr)
open Atoms.EqLogic (memAt eqAt active carryEq carryActive)
open Collection.Cross (Run ReadyRooms Boxes Up Down)
variable {x y p q S u : Fin n}

attribute [local irreducible] memAt eqAt

open Q5Bounds.Theory (ordinalFormula transitiveFormula)
open Superhuge (uncountableCardinal bijective)
open Checked.Card (initial numbersBelow)
namespace Larger
open Measure (Pr take specialize move)
open Collection.Cross (upMem downMem upEx downNot downImp downAnd)

open private Collection.Cross.atThree Collection.Cross.atLinks
  from Hub.CodeSiteRankCollection

private theorem start (c : Frame ps Γ α W M L H t ρ j) :
    Pf Γ (tr (targetSite α) (α 13) (three (ρ 1) (ρ 1) (ρ 1)) (claim 0)) (319*T+1440) := by
  have h := c.card
  rw [show uncountableCardinal (1 : Fin 7) =
    rename (three 1 1 1) (uncountableCardinal 0) from rfl,Force.trRename,SetArithmetic.three_map] at h
  have ns := c.ready.names 1
  have r : Bundle.Ready Γ (targetSite α) (α 13) (three (ρ 1) (ρ 1) (ρ 1))
      [uncountableCardinal 0] (319*T) := by
    refine ⟨⟨fun P i => ?_⟩,c.ready.live,Fin.cases ns (Fin.cases ns (Fin.cases ns fun i => i.elim0))⟩
    obtain rfl := List.mem_singleton.mp i
    exact h
  exact r.force project le_rfl (by
    intro P i
    obtain rfl := List.mem_singleton.mp i
    decide +kernel) (Listing.basis c.head.origin).order (by decide)

private theorem oneSend (c : TraceFrame ps Γ α W M L H t ρ j S u)
    (a : Transport ps) (bij : BijUp)
    (k : Pf Γ (.mem x S) T) (arrow : Pf Γ (entry (α 5) x y) (21*T))
    (h : Pf Γ (tr (targetSite α) (α 13) (three x x x) (claim 0)) 0) :
    Pf Γ (tr (targetSite α) (α 13) (three y y y) (claim 0)) (291*T) := by
  have e := c.frame.head.origin
  have A := Listing.basis e
  let P := entry (α 5) x y
  have i := Force.addContext Γ P
  have l : Pf (P::Γ) P T := get List.mem_cons_self
  have live := Collection.Cross.atThree (Q:=fun z => Pf (P::Γ) (.mem z S) T)
    (x:=x) (y:=x) (z:=x) (Order.extra P k) (Order.extra P k) (Order.extra P k)
  have links := Collection.Cross.atLinks (x:=x) (y:=x) (z:=x)
    (x':=y) (y':=y) (z':=y) l l l
  have pin := Force.self A.order c.frame.ready.live
  have sent := Run.send a.run (σ:=three x x x) (τ:=three y y y)
    (P:=claim 0) a.rooms a.paid (comp e i) (c.dom.map i)
    (Order.extra P c.frame.ready.live) (pad (Order.extra P pin) (by decide))
    live links (by decide +kernel) (downward bij) (by decide) (pad (Order.extra P h) (by decide))
  exact pad (sent.inlineProof arrow) (by decide)

private theorem send (c : TraceFrame ps Γ α W M L H t ρ j S u)
    (a : Transport ps) (bij : BijUp)
    (h : Pf Γ (tr (targetSite α) (α 13) (three (ρ 1) (ρ 1) (ρ 1)) (claim 0)) 0) :
    Pf Γ (tr (targetSite α) (α 13) (three (ρ 2) (ρ 2) (ρ 2)) (claim 0)) (300*T) := by
  obtain ⟨m,b,_,_,_,_,_,_,_,_,ms,bs,l,e₂,r⟩ := c.checkPair a
  have k := pad (c.dom.old c.frame.head.left) (show 0+0+2^115 ≤ T by decide)
  have h₁ := oneSend c a bij k l h
  let B := tr (targetSite α) (α 13) (three m m m) (claim 0)
  have i := Force.addContext Γ B
  have h₂ := oneSend (x:=m) (y:=b) (c.map i) a bij (Order.extra B ms)
    (Order.extra B e₂) (get List.mem_cons_self)
  have s₁ : Pf Γ (tr (targetSite α) (α 13) (three b b b) (claim 0)) (292*T) := by
    have d := lowTr (a:=claim (0 : Fin 3)) (targetSite α) (α 13) (three m m m) (by decide +kernel)
    have d' := lowTr (a:=claim (0 : Fin 3)) (targetSite (id ∘ α)) ((id ∘ α) 13)
      (three b b b) (by decide +kernel)
    apply (h₁.cut h₂).enlarge _ (by decide)
    simp only [price,Force.K,depth];omega
  let B' := tr (targetSite α) (α 13) (three b b b) (claim 0)
  have h₃ := oneSend (x:=b) (y:=ρ 2) (c.map (Force.addContext Γ B')) a bij (Order.extra B' bs)
    (Order.extra B' r) (get List.mem_cons_self)
  have d := lowTr (a:=claim (0 : Fin 3)) (targetSite α) (α 13) (three b b b) (by decide +kernel)
  have d' := lowTr (a:=claim (0 : Fin 3)) (targetSite (id ∘ α)) ((id ∘ α) 13)
    (three (ρ 2) (ρ 2) (ρ 2)) (by decide +kernel)
  apply (s₁.cut h₃).enlarge _ (by decide)
  simp only [price,Force.K,depth];omega

theorem lift (c : TraceFrame ps Γ α W M L H t ρ j S u)
    (a : Transport ps) (bij : BijUp) :
    Pf Γ (tr (targetSite α) (α 13) ρ (claim 2)) (319*T+1500) := by
  let P := tr (targetSite α) (α 13) (three (ρ 1) (ρ 1) (ρ 1)) (claim 0)
  have i := Force.addContext Γ P
  have h := send (c.map i) a bij (get List.mem_cons_self)
  rw [show claim (2 : Fin 7) = rename (three 2 2 2) (claim 0) from rfl,
    Force.trRename,SetArithmetic.three_map]
  have d := lowTr (a:=claim (0 : Fin 3)) (targetSite α) (α 13)
    (three (ρ 1) (ρ 1) (ρ 1)) (by decide +kernel)
  have d' := lowTr (a:=claim (0 : Fin 3)) (targetSite (id ∘ α)) ((id ∘ α) 13)
    (three ((id ∘ ρ) 2) ((id ∘ ρ) 2) ((id ∘ ρ) 2)) (by decide +kernel)
  apply ((start c.frame).cut h).enlarge _ (by decide)
  simp only [price,Force.K,depth]
  omega

theorem card (a : Transport ps) (bij : BijUp) :
    Required ps (uncountableCardinal 2) := by
  intro n Γ α W M L H t ρ j S u c
  have b : Bundle.Ready Γ (targetSite α) (α 13) ρ facts (319*T+1500) := by
    refine ⟨⟨fun P i => ?_⟩,c.frame.ready.live,c.frame.ready.names⟩
    simp only [facts,List.mem_cons,List.not_mem_nil,or_false] at i
    rcases i with rfl|rfl|rfl
    · exact pad c.frame.card (by decide)
    · exact pad c.frame.edge (by decide)
    · exact lift c a bij
  have v := b.force combine le_rfl (by
    simp only [facts,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
    decide +kernel) (Listing.basis c.frame.head.origin).order (by decide)
  exact pad v (by decide)

end Larger

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.SeedTests
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureResidueLarger

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteRankCollectionLevelsClosed
section




noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Collection.Cross
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename two)
open GraphKit (depth closedF)
open Order.Compose (Hit Goal done level)
open Force (Pf T get ap pad carry comp)
open Measure.Pinned
open Prepared.Bearing.HeadSite (expanded graphSlots)
open Q5Bounds.DoughertyJech.Embeddings
open private Line.rename_and Line.rename_comp from Hub.ClassCost
open private Union.opening from Hub.CodeSiteRankUnionProjectionRow
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {Ω : List (HF.Formula 1)} {α : Fin 19 → Fin n}
  {U V W M H L S x y z t e : Fin n}

open Decide
open Order.Compose (up)
open private setupLaws from Hub.CodeSearchProject
open private Symmetry.Image.atLevel from Hub.CodeJointProjectedRank
open Q5Bounds.Theory (transitiveFormula)

private theorem downwardLevel (a : CheckRank.Frame Γ t U) :
    Goal Γ (transitiveFormula U) (2^101+16) := by
  let P := HF.Formula.mem 0 U.succ
  let Q := HF.Formula.mem 0 (1 : Fin (n+2))
  have i := Order.added P Γ
  have j := Order.added Q (P :: Γ.map (rename Fin.succ))
  have k := Greatest.Permutation.Diagonal.down (x:=1) (y:=0) (a.map (comp i j))
    (carry j (get (u:=P) (d:=0) List.mem_cons_self)) (get (d:=0) List.mem_cons_self)
  exact (done k).imp.all.imp.all.raise (by decide)

private theorem pairedLevel (a : CheckRank.Frame Γ t U)
    (pair : Order.pairLaw n ∈ Γ) (zero : Pf Γ (ex (empty 0)) 512)
    (l : Pf Γ (.mem x U) 0) (r : Pf Γ (.mem y U) 0) (o : Pf Γ (VonNeumannArithmetic.ordered x y z) 0) :
    Pf Γ (.mem z U) (2^221) := by
  apply pad (d:=max 512 (2^220)+48) _ (by decide)
  refine Atoms.Equation.openOne (e:=2^220) zero (of_decide_eq_true rfl)
    (of_decide_eq_true rfl) ?_
  intro Δ i h
  exact Symmetry.Image.atLevel (x:=0) (t:=x.succ) (r:=y.succ) (j:=z.succ) (a.map i)
    (Graph.carryPair i pair) h (pad (carry i l) (by decide))
    (pad (carry i r) (by decide)) (pad (carry i o) (by decide))

/-- The very level witness under consideration is transitive and closed
    under VonNeumannArithmetic.ordered pairs, by the two-step rank bound at a regular index. -/
theorem levelClosed (e : Force.extend α (expanded (target (site Ω))) Γ)
    (a : CheckRank.Frame Γ t U) : Pf Γ (closedF U) (2^222) := by
  let Λ := Prepared.Bearing.HeadSite.Five.initial (site Ω)
  have laws := (setupLaws Λ).map (comp (Select.headExtension (setupTheory Λ)) e)
  let D := ((Γ.map (rename Fin.succ)).map (rename Fin.succ)).map (rename Fin.succ)
  let P := HF.Formula.mem 2 U.succ.succ.succ
  let Q := HF.Formula.mem 1 U.succ.succ.succ
  let R := VonNeumannArithmetic.ordered 2 1 (0 : Fin (n+3))
  have i := comp (up Γ) (comp (up _) (up _))
  have j := comp (Force.addContext D P) (comp (Force.addContext _ Q) (Force.addContext _ R))
  have z := pairedLevel (x:=2) (y:=1) (z:=0) (a.map (comp i j))
    (Graph.carryPair (comp i j) laws.pair) (carry (comp i j) (NumberCases.obtainZero laws.nums.seed))
    (get (.tail _ (.tail _ List.mem_cons_self))) (get (.tail _ List.mem_cons_self))
    (get List.mem_cons_self)
  exact ((downwardLevel a).leftRight (done z).imp.imp.imp.all.all.all).raise (by decide)
    (of_decide_eq_true rfl)

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Collection.Cross
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteRankCollectionLevelsClosed

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteRankCollectionLevelsOffer
section


noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Collection.Cross
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename two)
open GraphKit (depth closedF)
open Order.Compose (Hit Goal done level)
open Force (Pf T get ap pad carry comp)
open Measure.Pinned
open Prepared.Bearing.HeadSite (expanded graphSlots)
open Q5Bounds.DoughertyJech.Embeddings
open private Line.rename_and Line.rename_comp from Hub.ClassCost
open private Union.opening from Hub.CodeSiteRankUnionProjectionRow
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {Ω : List (HF.Formula 1)} {α : Fin 19 → Fin n}
  {U V W M H L S x y z t e : Fin n}

open Decide
open GraphKit.Orders (regularF)
open Source.Forcing.Realize (tests)
open Order.Compose (renLevel renReg)
open private Line.rename_ex from Hub.ClassCost

/-- The bound test first fixes a regular index over the old one. Its
    level comes with the assertion that the box contains every subset. -/
def full (U H : Fin n) := HF.Formula.all (.imp (Relations.subF U.succ 0) (.mem 0 H.succ))

def cabin (U t H : Fin n) := andF (level t U) (full U H)

def stage (t x H : Fin n) :=
  andF (.mem x t) (andF (regularF t) (ex (cabin 0 t.succ H.succ)))

theorem boundShape (H x : Fin n) :
    binary Source.Forcing.Realize.bound H x = andF (closedF H) (ex (stage 0 x.succ H.succ)) := by
  simp only [binary,Source.Forcing.Realize.bound,Line.rename_and,Line.rename_ex,rename,Line.rename_comp,
    SetArithmetic.two_map]
  rfl

theorem boundSize : depth Source.Forcing.Realize.bound ≤ 380 := by
  simp only [Source.Forcing.Realize.bound,GraphKit.depth_ex,GraphKit.depth_and,GraphKit.depth_rename,depth]
  decide +kernel

private theorem allSubsets (a : CheckRank.Frame Γ x U) (b : CheckRank.Frame Γ t H)
    (lt : Pf Γ (.mem x t) 0) : Pf Γ (full U H) (2^121) := by
  let P := Relations.subF U.succ (0 : Fin (n+1))
  have i := Order.added P Γ
  have h := CheckRank.subsetIn (U:=0) (a.map i) (b.map i) (carry i lt)
    (get (u:=P) (d:=0) List.mem_cons_self)
  exact (done h).imp.all.raise (by decide) (of_decide_eq_true rfl)

private theorem atStage (a : CheckRank.Frame Γ y U) (b : CheckRank.Frame Γ t H)
    (xy : Pf Γ (.mem x y) 0) (yt : Pf Γ (.mem y t) 0) :
    Goal Γ (ex (stage 0 x.succ H.succ)) (2^122) := by
  refine Goal.raise (d:=2^121+96) ?_ (by decide)
  refine Goal.witness y ?_
  simp only [stage,Line.rename_and,Line.rename_ex,rename,renReg,cabin,renLevel]
  exact ((done xy).leftRight ((done a.reg).leftRight (Goal.witness U
    (by rw [Line.rename_and,renLevel]
        exact (done a.lev).leftRight (done (allSubsets a b yt)))))).raise (by decide)

theorem offer (e : Force.extend α (expanded (target (site Ω))) Γ)
    (b : CheckRank.Frame Γ t H)
    (reg : Pf Γ (regularF y) 0) (xy : Pf Γ (.mem x y) 0) (yt : Pf Γ (.mem y t) 0) :
    Pf Γ (binary Source.Forcing.Realize.bound H x) (2^223) := by
  have a := (b.below (pad yt (by decide))).existsLevel
  have i := Union.opening a
  have r := carry i reg
  rw [renReg] at r
  have k : CheckRank.Frame _ y.succ 0 :=
    ⟨b.ground.map i,pad r (by decide),pad a.opened.pf (by decide)⟩
  rw [boundShape]
  have h := atStage (x:=x.succ) k (b.map i) (carry i xy) (carry i yt)
  have sm : depth (andF (closedF H) (ex (stage 0 x.succ H.succ))) ≤ 430 := by
    rw [← boundShape,binary,GraphKit.depth_rename]
    exact boundSize.trans (by decide)
  refine pad (a.elim (e:=2^222+24) ?_ sm) (by decide)
  simp only [Line.rename_and,Line.rename_ex,stage,cabin,renReg,rename,renLevel]
  exact (done (levelClosed (comp e i) (b.map i))).leftRight h

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Collection.Cross
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteRankCollectionLevelsOffer

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteRankCollectionLevelsReflect
section


noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Collection.Cross
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename two)
open GraphKit (depth closedF)
open Order.Compose (Hit Goal done level)
open Force (Pf T get ap pad carry comp)
open Measure.Pinned
open Prepared.Bearing.HeadSite (expanded graphSlots)
open Q5Bounds.DoughertyJech.Embeddings
open private Line.rename_and Line.rename_comp from Hub.ClassCost
open private Union.opening from Hub.CodeSiteRankUnionProjectionRow
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {Ω : List (HF.Formula 1)} {α : Fin 19 → Fin n}
  {U V W M H L S x y z t e : Fin n}

open Decide
open GraphKit.Orders (regularF)
open Source.Forcing.Realize (tests)
open Order.Compose (renLevel renReg)
open private Line.rename_ex from Hub.ClassCost

open private Order.Given Order.Given.mk Order.Given.pf Order.Given.left Order.Given.right Order.Given.split
  from Hub.CodeEquationForward
open private Prepared.Bearing.anchorDepth from Hub.ForcingPinnedTest
open private Prepared.Bearing.Pin.reg from Hub.ForcingMeasureRegistryMap
open Prepared.Bearing (anchor)

private theorem middle {j : Fin 8 → Fin n} (p : Pf Γ (rename j anchor) 0) :
    Pf Γ (regularF (j 5)) 512 ∧ Pf Γ (.mem (j 4) (j 5)) 512 ∧ Pf Γ (.mem (j 5) (j 6)) 512 := by
  have a := Order.Given.mk p ((GraphKit.depth_rename j anchor).le.trans
    (Prepared.Bearing.anchorDepth.trans (by decide)))
  have u := Order.Given.left (Order.Given.split a)
  have k₁ := Order.Given.left (Order.Given.split u)
  have k₂ := Order.Given.right (Order.Given.split k₁)
  have k₃ := Order.Given.right (Order.Given.split k₂)
  have k₄ := Order.Given.right (Order.Given.split k₃)
  have k₅ := Order.Given.right (Order.Given.split k₄)
  have c₁ := Order.Given.left (Order.Given.split (Order.Given.right (Order.Given.split u)))
  have c₂ := Order.Given.right (Order.Given.split c₁)
  have c₃ := Order.Given.right (Order.Given.split c₂)
  have c₄ := Order.Given.right (Order.Given.split c₃)
  exact ⟨Prepared.Bearing.Pin.reg (Order.Given.left (Order.Given.split k₅)) (by decide),
    pad (Order.Given.pf (Order.Given.left (Order.Given.split c₄))) (by decide),
    pad (Order.Given.pf (Order.Given.right (Order.Given.split c₄))) (by decide)⟩

/-- Use the final level as a preliminary enclosure of the level at the
    fifth index. Only this preliminary test uses the fifth index. -/
private theorem offerAt (e : Force.extend α (expanded (target (site Ω))) Γ)
    (a : Domain Γ α W M L S) :
    Pf Γ (binary Source.Forcing.Realize.bound M (α 9)) (2^224) := by
  have p := carry e (Prepared.Bearing.HeadSite.asAnchor (Prepared.Bearing.HeadSite.full _))
  rw [Line.rename_comp] at p
  let P := rename (α ∘ graphSlots) anchor
  have r := middle (j:=α ∘ graphSlots) (get (Γ:=P :: Γ) List.mem_cons_self)
  let R := regularF (α 10)
  let A := HF.Formula.mem (α 9) (α 10)
  let B := HF.Formula.mem (α 10) (α 11)
  let Δ := B :: A :: R :: P :: Γ
  have i : Force.extend id Γ Δ := Atoms.EqLogic.keep fun _ h =>
    .tail _ (.tail _ (.tail _ (.tail _ h)))
  have w := offer (x:=α 9) (y:=α 10) (comp e i) (a.data.high.map i)
    (get (.tail _ (.tail _ List.mem_cons_self))) (get (.tail _ List.mem_cons_self))
    (get List.mem_cons_self)
  exact pad ((((w.inlineProof (Order.extra A (Order.extra R r.2.2))).inlineProof
    (Order.extra R r.2.1)).inlineProof r.1).inlineProof p) (by decide)

theorem reflectAt (e : Force.extend α (expanded (target (site Ω))) Γ)
    (a : Domain Γ α W M L S) :
    Hit Γ (ex (ready Source.Forcing.Realize.bound (α 5).succ 0 (α 9).succ)) (2^225) := by
  have g := (registryAt _).map e
  have j : Pf Γ (entry (α 5) (α 9) (α 11)) (2^224) :=
    pad (carry e (lastArrow _)) (by decide)
  have r : GraphKit.Clause.reflect Source.Forcing.Realize.bound ∈ tests.clauses :=
    List.mem_append_right _ (.tail _ (.tail _ List.mem_cons_self))
  refine ⟨pad (g.obtainSource r (boundSize.trans (by decide)) j (offerAt e a)) (by decide),?_⟩
  have im : depth (image (α 5).succ 0) = 27 := rfl
  simp only [GraphKit.depth_ex,ready,GraphKit.depth_and,im,binary,GraphKit.depth_rename]
  have s := boundSize
  omega

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Collection.Cross
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteRankCollectionLevelsReflect

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteRankCollectionLevels
section


noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Collection.Cross
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename two)
open GraphKit (depth closedF)
open Order.Compose (Hit Goal done level)
open Force (Pf T get ap pad carry comp)
open Measure.Pinned
open Prepared.Bearing.HeadSite (expanded graphSlots)
open Q5Bounds.DoughertyJech.Embeddings
open private Line.rename_and Line.rename_comp from Hub.ClassCost
open private Union.opening from Hub.CodeSiteRankUnionProjectionRow
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {Ω : List (HF.Formula 1)} {α : Fin 19 → Fin n}
  {U V W M H L S x y z t e : Fin n}

open Decide
open GraphKit.Orders (regularF)
open Source.Forcing.Realize (tests)
open Order.Compose (renLevel renReg)
open private Line.rename_ex from Hub.ClassCost

variable {Y : Fin n}

/-- Downward closure is applied to the level itself. We obtain V as
    its image and need no assertion that its image index is regular. -/
private theorem liftLevel (e : Force.extend α (expanded (target (site Ω))) Γ)
    (hy : Pf Γ (entry (α 5) H Y) 0)
    (u : Hit Γ (full U H) 24) :
    Pf Γ (.mem U H) 128 ∧ Hit Γ (image (α 5) U) 512 := by
  let P := HF.Formula.mem 0 U.succ
  have ll : Pf Γ (Relations.subF U U) 6 :=
    (done (get (Γ:=P :: Γ.map (rename Fin.succ)) (u:=P) (d:=0)
      List.mem_cons_self)).imp.all (of_decide_eq_true rfl)
  have l : Pf Γ (.mem U H) 128 := pad ((u.atSlot U).ap ll).pf (by decide)
  have down : Hit Γ (downward (α 5)) 192 :=
    ⟨carry e (downwardAt _),of_decide_eq_true rfl⟩
  have inH := (((down.atSlot H).atSlot Y).ap hy).atSlot U
  exact ⟨l,(inH.ap l).pad (by decide)⟩

private theorem installLevel (e : Force.extend α (expanded (target (site Ω))) Γ)
    (a : Domain Γ α W M L S) (hy : Pf Γ (entry (α 5) H Y) 0)
    (c : Pf Γ (closedF H) 48)
    (m : Pf Γ (.mem (α 9) t) 24) (b : CheckRank.Frame Γ t U)
    (sub : Hit Γ (full U H) 24)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ H U V, Levels Δ (f (α 5)) (f L) H U V → Pf Δ .bot d) :
    Pf Γ .bot (max d T+128) := by
  obtain ⟨small,im⟩ := liftLevel e hy sub
  have i := Union.opening im
  have B : Signed.Absolute.Box Γ H T := ⟨b.ground.equality,pad c (by decide),by decide⟩
  have A : Signed.Absolute.Box Γ U T :=
    ⟨b.ground.equality,pad (levelClosed e b) (by decide),by decide⟩
  refine pad (im.elim (p:=.bot) (e:=d) ?_ (of_decide_eq_true rfl)) (by unfold T; omega)
  refine done (go i H.succ U.succ 0 ⟨B.map i,A.map i,
    ⟨Y.succ,pad (carry i hy) (by decide)⟩,pad im.opened.pf (by decide),
    pad (carry i small) (by decide),?_,?_⟩)
  · intro k Θ g j X s
    have w : Hit Θ (full (g U.succ) (g H.succ)) 24 := sub.map (comp i j)
    exact pad ((w.atSlot X).ap s).pf (by decide)
  · intro k Θ g j X s
    have r := comp i j
    exact pad (CheckRank.subsetIn (a.data.low.map r) (b.map r) (carry r m) s) (by decide)

private theorem append {j : Fin n → Fin m} (_ : Force.extend j Γ Δ) (P : HF.Formula m) :
    Force.extend id Δ (P :: Δ) := Force.addContext _ _

private theorem unpackBound (e : Force.extend α (expanded (target (site Ω))) Γ)
    (a : Domain Γ α W M L S) (hy : Pf Γ (entry (α 5) H Y) 0)
    (h : Pf Γ (binary Source.Forcing.Realize.bound H (α 9)) 24)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ H U V, Levels Δ (f (α 5)) (f L) H U V → Pf Δ .bot d) :
    Pf Γ .bot (max d T+512) := by
  have t := Hit.mk h (show depth (binary Source.Forcing.Realize.bound H (α 9)) ≤ 430 by
    rw [binary,GraphKit.depth_rename]; exact boundSize.trans (by decide))
  rw [boundShape] at t
  have i := Union.opening t.right
  have r := t.right.opened
  have j := Union.opening r.right.right
  have k := r.right.right.opened
  have ij := comp i j
  let P := regularF (1 : Fin (n+2))
  have l := append ij P
  have f := comp ij l
  have B : CheckRank.Frame _ (1 : Fin (n+2)) 0 :=
    ⟨a.data.low.ground.map f,get List.mem_cons_self,Order.extra P k.left.pf⟩
  have g := installLevel (H:=H.succ.succ) (Y:=Y.succ.succ) (comp e f) (a.map f)
    (carry f hy) (carry f t.left.pf) (carry (comp j l) r.left.pf) B (k.right.under P)
    (fun w => go (comp f w))
  have w := carry j r.right.left.pf
  rw [renReg] at w
  have q := g.inlineProof w
  have u := r.right.right.elim (p:=.bot) (done q) (of_decide_eq_true rfl)
  exact pad (t.right.elim (p:=.bot) (done u) (of_decide_eq_true rfl)) (by unfold T; omega)

theorem withLevels (e : Force.extend α (expanded (target (site Ω))) Γ)
    (a : Domain Γ α W M L S)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ H U V, Levels Δ (f (α 5)) (f L) H U V → Pf Δ .bot d) :
    Pf Γ .bot (max d (2*T)+T) := by
  have t := reflectAt e a
  have i := Union.opening t
  have p := t.opened
  have j := Union.opening p.left
  have f := comp i j
  have b := carry j p.right.pf
  rw [renBinary] at b
  have z := unpackBound (H:=1) (Y:=0) (comp e f) (a.map f) p.left.opened.pf b
    (fun w => go (comp f w))
  have u := p.left.elim (p:=.bot) (done z) (of_decide_eq_true rfl)
  exact pad (t.elim (p:=.bot) (done u) (of_decide_eq_true rfl)) (by unfold T; omega)

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Collection.Cross
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteRankCollectionLevels

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteRankCollectionScope
section



/-! # Weaken the chosen ranks into the context containing the two truth markers -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Collection.Cross
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename two)
open GraphKit (depth closedF)
open Order.Compose (Hit Goal done level)
open Force (Pf T get ap pad carry comp)
open Measure.Pinned
open Prepared.Bearing.HeadSite (expanded graphSlots)
open Q5Bounds.DoughertyJech.Embeddings
open private renameId from Hub.CodeSetBlock
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {Ω : List (HF.Formula 1)} {α : Fin 19 → Fin n}
  {U V W M H L S x y z t e : Fin n}

theorem Levels.map (b : Levels Γ e L H U V) (j : Force.extend f Γ Δ) :
    Levels Δ (f e) (f L) (f H) (f U) (f V) := by
  obtain ⟨Y,p⟩ := b.witness
  exact ⟨b.box.map j,b.left.map j,⟨f Y,carry j p⟩,carry j b.linked,carry j b.small,
    fun i => b.subs (comp j i),fun i => b.lift (comp j i)⟩

theorem withScope (paid : Payment Ω) : WithScope Ω := by
  intro n Γ α e W M L S a d go
  refine pad (withLevels (d:=d+2000) e a ?_) (by unfold T; omega)
  intro m Δ f i H U V b
  refine withTags (comp e i) (a.map i) b ?_
  intro l Θ g j tags
  have k := comp i j
  have p := b.map j
  refine go k (g H) (g U) (g V) (p.toScope (paidAt (comp e k) paid) tags) ?_ (p.names (a.map k))
  intro r Ξ z t X sub
  exact pad (p.lift t X sub) (by decide)

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Collection.Cross
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteRankCollectionScope

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureResidueFunded
section






/-! # The remaining seed obligations after both cardinal proofs

The signed point transfer, its rank witnesses and its collection rules
are already available at the funded head. No extra filter is used here.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.SeedTests
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename two three)
open GraphKit (depth)
open Measure.Pinned (targetSite validAt)
open Prepared.Bearing.HeadSite (expanded)
open Force (Pf T get pad comp carry checkAt named tr Bundle)
open private Listing.basis from Hub.CodeSiteBuildRows
open private Force.trRename from Hub.CodeSiteTagRank

variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {ps : List (HF.Formula 5)} {f : Fin n → Fin m} {α : Fin 19 → Fin n}
  {B W M L H k z J s j : Fin n} {t : Fin 6 → Fin n} {ρ : Fin 7 → Fin n}

attribute [local irreducible] Force.tr Force.checkAt

open Superhuge (subset both)
open Two (domain orderType)
open Force (edge carryValid carryEdge carryTr)
open Atoms.EqLogic (memAt eqAt active carryEq carryActive)
open Collection.Cross (Run ReadyRooms Boxes Up Down)
variable {x y p q S u : Fin n}

attribute [local irreducible] memAt eqAt

open Collection.Cross (withScope upPointed upBijective)

theorem orderUp : OrderUp := upPointed (0 : Fin 4) 2

theorem Transport.funded (ps : List (HF.Formula 5)) : Transport ps :=
  Transport.ofPoints Measure.Pinned.Signed.Calc.run (withScope Funded.collectionPaid)
    Funded.collectionPaid orderUp

theorem largerCardinal (ps : List (HF.Formula 5)) :
    Required ps (Superhuge.uncountableCardinal 2) := by
  intro n Γ α W M L H t ρ j S u c
  exact Larger.card (Transport.funded ps) (upBijective (0 : Fin 5) 1 2) c

theorem outstanding
    (fiber : Required ps (Measure.Seed.fiber 4 5 6 2))
    (support : Required ps (Measure.Seed.Support.test 1 3 4 5 6))
    (down : Required ps (Measure.down 0))
    (first : Required ps (Measure.first 1 2))
    (next : Required ps (Measure.next 1 2))
    (slice : ∀ z, Required ps (Measure.Seed.slice z 4 5 6 2)) :
    Outstanding ps :=
  ⟨fiber,support,largerCardinal ps,down,first,next,slice⟩

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.SeedTests
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureResidueFunded

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureRestriction
section






/-! # Relativizing a huge pair in the lower listing

Construct the region at the very name carried in slot zero. The power
set input comes from the lower decision procedure. None of the laws
being proved about the measure occur among the premises. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.SeedTests
open Q5Bounds.Q5.Lower
open LaverWA0
open SetArithmetic (rename)
open CodeInduction
open GraphKit (depth depth_rename)
open Force (T Bundle Pf tr pad)
open Q5Bounds.Frontend.SetProof.Order (closed)
open Measure.Pinned (targetSite)
open private Force.trRename from Hub.CodeSiteTagRank
open private Listing.basis from Hub.CodeSiteBuildRows
open private closedAt from Hub.ForcingMeasureSimplify

namespace Restriction

private def hypotheses : List (HF.Formula 7) :=
  [closed 7 Order.eqRefl, closed 7 Order.eqSymm, closed 7 Order.eqTrans,
    closed 7 Order.eqMem, rename (fun _ => 0) Line.regionF]

private theorem small : ∀ q ∈ hypotheses, depth q ≤ 2^220 := by
  intro q i
  simp only [hypotheses,List.mem_cons,List.not_mem_nil,or_false] at i
  rcases i with rfl|rfl|rfl|rfl|rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  rw [depth_rename]
  exact Line.region_depth.trans (by decide)

private theorem env : Measure.Restrict.Assumptions hypotheses 0 :=
  ⟨⟨List.get_mem hypotheses (0 : Fin 5), List.get_mem hypotheses (1 : Fin 5),
     List.get_mem hypotheses (2 : Fin 5), List.get_mem hypotheses (3 : Fin 5)⟩,
    Measure.take (List.get_mem hypotheses (4 : Fin 5))⟩

attribute [local irreducible] tr

theorem required {ps : List (HF.Formula 5)}
    (head : Power.Recode.AtHead (Funded.inputs ps))
    (derive : ∀ {Γ : List (HF.Formula 7)}, Measure.Restrict.Assumptions Γ 0 →
      Measure.Pr Γ (Measure.down 0) (10^10)) :
    Required ps (Measure.down 0) := by
  intro n Γ α W M L H t ρ j S u c
  have h := c.frame.head
  have A := Listing.basis h.origin
  have reg := regionAt (Power.powers Funded.powerPaid
    (Power.Recode.ofDecision Funded.recodePaid head))
    (common (pairing _) (Union.bounded Funded.unionPaid))
    (Listing.omega Funded.numerals) h.origin h.un
  have E := ForcedUnique.equalities (h:=129*T) A h.un.closure c.frame.ready.live (by decide)
  have b : Bundle.Ready Γ (targetSite α) (α 13) ρ hypotheses (129*T) := by
    refine ⟨⟨fun q i => ?_⟩,c.frame.ready.live,c.frame.ready.names⟩
    simp only [hypotheses,List.mem_cons,List.not_mem_nil,or_false] at i
    rcases i with rfl|rfl|rfl|rfl|rfl
    · exact closedAt E.refl
    · exact closedAt E.symm
    · exact closedAt E.trans
    · exact closedAt E.mem
    rw [Force.trRename]
    exact reg
  exact pad (b.force (derive env) le_rfl small A.order (by decide)) (by decide)

end Restriction
end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.SeedTests
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureRestriction

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureReturnDense
section



/-! Choose representatives in the critical universe by density. Lower the first equality along the second refinement, and transport the two argument slots at once. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.SeedTests
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename two three)
open GraphKit (depth)
open Measure.Pinned (targetSite validAt)
open Prepared.Bearing.HeadSite (expanded)
open Force (Pf T get pad comp carry checkAt named tr Bundle)
open private Listing.basis from Hub.CodeSiteBuildRows
open private Force.trRename from Hub.CodeSiteTagRank

variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {ps : List (HF.Formula 5)} {f : Fin n → Fin m} {α : Fin 19 → Fin n}
  {B W M L H k z J s j : Fin n} {t : Fin 6 → Fin n} {ρ : Fin 7 → Fin n}

attribute [local irreducible] Force.tr Force.checkAt

open Superhuge (subset both)
open Two (domain orderType)
open Force (edge carryValid carryEdge carryTr)
open Atoms.EqLogic (memAt eqAt active carryEq carryActive)
open Collection.Cross (Run ReadyRooms Boxes Up Down)
variable {x y p q S u : Fin n}

attribute [local irreducible] memAt eqAt

open Collection.Cross (upEx upAnd upMem)
open private Collection.Cross.atThree Collection.Cross.atLinks
  from Hub.CodeSiteRankCollection

namespace Back
variable {D : HF.Formula 3} {r a b : Fin n}
open private Union.botAt from Hub.CodeSiteRankPowerEntry
open Collection (changeSlots advance relate nextEdge)
open Foundation (carryMem)

def Raw (ps : List (HF.Formula 5)) (P : HF.Formula 3) : Prop :=
  ∀ {n} {Γ : List (HF.Formula n)} {α : Fin 19 → Fin n} {W M L H t ρ j S u},
    TraceFrame ps Γ α W M L H t ρ j S u →
    ∀ {x y p}, Pf Γ (Force.valid (targetSite α) p) 512 →
    Pf Γ (edge (targetSite α) p (α 13)) (4*T) →
    Inside Γ (targetSite α) (α 12) x (57+2^120) →
    Inside Γ (targetSite α) (α 12) y (57+2^120) →
    Pf Γ (tr (targetSite α) p (three x y (ρ 2)) P) (80*T) →
    Pf Γ (tr (targetSite α) p (three x y (ρ 1)) P) (300*T)

theorem throughMembers (c : TraceFrame ps Γ α W M L H t ρ j S u) (small : depth D ≤ 99)
    (jump : Raw ps D)
    (vr : Pf Γ (Force.valid (targetSite α) r) 512)
    (rp : Pf Γ (edge (targetSite α) r (α 13)) (2*T))
    (ny : Pf Γ (named (targetSite α) y) 512) (nz : Pf Γ (named (targetSite α) z) 512)
    (hy : Pf Γ (memAt (targetSite α) r y (ρ 0)) (50*T))
    (hz : Pf Γ (memAt (targetSite α) r z (ρ 0)) (50*T))
    (rel : Pf Γ (tr (targetSite α) r (three y z (ρ 2)) D) 512) :
    Pf Γ (tr (targetSite α) r (three y z (ρ 1)) D) (302*T) := by
  let A := Listing.basis c.frame.head.origin
  have u := c.frame.head.un
  have vp := c.frame.ready.live
  have nr := c.frame.ready.names 2
  have nj := c.frame.ready.names 1
  have cap := small.trans (by decide : 99 ≤ 100)
  refine pad (Decide.smallStable A.order vr (small.trans (by decide))
    (Decide.belowI (d:=301*T) (by simp only [depth,Force.B]; omega) ?_)) (by decide)
  intro m Δ f i q vq qr no
  rw [Union.botAt]
  rw [SetArithmetic.three_map] at no
  refine pad (Foundation.witness (k:=301*T-160) (carryMem i hy) vq qr ?_) (by decide)
  intro k Ξ g j s a vs sq act ya
  have ij := comp i j
  have state := A.map ij
  have old := (u.map ij).read act
  have vqj := carryValid j vq
  have linkj := carryEdge j qr
  have sr := Force.join state.order (pad (carryValid ij vr) (by decide))
    (pad vqj (by decide)) (pad vs (by decide))
    (pad sq (by decide)) (pad linkj (by decide))
  refine pad (Foundation.witness (k:=301*T-320) (carryMem ij hz)
    (pad vs (by decide)) sr ?_) (by decide)
  intro l Θ h o t b vt ts child zb
  have io := comp ij o
  have C := A.map io
  have vs' := carryValid o vs
  have sq' := carryEdge o sq
  have vq' := carryValid (comp j o) vq
  have old' := old.map o
  have sm := (u.map io).read child
  have ya' := carryEq o ya
  have hya := C.lowerEq vs' vt ts ya'
  have names {v : Fin n} (nv : Pf Γ (named (targetSite α) v) T) :=
    relate C vt (pad (carry io ny) (by decide)) (pad (carry io nz) (by decide))
      (carry io nv) (pad old'.live (by decide)) (pad sm.live (by decide))
      (pad hya (by decide)) (pad zb (by decide))
  have part := carryTr ij rel
  rw [SetArithmetic.three_map] at part
  have step := Force.down state.order (small.trans (by decide)) (pad (carryValid ij vr) (by decide))
    (pad vs (by decide)) sr part
  have step' := carryTr o step
  rw [SetArithmetic.three_map] at step'
  have now := Collection.advance C vs' vt ts step' cap
  have arg := changeSlots C vt (names nr) cap now
  have link := Foundation.chain state (pad (carryValid ij vp) (by decide))
    (pad (carryValid ij vr) (by decide)) (pad vs (by decide)) sr (carryEdge ij rp)
  have link' := carryEdge o link
  have tp := nextEdge C vs' vt (pad (carryValid io vp) (by decide)) ts
    link'
  have ans := jump (c.map io) vt (pad tp (by decide)) old' sm (pad arg (by unfold T;omega))
  have out := changeSlots C vt (names nj).flip cap ans
  have tq := nextEdge C vs' vt (pad vq' (by decide))
    ts sq'
  have neg := carryTr (comp j o) no
  rw [SetArithmetic.three_map] at neg
  exact pad (Decide.contradict (small.trans (by decide)) vt tq neg out) (by decide)

end Back
end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.SeedTests
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureReturnDense

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureReturnAction
section




/-! Signed backward transfer at two arbitrary literal names of rank below the critical ordinal. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.SeedTests
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename two three)
open GraphKit (depth)
open Measure.Pinned (targetSite validAt)
open Prepared.Bearing.HeadSite (expanded)
open Force (Pf T get pad comp carry checkAt named tr Bundle)
open private Listing.basis from Hub.CodeSiteBuildRows
open private Force.trRename from Hub.CodeSiteTagRank

variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {ps : List (HF.Formula 5)} {f : Fin n → Fin m} {α : Fin 19 → Fin n}
  {B W M L H k z J s j : Fin n} {t : Fin 6 → Fin n} {ρ : Fin 7 → Fin n}

attribute [local irreducible] Force.tr Force.checkAt

open Superhuge (subset both)
open Two (domain orderType)
open Force (edge carryValid carryEdge carryTr)
open Atoms.EqLogic (memAt eqAt active carryEq carryActive)
open Collection.Cross (Run ReadyRooms Boxes Up Down)
variable {x y p q S u : Fin n}

attribute [local irreducible] memAt eqAt

open Collection.Cross (upEx upAnd upMem)
open private Collection.Cross.atThree Collection.Cross.atLinks
  from Hub.CodeSiteRankCollection

namespace Back
variable {D : HF.Formula 3} {r a b : Fin n}
open Order.Compose.Joint.Ordinals (backwardOfImages)
open Collection (Domain Payment)
open Collection.Cross (High Names oldHead paidCollection)
open Measure.Pinned (sourceSite)
open private Collection.Cross.runAt from Hub.CodeSiteRankCollection
variable {Ω : List (HF.Formula 1)} {P : HF.Formula 3} {σ τ : Fin 3 → Fin n}

theorem takeBack (top : High Γ α S) (run : Run) (rooms : ReadyRooms Ω) (paid : Payment Ω)
    (e : Force.extend α (expanded (target (site Ω))) Γ) (g : Domain Γ α W M L S)
    (v : Pf Γ (Force.valid (targetSite α) p) T)
    (l : Pf Γ (edge (targetSite α) p (α 13)) (4*T))
    (live : Names Γ S σ) (link : ∀ i, Pf Γ (entry (α 5) (σ i) (τ i)) T)
    (sa : depth P ≤ 99) (up : High.Up P d) (cost : d ≤ 240*T)
    (yes : Pf Γ (tr (targetSite α) p τ P) (80*T)) :
    Pf Γ (tr (targetSite α) p σ P) (270*T) := by
  let Q := Force.valid (targetSite α) p
  have j := Force.addContext Γ Q
  refine pad (Deriv.inlineProof (d:=243*T+7*T) ?_ v) (by decide)
  have e₀ := comp e j
  refine Collection.Cross.runAt (B:=P) (τ:=σ) (p:=p) (d:=243*T) e₀ paid (g.map j) (get List.mem_cons_self)
    (Order.extra Q l) (sa.trans (by decide)) ?_
  intro m Δ f i D c desc q pin
  have z := comp j i
  have e' := comp e z
  have g' := g.map z
  have t : Names Δ (f S) (f ∘ σ) := live.map z
  have s : High.State Δ ((f ∘ id) ∘ α) D (f S) :=
    ⟨⟨⟨Ω,f W,f M,f L,paid,e',g'⟩,desc,⟨f (σ 0),t 0⟩⟩,by
      obtain ⟨ps,W',M',L',H',e₁,hi,run',dg⟩ := top
      exact ⟨ps,f W',f M',f L',f H',comp e₁ z,Upper.move hi z,run',dg.map z⟩⟩
  have sm : depth (Force.N P) ≤ 100 := by simp only [depth];omega
  have sets := run.readAt (σ:=f ∘ σ) (τ:=f ∘ τ) rooms e' g' desc sm
    t (fun k => carry z (link k))
  have old := backwardOfImages (a:=P) (R:=D) (S:=f S) (x:=f p) (c:=c)
    (σ:=f ∘ σ) (τ:=f ∘ τ) (k:=220*T) (h:=242*T)
    (oldHead e') (paidCollection Ω) (pad desc (by decide))
    q.live pin q.cut sets (sa.trans (by decide)) (by decide) (by decide)
    (pad (carryTr z yes) (by decide))
  exact pad (up.take (sa.trans (by decide)) s q t old) (by unfold T at cost ⊢;omega)

private theorem oneBack {l w : Fin n} (run : Upper.AtHead (Funded.inputs ps))
    (a : Transport ps) (sm : depth P ≤ 99) (guard : High.Up P (240*T))
    (c : TraceFrame ps Γ α W M L H t ρ j S u)
    (vp : Pf Γ (Force.valid (targetSite α) p) 512)
    (pin : Pf Γ (edge (targetSite α) p (α 13)) (4*T))
    (lx : Inside Γ (targetSite α) (α 12) x (57+2^120))
    (ly : Inside Γ (targetSite α) (α 12) y (57+2^120))
    (k : Pf Γ (.mem l S) T) (arrow : Pf Γ (entry (α 5) l w) (21*T))
    (h : Pf Γ (tr (targetSite α) p (three x y w) P) (80*T)) :
    Pf Γ (tr (targetSite α) p (three x y l) P) (291*T) := by
  have e := c.frame.head.origin
  have g := c.dom
  let Q := entry (α 5) l w
  have i := Force.addContext Γ Q
  have live := Collection.Cross.atThree (Q:=fun z => Pf (Q::Γ) (.mem z S) T)
    (x:=x) (y:=y) (z:=l)
    (Order.extra Q (g.small c.frame.head.un lx))
    (Order.extra Q (g.small c.frame.head.un ly)) (Order.extra Q k)
  have links := Collection.Cross.atLinks (x:=x) (y:=y) (z:=l)
    (x':=x) (y':=y) (z':=w) (Order.extra Q (Collection.fixed e lx))
    (Order.extra Q (Collection.fixed e ly)) (get List.mem_cons_self)
  have top : High (Q::Γ) (id ∘ α) S :=
    ⟨ps,W,M,L,H,comp e i,Upper.move c.frame.head.high i,run,g.map i⟩
  have sent := takeBack (σ:=three x y l) (τ:=three x y w)
    (P:=P) top a.run a.rooms a.paid (comp e i) (g.map i)
    (pad (Order.extra Q vp) (by decide)) (Order.extra Q pin)
    live links sm guard le_rfl (Order.extra Q h)
  exact pad (sent.inlineProof arrow) (by decide)

theorem literal (run : Upper.AtHead (Funded.inputs ps))
    (a : Transport ps) (sm : depth P ≤ 99)
    (guard : High.Up P (240*T)) : Raw ps P := by
  intro n Γ α W M L H t ρ j S u c x y p vp pin lx ly h
  obtain ⟨m,b,_,_,_,_,_,_,_,_,ms,bs,l,e₂,r⟩ := c.checkPair a
  have k := pad (c.dom.old c.frame.head.left) (show 0+0+2^115 ≤ T by decide)
  have h₃ := oneBack run a sm guard c vp pin lx ly bs r h
  have h₂ : Pf Γ (tr (targetSite α) p (three x y m) P) (292*T) := by
    let B := tr (targetSite α) p (three x y b) P
    have i := Force.addContext Γ B
    have h' := oneBack (l:=m) (w:=b) (x:=x) (y:=y) (p:=p) run a sm guard (c.map i)
      (Order.extra B vp) (Order.extra B pin) (lx.map i) (ly.map i)
      (Order.extra B ms) (Order.extra B e₂) (get List.mem_cons_self)
    have d := lowTr (a:=P) (targetSite α) p (three x y b) (sm.trans (by decide))
    have d' := lowTr (a:=P) (targetSite (id ∘ α)) p (three x y m) (sm.trans (by decide))
    apply (h₃.cut h').enlarge _ (by decide)
    simp only [price,Force.K,depth];omega
  let B := tr (targetSite α) p (three x y m) P
  have i := Force.addContext Γ B
  have h₁ := oneBack (l:=ρ 1) (w:=m) (x:=x) (y:=y) (p:=p) run a sm guard (c.map i)
    (Order.extra B vp) (Order.extra B pin) (lx.map i) (ly.map i)
    (Order.extra B k) (Order.extra B l) (get List.mem_cons_self)
  have d := lowTr (a:=P) (targetSite α) p (three x y m) (sm.trans (by decide))
  have d' := lowTr (a:=P) (targetSite (id ∘ α)) p (three x y (ρ 1)) (sm.trans (by decide))
  apply (h₂.cut h₁).enlarge _ (by decide)
  simp only [price,Force.K,depth];omega

end Back
end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.SeedTests
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureReturnAction

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureReturnBase
section



/-! The first reflection has a spare middle slot. This puts both reflection predicates under the same signed action. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.SeedTests
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename two three)
open GraphKit (depth)
open Measure.Pinned (targetSite validAt)
open Prepared.Bearing.HeadSite (expanded)
open Force (Pf T get pad comp carry checkAt named tr Bundle)
open private Listing.basis from Hub.CodeSiteBuildRows
open private Force.trRename from Hub.CodeSiteTagRank

variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {ps : List (HF.Formula 5)} {f : Fin n → Fin m} {α : Fin 19 → Fin n}
  {B W M L H k z J s j : Fin n} {t : Fin 6 → Fin n} {ρ : Fin 7 → Fin n}

attribute [local irreducible] Force.tr Force.checkAt

open Superhuge (subset both)
open Two (domain orderType)
open Force (edge carryValid carryEdge carryTr)
open Atoms.EqLogic (memAt eqAt active carryEq carryActive)
open Collection.Cross (Run ReadyRooms Boxes)
variable {x y p q S u : Fin n}

attribute [local irreducible] memAt eqAt

open Collection.Cross.High (upEx upAnd upMem Up)
open private Collection.Cross.atThree Collection.Cross.atLinks
  from Hub.CodeSiteRankCollection

namespace Back
variable {D : HF.Formula 3} {r a b : Fin n}

def ask (second : Bool) : HF.Formula 3 :=
  ex (andF (.mem 1 0) (andF (.mem 0 3)
    (if second then Two.hugeAt 2 0 else Two.hugeAt 0 3)))

theorem small (second : Bool) : depth (ask second) ≤ 99 := by
  cases second <;> decide +kernel

def Pass : Prop := ∀ (x y : Fin 4), Up (Two.hugeAt x y) (239*T)

theorem pass (p : Pass) (second : Bool) : Up (ask second) (240*T) := by
  have h := small second
  simp only [ask,GraphKit.depth_ex,GraphKit.depth_and,depth] at h
  have q : Up (if second then Two.hugeAt (2:Fin 4) 0 else Two.hugeAt 0 3)
      (239*T) := by split <;> apply p
  intro n Γ α D S p c σ s t l b
  refine pad (upEx (upAnd (upMem 1 0) (upAnd (upMem 0 3) q ?_) ?_) ?_ s t l b) (by decide)
  all_goals simp only [GraphKit.depth_ex,GraphKit.depth_and,depth]; omega

end Back
end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.SeedTests
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureReturnBase

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureReturn
section




/-! One old-name argument for both backward existential tests. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.SeedTests
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename two three)
open GraphKit (depth)
open Measure.Pinned (targetSite validAt)
open Prepared.Bearing.HeadSite (expanded)
open Force (Pf T get pad comp carry checkAt named tr Bundle)
open private Listing.basis from Hub.CodeSiteBuildRows
open private Force.trRename from Hub.CodeSiteTagRank

variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {ps : List (HF.Formula 5)} {f : Fin n → Fin m} {α : Fin 19 → Fin n}
  {B W M L H k z J s j : Fin n} {t : Fin 6 → Fin n} {ρ : Fin 7 → Fin n}

attribute [local irreducible] Force.tr Force.checkAt

open Superhuge (subset both)
open Two (domain orderType)
open Force (edge carryValid carryEdge carryTr)
open Atoms.EqLogic (memAt eqAt active carryEq carryActive)
open Collection.Cross (Run ReadyRooms Boxes Up Down)
variable {x y p q S u : Fin n}

attribute [local irreducible] memAt eqAt

open Collection.Cross (upEx upAnd upMem)
open private Collection.Cross.atThree Collection.Cross.atLinks
  from Hub.CodeSiteRankCollection

namespace Back
variable {D : HF.Formula 3} {r a b : Fin n}
open private Line.rename_and Line.rename_ex from Hub.ClassCost
open private Listing.atomicAt from Hub.CodeSiteBuildRows
open private Listing.lower from Hub.CodeSiteBuildRows
open Measure (firstRow nextRow big atBig)
open Force (Site)
open Collection (nextEdge)

private theorem atFirst {w : Site n} {l} (σ : Fin (l+1) → Fin n) (i : Fin (l+1)) :
    tr w p σ (ex (firstRow 0 i)) = tr w p (three (σ 0) (σ 0) (σ i)) (ask false) := by
  have eq : ex (firstRow 0 i) = rename (three 0 0 i) (ask false) := by
    change ex (firstRow 0 i) = rename (three 0 0 i) (ex (firstRow 0 2))
    simp only [Line.rename_and,Line.rename_ex,firstRow,rename,atBig]
    rfl
  rw [eq,Force.trRename,SetArithmetic.three_map]

private theorem atNext {w : Site n} {l} (σ : Fin (l+2) → Fin n) (i : Fin (l+2)) :
    tr w p σ (ex (nextRow 1 0 i)) = tr w p (three (σ 1) (σ 0) (σ i)) (ask true) := by
  have eq : ex (nextRow 1 0 i) = rename (three 1 0 i) (ask true) := by
    change ex (nextRow 1 0 i) = rename (three 1 0 i) (ex (nextRow 0 1 2))
    simp only [Line.rename_and,Line.rename_ex,nextRow,rename,atBig]
    rfl
  rw [eq,Force.trRename,SetArithmetic.three_map]

private theorem member (c : TraceFrame ps Γ α W M L H t ρ j S u)
    (vp : Pf Γ (Force.valid (targetSite α) p) 512)
    (m : Pf Γ (memAt (targetSite α) p x (ρ 1)) 512) :
    Pf Γ (memAt (targetSite α) p x (ρ 0)) (20*T) :=
  Checked.Card.smallMember c.frame.head.origin c.frame.head.un
    (pad c.frame.checks.1 (by decide)) (pad c.frame.head.left.live (by decide)) vp m

theorem first (run : Upper.AtHead (Funded.inputs ps)) (a : Transport ps)
    (big : Pass) : Required ps (Measure.first 1 2) := by
  intro n Γ α W M L H t ρ j S u c
  unfold Measure.first
  refine pad (Decide.forallI (d:=302*T+20) (by decide +kernel) ?_) (by decide)
  intro m Δ f i x nx
  refine Decide.belowI (d:=302*T+10) (by decide +kernel) ?_
  intro l Ξ g h p vp pin mem
  rw [Listing.atomicAt] at mem
  have d := c.map (comp i h)
  have src := member (x:=g x) d vp mem
  refine Decide.belowI (d:=302*T) (by decide +kernel) ?_
  intro k Φ b j q vq qp yes
  rw [atFirst] at yes ⊢
  have last := d.map j
  have A := Listing.basis last.frame.head.origin
  have pv := carryValid j vp
  have qq := nextEdge A pv vq last.frame.ready.live qp (carryEdge j pin)
  have arg := Listing.lower A pv vq qp (Foundation.carryMem j src)
  have live := carry (comp h j) nx
  exact throughMembers (y:=b (g x)) (z:=b (g x)) last (small false)
    (literal run a (small false) (pass big false)) vq (pad qq (by decide))
    live live (pad arg (by decide)) (pad arg (by decide)) yes

theorem next (run : Upper.AtHead (Funded.inputs ps)) (a : Transport ps)
    (big : Pass) : Required ps (Measure.next 1 2) := by
  intro n Γ α W M L H t ρ j S u c
  unfold Measure.next
  refine pad (Decide.forallI (d:=302*T+36) (by decide +kernel) ?_) (by decide)
  intro m Δ f i x nx
  refine Decide.belowI (d:=302*T+26) (by decide +kernel) ?_
  intro l Ξ g h p vp pin mem
  rw [Listing.atomicAt] at mem
  have d := c.map (comp i h)
  have src := member (x:=g x) d vp mem
  refine Decide.forallI (d:=302*T+20) (by decide +kernel) ?_
  intro k Φ b j y ny
  refine Decide.belowI (d:=302*T+10) (by decide +kernel) ?_
  intro k₁ Φ₁ a₁ i₁ r vr rp hy
  rw [Listing.atomicAt] at hy
  have jj := comp j i₁
  have mid := d.map jj
  have A := Listing.basis mid.frame.head.origin
  have pv := carryValid jj vp
  have qq := nextEdge A pv vr mid.frame.ready.live rp (carryEdge jj pin)
  have arg := Listing.lower A pv vr rp (Foundation.carryMem jj src)
  have snd := member (x:=a₁ y) mid vr hy
  refine Decide.belowI (d:=302*T) (by decide +kernel) ?_
  intro k₂ Φ₂ a₂ i₂ q vq qr yes
  rw [atNext] at yes ⊢
  have last := mid.map i₂
  have B := Listing.basis last.frame.head.origin
  have rv := carryValid i₂ vr
  have tp := nextEdge B rv vq last.frame.ready.live qr (carryEdge i₂ qq)
  have xx := Listing.lower B rv vq qr (Foundation.carryMem i₂ arg)
  have yy := Listing.lower B rv vq qr (Foundation.carryMem i₂ snd)
  exact throughMembers (y:=a₂ (a₁ (b (g x)))) (z:=a₂ (a₁ y)) last (small true)
    (literal run a (small true) (pass big true)) vq (pad tp (by decide))
    (carry (comp (comp h jj) i₂) nx) (carry (comp i₁ i₂) ny)
    (pad xx (by decide)) (pad yy (by decide)) yes

end Back
end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.SeedTests
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureReturn

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureFiberGuard
section



/-! # A common condition for the domain, map and index tests -/
set_option pp.maxSteps 1300
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.SeedTests
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename two three)
open Measure.Pinned (targetSite)
open Force (Pf T Site tr named edge pad carry comp carryValid carryEdge carryTr)
open Atoms.EqLogic (memAt eqAt carryEq carryActive)
open private Listing.basis from Hub.CodeSiteBuildRows

variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {ps : List (HF.Formula 5)} {α : Fin 19 → Fin n}
  {S W M L H p q r s a g x y b u j J : Fin n} {t : Fin 6 → Fin n} {ρ : Fin 7 → Fin n}
attribute [local irreducible] Force.tr memAt eqAt
open Measure.Seed (fiberEquation fiberReceipt traceIndex hit fiber)
open Superhuge (subset mapOn notF)
open GraphKit (depth)
open private Force.trRename from Hub.CodeSiteTagRank

open Measure (Pr ap move take specialize)
open Measure.Seed.Support (Env)
open Q5Bounds.Frontend.SetProof.Order (closed)
variable {i l D z i' g' b' : Fin n}
namespace Fiber

open Force (Bundle)
open private Listing.atomicAt from Hub.CodeSiteBuildRows

-- The initial arguments are i,g,a followed by the seven frame slots.
def output : HF.Formula 11 := fiberReceipt 9 10 3 2 1 0
def refusal : HF.Formula 10 := .all (notF output)
def bad : HF.Formula 10 :=
  andF (andF (subset 2 7) (mapOn 1 2 5)) (andF (.mem 0 5) refusal)
def claim : HF.Formula 10 :=
  .imp (subset 2 7) (.imp (mapOn 1 2 5) (.imp (.mem 0 5) (ex output)))

private theorem fromDenial : Pr [notF bad] claim 96 := by
  let Γ : List (HF.Formula 10) := [refusal,.mem 0 5,mapOn 1 2 5,subset 2 7,notF bad]
  have n : Pr Γ refusal 0 := take List.mem_cons_self
  have z : Pr Γ (.mem 0 5) 0 := take (List.get_mem Γ (1 : Fin 5))
  have m : Pr Γ (mapOn 1 2 5) 0 := take (List.get_mem Γ (2 : Fin 5))
  have a : Pr Γ (subset 2 7) 0 := take (List.get_mem Γ (3 : Fin 5))
  have no : Pr Γ (notF bad) 0 := take (List.get_mem Γ (4 : Fin 5))
  have fail := ap no ((a.andI m (by decide +kernel)).andI
    (z.andI n (by decide +kernel)) (by decide +kernel))
  exact fail.impI.impI.impI.impI.enlarge (by decide +kernel) (by decide)

theorem fromDenialAt {w : Site n} {σ : Fin 10 → Fin n}
    (laws : Force.Laws Γ w) (v : Pf Γ (Force.valid w p) T)
    (live : ∀ i, Pf Γ (named w (σ i)) T)
    (denial : Pf Γ (tr w p σ (notF bad)) (319*T)) :
    Pf Γ (tr w p σ claim) (320*T) := by
  have env : Bundle.Ready Γ w p σ [notF bad] (319*T) :=
    ⟨⟨fun _ i => by obtain rfl := List.mem_singleton.mp i; exact denial⟩,v,live⟩
  exact pad (env.force fromDenial le_rfl
    (fun _ i => by obtain rfl := List.mem_singleton.mp i; decide +kernel) laws (by decide))
    (by decide)

theorem parts {w : Site n} {σ : Fin 10 → Fin n} (laws : Force.Laws Γ w)
    (v : Pf Γ (Force.valid w p) T) (live : ∀ i, Pf Γ (named w (σ i)) T)
    (badAt : Pf Γ (tr w p σ bad) 512) :
    Pf Γ (tr w p (two (σ 2) (σ 7)) (subset 0 1)) (2*T+2000) ∧
    Pf Γ (tr w p (three (σ 1) (σ 2) (σ 5)) (mapOn 0 1 2)) (2*T+2000) ∧
    Pf Γ (memAt w p (σ 0) (σ 5)) (2*T+2000) ∧
    Pf Γ (tr w p σ refusal) (2*T+2000) := by
  have env : Bundle.Ready Γ w p σ [bad] (2*T) :=
    ⟨⟨fun _ i => by obtain rfl := List.mem_singleton.mp i; exact pad badAt (by decide)⟩,v,live⟩
  have grab {u : HF.Formula 10} (a : Pr [bad] u 48) : Pf Γ (tr w p σ u) (2*T+2000) := by
    exact pad (env.force a le_rfl
      (fun _ i => by obtain rfl := List.mem_singleton.mp i; decide +kernel) laws le_rfl) (by decide)
  have t : Pr [bad] bad 0 := take List.mem_cons_self
  unfold bad at t
  have l := t.left (by decide +kernel)
  have r := t.right (by decide +kernel)
  have ad := grab (l.left (by decide +kernel))
  have gm := grab (l.right (by decide +kernel))
  have il := grab (r.left (by decide +kernel))
  have no := grab (r.right (by decide +kernel))
  rw [show subset (2 : Fin 10) 7 = rename (two 2 7) (subset 0 1) from rfl,
    Force.trRename,SetArithmetic.two_map] at ad
  rw [show mapOn (1 : Fin 10) 2 5 = rename (three 1 2 5) (mapOn 0 1 2) from rfl,
    Force.trRename,SetArithmetic.three_map] at gm
  rw [Listing.atomicAt] at il
  exact ⟨ad,gm,il,no⟩

end Fiber
end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.SeedTests
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureFiberGuard
