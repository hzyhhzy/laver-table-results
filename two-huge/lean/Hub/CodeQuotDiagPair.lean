import Hub.CodeCoordBase
import Hub.CodeRankDown

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeQuotDiagPair
section



/-! # Ordered-pair formation and uniqueness at variable arguments -/
noncomputable section
namespace Q5Bounds.Frontend.CodeInduction.Quot
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Source (Deduction)
open Proof
variable {F : Ctx} {Γ : Assumptions F} {k d : Nat}

namespace Graph

private abbrev inc (x : R F) : R (.raw :: F) := .there x
def codeFor (x y : R F) : Form F :=
  (coord (nm (inc x)) (nm (inc y)) top).existsFreeTop Kind.raw

theorem codeAt (x y : R F) (h : Deduction Γ (pairAll F) 6000 d) :
    Deduction Γ (codeFor x y) 6000 (d+2) := by
  have a : Deduction Γ ((codeFor (inc x) .here).forallFreeTop Kind.raw) 6000 (d+1) := by
    unfold pairAll at h
    apply (h.allE (nm x)).enlarge
    · simp only [formulaRank_all,formulaRank_ex,rank_coord]
      decide
    · exact le_rfl
  apply (a.allE (nm y)).enlarge
  · simp only [codeFor,formulaRank_ex,rank_coord]
    decide
  · exact le_rfl

def determined (x y a b z : R F) : Form F :=
  (coord (nm x) (nm y) (nm z)).imp ((coord (nm a) (nm b) (nm z)).imp
    ((Formula.equal (nm x) (nm a)).conj (.equal (nm y) (nm b))))

open private decode from Hub.CodeCoordBase

/-- This is the open deduction behind `pairUnique_cost`, used at the
current arguments before the five universal introductions. -/
theorem uniqueAt (x y a b z : R F) : Deduction Γ (determined x y a b z) 1024 1029 :=
  (decode x y a b z).enlarge (by decide) (by decide)

end Graph

namespace Input
open Source.Forcing.Realize.Critical
open Q5Bounds.Q5.Lower.GraphKit

theorem pairsAtContext :
    Deduction context (.fromSentence RawRelationCodes.unorderedPairs) 5961 108 :=
  test (t := Test.pairs) (List.mem_append_left _ (.head _))

theorem pairsAdd (h : Deduction Γ (.fromSentence RawRelationCodes.unorderedPairs) 5961 d) :
    Deduction (add Γ) (.fromSentence RawRelationCodes.unorderedPairs) 5961 (d+2) := by
  cases F <;> exact (h.lift .raw).weaken _

theorem pairsInside : Deduction (inside context) (.fromSentence RawRelationCodes.unorderedPairs)
    5961 116 :=
  ((pairsAdd (pairsAdd (pairsAdd pairsAtContext))).weaken _).weaken _

end Input
end Q5Bounds.Frontend.CodeInduction.Quot
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeQuotDiagPair

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeQuotDiagEdge
section



/-! # The class of diagonal codes is a bisimulation

Comprehend all codes of pairs (u,u). Every raw x has such a code by
pair formation. Uniqueness of the coordinates identifies the endpoints
of each edge, so the same member witnesses both matching conditions.
-/
noncomputable section
namespace Q5Bounds.Frontend.CodeInduction.Quot
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Source (Deduction)
open Proof
variable {F : Ctx} {Γ : Assumptions F} {k d : Nat}

open Graph
open private fwd sym trans raiseRef from Hub.CodeCoordBase

namespace Diagonal
variable {c : C F} {x y : R F}

def predicate (F : Ctx) : Form (.raw :: F) :=
  (coord top top (nm (up .here)) : Form (.raw :: .raw :: F)).existsFreeTop Kind.raw

def law (c : C F) : Form F :=
  ((belongs top (.fvar (up c))).iff (predicate F)).forallFreeTop Kind.raw

theorem predicateRank (F : Ctx) : formulaRank (predicate F) = 8 := by
  rw [predicate,formulaRank_ex,rank_coord]
  rfl

def raise (h : Ref Γ (law c)) : Ref (liftHyps .raw Γ) (law (up c)) := raiseRef h

private theorem useLaw (h : Ref Γ (law c)) (q : Form (.raw :: F)) :
    Deduction (q :: liftHyps .raw Γ)
      ((belongs top (.fvar (up c))).iff (predicate F)) 16 1 := by
  have a : Deduction (q :: liftHyps .raw Γ) (law (up c)) 0 0 := .hyp (.there (raise h))
  unfold law at a
  apply (a.allE top).enlarge
  · simp only [formulaRank,rank_belongs,predicateRank]
    decide
  · exact le_rfl

private theorem onCode (x : R F) (h : Ref Γ (law c)) :
    Deduction (coord (nm (up x)) (nm (up x)) top :: liftHyps .raw Γ)
      ((edge c x x).weakenFree Kind.raw) 64 12 := by
  let q := coord (nm (up x)) (nm (up x)) top
  let Δ := q :: liftHyps .raw Γ
  have hq : Deduction Δ q 0 0 := .hyp .here
  let b := (coord top top (nm (up .here)) : Form (.raw :: .raw :: F))
  have e : Deduction Δ (predicate F) 16 1 := by
    apply (Deduction.exIBound b.abstractFreeTop (nm (up x)) hq).enlarge
    · rw [formulaRank_abstract]
      simp only [b,rank_coord]
      decide
    · exact le_rfl
  have w : Deduction Δ (coded c x x) 64 10 := by
    apply (hq.andI ((useLaw h q).backward.mp e)).enlarge
    · simp only [q,formulaRank,rank_belongs,predicateRank,rank_coord]
      decide
    · decide
  obtain ⟨a,r,t⟩ := w
  refine ⟨a.exIHere,?_,?_⟩
  · erw [rank_exIHere,codedRank]
    exact max_le r (by decide)
  · erw [height_exIHere]
    omega

theorem selfEdge (x : R F) (h : Ref Γ (law c)) (p : Deduction Γ (pairAll F) 6000 1600) :
    Deduction Γ (edge c x x) 6000 1610 := by
  have k := codeAt x x p
  unfold codeFor at k
  apply (k.exE (q := edge c x x) (onCode x h)).enlarge
  · simp only [edgeRank,rank_coord]
    decide
  · decide

abbrev same (x y : R F) : Form F := .equal (nm x) (nm y)

private theorem common (x y z : R F)
    (h : Deduction Γ (coord (nm x) (nm y) (nm z)) 16 1)
    (e : Deduction Γ ((coord top top (nm (up z))).existsFreeTop Kind.raw) 32 4) :
    Deduction Γ (same x y) 1100 1050 := by
  let q := coord top top (nm (up z))
  let Δ := q :: liftHyps .raw Γ
  have w : Deduction Δ q 0 0 := .hyp .here
  have t : Deduction Δ (coord (nm (up x)) (nm (up y)) (nm (up z))) 16 3 :=
    (h.lift .raw).weaken _
  have u := uniqueAt (Γ:=Δ) (up x) (up y) .here .here (up z)
  unfold determined at u
  have b := (u.mp t).mp w
  have l : Deduction Δ (same (up x) (up y)) 1100 1040 := by
    apply (trans b.left (sym b.right)).enlarge
    · simp only [formulaRank]
      decide
    · decide
  apply (e.exE (q := same x y) l).enlarge
  · simp only [rank_coord,formulaRank]
    decide
  · decide

theorem collapse (x y : R F) (h : Ref Γ (law c)) :
    Deduction Γ ((edge c x y).imp (same x y)) 1200 1100 := by
  let Δ := edge c x y :: Γ
  let Θ := coded c x y :: liftHyps .raw Δ
  have d : Deduction Δ ((coded c x y).existsFreeTop Kind.raw) 0 0 := .hyp .here
  have w : Deduction Θ (coded c x y) 0 0 := .hyp .here
  unfold coded at w
  have a : Deduction Θ (coord (nm (up x)) (nm (up y)) top) 16 1 := by
    apply w.left.enlarge
    · simp only [formulaRank,rank_coord,rank_belongs]
      decide
    · exact le_rfl
  have b : Deduction Θ (predicate F) 32 4 := by
    apply ((fwd (useLaw (.there (q := edge c x y) h) (coded c x y))).mp w.right).enlarge
    · simp only [formulaRank,rank_coord,rank_belongs,predicateRank]
      decide
    · decide
  have t := common (up x) (up y) .here a b
  apply (d.exE (q := same x y) t).intro.enlarge
  · simp only [formulaRank,codedRank,edgeRank]
    decide
  · decide

end Diagonal
end Q5Bounds.Frontend.CodeInduction.Quot
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeQuotDiagEdge

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeQuotDiag
section


/-! # Matching the two sides of a diagonal edge -/
noncomputable section
namespace Q5Bounds.Frontend.CodeInduction.Quot
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Source (Deduction)
open Proof
variable {F : Ctx} {Γ : Assumptions F} {k d : Nat}

open Graph
open private sym from Hub.CodeCoordBase

namespace Diagonal
variable {c : C F} {x y : R F}

private theorem matchRight {u y : R F}
    (l : Deduction Γ (lit u y) 16 8) (r : Deduction Γ (edge c u u) 6000 1611) :
    Deduction Γ (rightMatch c u y) 6000 1620 := by
  let b := (lit .here (up y)).conj (edge (up c) (up u) .here)
  have w := l.andI r
  apply (Deduction.exIBound b.abstractFreeTop (nm u) w).enlarge
  · simp only [b,formulaRank_abstract,formulaRank,litRank,edgeRank]
    decide
  · decide

private theorem matchLeft {u x : R F}
    (l : Deduction Γ (lit u x) 16 8) (r : Deduction Γ (edge c u u) 6000 1611) :
    Deduction Γ (leftMatch c x u) 6000 1620 := by
  let b := (lit .here (up x)).conj (edge (up c) .here (up u))
  have w := l.andI r
  apply (Deduction.exIBound b.abstractFreeTop (nm u) w).enlarge
  · simp only [b,formulaRank_abstract,formulaRank,litRank,edgeRank]
    decide
  · decide

private theorem move {u : R F} (e : Deduction Γ (same x y) 8 5)
    (h : Deduction Γ (lit u x) 0 0) : Deduction Γ (lit u y) 16 8 :=
  (e.eqSubstBound (.rel .member (.cons (.fvar u) (.cons (.bvar .here) .nil))) h).enlarge
    (of_decide_eq_true rfl) (by decide)

private abbrev pairs (Γ : Assumptions F) (n : Nat) :=
  Deduction Γ (.fromSentence RawRelationCodes.unorderedPairs) 5961 n

private theorem liftPairs (s : Kind) (p : pairs Γ d) : pairs (liftHyps s Γ) (d+1) := by
  cases F <;> exact p.lift s

private theorem directions (h : Ref Γ (law c)) (p : pairs Γ 155)
    (e : Deduction Γ (same x y) 0 0) :
    Deduction Γ ((forth c x y).conj (back c x y)) 6000 1640 := by
  have p' := pairAll_cost (liftPairs .raw p)
  have r := selfEdge .here (raise h) (p'.enlarge le_rfl (by decide))
  have t : Deduction (liftHyps .raw Γ) (same (up x) (up y)) 0 1 := e.lift .raw
  have f : Deduction Γ (forth c x y) 6000 1630 := by
    let q := lit .here (up x)
    have a := move (u := .here) ((t.weaken q).enlarge (by decide) (by decide)) (.hyp .here)
    apply (matchRight a (r.weaken q)).intro.allI.enlarge
    · simp only [q,rightMatch,formulaRank,formulaRank_ex,edgeRank,litRank]
      decide
    · decide
  have b : Deduction Γ (back c x y) 6000 1630 := by
    let q := lit .here (up y)
    have a := move (u := .here) ((sym (t.weaken q)).enlarge (by decide) (by decide)) (.hyp .here)
    apply (matchLeft a (r.weaken q)).intro.allI.enlarge
    · simp only [q,leftMatch,formulaRank,formulaRank_ex,edgeRank,litRank]
      decide
    · decide
  apply (f.andI b).enlarge
  · simp only [formulaRank,forthRank,backRank]
    decide
  · decide

private theorem stepProof (x y : R F) (h : Ref Γ (law c)) (p : pairs Γ 153) :
    Deduction Γ (Graph.step c x y) 6000 1660 := by
  let q := edge c x y
  let Δ := q :: Γ
  have l : Deduction Δ q 0 0 := .hyp .here
  have e := (collapse x y (.there (q := q) h)).mp l
  have w := directions (x := x) (y := y) (.there (.there h))
    ((p.weaken q).weaken (same x y)) (.hyp .here)
  apply (e.cut w).intro.enlarge
  · simp only [q,formulaRank,edgeRank,forthRank,backRank]
    decide
  · decide

private theorem certificate (x : R F) (h : Ref Γ (law c)) (p : pairs Γ 151) :
    Deduction Γ (packet c x x) 16000 1700 := by
  have p' := liftPairs .raw (liftPairs .raw p)
  have a : Deduction Γ (sound c) 6000 1670 := by
    have s := stepProof (up .here) .here (raise (raise h)) p'
    apply s.allI.allI.enlarge
    · simp only [formulaRank_all,stepRank]
      decide
    · decide
  have k := pairAll_cost (p.enlarge le_rfl (by decide))
  have b := selfEdge x h (k.enlarge le_rfl (by decide))
  apply (a.andI b).enlarge
  · simp only [formulaRank,soundRank,edgeRank]
    decide
  · decide

theorem reflexive (x : R F) (small : F.length ≤ 100) (short : Γ.length ≤ 100)
    (p : Deduction Γ (.fromSentence RawRelationCodes.unorderedPairs) 5961 149) :
    Deduction Γ (ep x x) 16000 14000 := by
  let Δ := classLaw (predicate F) :: liftHyps .cls Γ
  have lawHere : Ref Δ (law .here) := .here
  have w := certificate (.there x) lawHere ((liftPairs .cls p).weaken _)
  have t : formulaRank (predicate F) ≤ 1000 := (predicateRank _).le.trans (by decide)
  exact (byClass (x:=x) (y:=x) (predicate F) small short t w).enlarge le_rfl (by decide)

end Diagonal

namespace Input
open Source.Forcing.Realize.Critical

theorem diagonal : Deduction (liftHyps .raw (inside context)) (ep .here .here) 16000 14000 := by
  refine Diagonal.reflexive (Γ := liftHyps .raw (inside context)) .here (by decide) (by decide) ?_
  have p : Deduction (liftHyps .raw (inside context))
      (.fromSentence RawRelationCodes.unorderedPairs) 5961 117 := pairsInside.lift .raw
  exact p.enlarge le_rfl (by decide)

end Input
end Q5Bounds.Frontend.CodeInduction.Quot
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeQuotDiag

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeQuotComposeMap
section


/-! # Moving bisimulation predicates across binders -/
noncomputable section
namespace Q5Bounds.Frontend.CodeInduction.Quot
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Source (Deduction)
open Proof
variable {F : Ctx} {Γ : Assumptions F} {k d : Nat}

open Graph
namespace Compose
variable {G : Ctx} {a b c : C F} {x y z u v w : R F}

open private Q5Bounds.Frontend.Sets.rename_exists from Q5Bounds.Frontend.Sets
open private Graph.coordMapEq from Hub.CodeRankDown

def replace (x : R F) : VariableRenaming (.raw :: F) F := fun {_} i =>
  match i with
  | .here => x
  | .there j => j

theorem atRaw (p : Form (.raw :: F)) (x : R F) :
    p.instantiateFreeTop (nm x) = p.renameFree (replace x) := by
  rw [show p.renameFree (replace x) =
      inst p (VariableSubstitution.of_renaming (replace x))
      from (Formula.substituteMapped_of_renaming _ _).symm]
  simp only [inst,Formula.substituteFree,Substitution.free_map,Formula.instantiateFreeTop,
    Substitution.instantiateFreeTop,Formula.substitute]
  congr 1
  funext s i
  cases i <;> rfl

theorem weaken (s : Kind) (p : Form F) :
    p.weakenFree s = p.renameFree (VariableRenaming.weaken s) := rfl

theorem rConj (ρ : VariableRenaming F G) (p q : Form F) :
    (p.conj q).renameFree ρ = (p.renameFree ρ).conj (q.renameFree ρ) := rfl

theorem rImp (ρ : VariableRenaming F G) (p q : Form F) :
    (p.imp q).renameFree ρ = (p.renameFree ρ).imp (q.renameFree ρ) := rfl

theorem rIff (ρ : VariableRenaming F G) (p q : Form F) :
    (p.iff q).renameFree ρ = (p.renameFree ρ).iff (q.renameFree ρ) := rfl

theorem rCoord (ρ : VariableRenaming F G) (x y z : R F) :
    (coord (nm x) (nm y) (nm z)).renameFree ρ =
      coord (nm (ρ x)) (nm (ρ y)) (nm (ρ z)) := by
  rw [show (coord (nm x) (nm y) (nm z)).renameFree ρ =
    inst (coord (nm x) (nm y) (nm z)) (VariableSubstitution.of_renaming ρ)
      from (Formula.substituteMapped_of_renaming _ _).symm]
  simp only [coord,inst,Formula.substituteFree,Substitution.free_map,Formula.substitute,
    Formula.substituteMapped_comp]
  apply Graph.coordMapEq <;> rfl

theorem rEdge (ρ : VariableRenaming F G) (c : C F) (x y : R F) :
    (Graph.edge c x y).renameFree ρ = Graph.edge (ρ c) (ρ x) (ρ y) := by
  rw [Graph.edge,Q5Bounds.Frontend.Sets.rename_exists]
  apply congrArg (Formula.existsFreeTop (σ := language) Kind.raw)
  exact congrArg₂ Formula.conj (rCoord (VariableRenaming.lift ρ) (up x) (up y) .here) rfl

theorem rRight (ρ : VariableRenaming F G) (c : C F) (x y : R F) :
    (rightMatch c x y).renameFree ρ = rightMatch (ρ c) (ρ x) (ρ y) := by
  simp only [rightMatch,Q5Bounds.Frontend.Sets.rename_exists,rConj,rEdge]
  rfl

theorem rLeft (ρ : VariableRenaming F G) (c : C F) (x y : R F) :
    (leftMatch c x y).renameFree ρ = leftMatch (ρ c) (ρ x) (ρ y) := by
  simp only [leftMatch,Q5Bounds.Frontend.Sets.rename_exists,rConj,rEdge]
  rfl

theorem rForth (ρ : VariableRenaming F G) (c : C F) (x y : R F) :
    (forth c x y).renameFree ρ = forth (ρ c) (ρ x) (ρ y) := by
  simp only [forth,rename_forall,rImp,rRight]
  rfl

theorem rBack (ρ : VariableRenaming F G) (c : C F) (x y : R F) :
    (back c x y).renameFree ρ = back (ρ c) (ρ x) (ρ y) := by
  simp only [back,rename_forall,rImp,rLeft]
  rfl

theorem rStep (ρ : VariableRenaming F G) (c : C F) (x y : R F) :
    (Graph.step c x y).renameFree ρ = Graph.step (ρ c) (ρ x) (ρ y) := by
  simp only [Graph.step,rImp,rConj,rEdge,rForth,rBack]

theorem rSound (ρ : VariableRenaming F G) (c : C F) :
    (sound c).renameFree ρ = sound (ρ c) := by
  simp only [Graph.sound,rename_forall,rStep]
  rfl

theorem rEp (ρ : VariableRenaming F G) (x y : R F) :
    (ep x y).renameFree ρ = ep (ρ x) (ρ y) := by
  rw [show (ep x y).renameFree ρ =
    inst (ep x y) (VariableSubstitution.of_renaming ρ)
      from (Formula.substituteMapped_of_renaming _ _).symm]
  simp only [ep,inst,Formula.substituteFree,Substitution.free_map,Formula.substitute,
    Formula.substituteMapped_comp]
  congr 1
  · funext s i
    cases i with
    | here => rfl
    | there j => cases j with | here => rfl | there i => cases i
  · funext s i
    cases i

theorem rightRank (c : C F) (u y : R F) : formulaRank (rightMatch c u y) = 8 := by
  simp only [rightMatch,formulaRank_ex,formulaRank,litRank,edgeRank]
  rfl

theorem leftRank (c : C F) (x u : R F) : formulaRank (leftMatch c x u) = 8 := by
  simp only [leftMatch,formulaRank_ex,formulaRank,litRank,edgeRank]
  rfl

theorem ex {p : Form (.raw :: F)} (x : R F)
    (h : Deduction Γ (p.instantiateFreeTop (nm x)) k d) :
    Deduction Γ (p.existsFreeTop Kind.raw) (max k (max (sortRank .raw) (formulaRank p) + 2)) (d+1) := by
  obtain ⟨a,r,t⟩ := h
  refine ⟨a.exI p (nm x),?_,?_⟩
  · rw [rank_exI]
    exact max_le_max r le_rfl
  · rw [height_exI]
    exact Nat.succ_le_succ t

end Compose
end Q5Bounds.Frontend.CodeInduction.Quot
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeQuotComposeMap

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeQuotComposeTable
section


/-! # Ordered pairs linked by two successive edges -/
noncomputable section
namespace Q5Bounds.Frontend.CodeInduction.Quot
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Source (Deduction)
open Proof
variable {F : Ctx} {Γ : Assumptions F} {k d : Nat}

open Graph
namespace Compose
variable {G : Ctx} {a b c : C F} {x y z u v w : R F}

open private Q5Bounds.Frontend.Sets.rename_exists from Q5Bounds.Frontend.Sets
open private fwd from Hub.CodeCoordBase

def between (a b : C F) (x y u : R F) : Form F :=
  (Graph.edge a x u).conj (Graph.edge b u y)

def link (a b : C F) (x y : R F) : Form F :=
  (between (up a) (up b) (up x) (up y) .here).existsFreeTop Kind.raw

def recordAt (a b : C F) (x y z : R F) : Form F :=
  (coord (nm x) (nm y) (nm z)).conj (link a b x y)

def onRow (a b : C F) (x z : R F) : Form F :=
  (recordAt (up a) (up b) (up x) .here (up z)).existsFreeTop Kind.raw

def table (a b : C F) (z : R F) : Form F :=
  (onRow (up a) (up b) .here (up z)).existsFreeTop Kind.raw

def law (a b c : C F) : Form F :=
  ((belongs top (.fvar (up c))).iff (table (up a) (up b) .here)).forallFreeTop Kind.raw

theorem rBetween (ρ : VariableRenaming F G) (a b : C F) (x y u : R F) :
    (between a b x y u).renameFree ρ = between (ρ a) (ρ b) (ρ x) (ρ y) (ρ u) := by
  simp only [between,rConj,rEdge]

theorem betweenRank (a b : C F) (x y u : R F) : formulaRank (between a b x y u) = 8 := by
  simp only [between,formulaRank,edgeRank]
  rfl

theorem rLink (ρ : VariableRenaming F G) (a b : C F) (x y : R F) :
    (link a b x y).renameFree ρ = link (ρ a) (ρ b) (ρ x) (ρ y) := by
  simp only [link,Q5Bounds.Frontend.Sets.rename_exists,rBetween]
  rfl

theorem linkRank (a b : C F) (x y : R F) : formulaRank (link a b x y) = 8 := by
  simp only [link,formulaRank_ex,betweenRank]
  rfl

theorem rRecordAt (ρ : VariableRenaming F G) (a b : C F) (x y z : R F) :
    (recordAt a b x y z).renameFree ρ = recordAt (ρ a) (ρ b) (ρ x) (ρ y) (ρ z) := by
  simp only [recordAt,rConj,rCoord,rLink]

theorem recordAtRank (a b : C F) (x y z : R F) : formulaRank (recordAt a b x y z) = 8 := by
  simp only [recordAt,formulaRank,rank_coord,linkRank]
  rfl

theorem rOnRow (ρ : VariableRenaming F G) (a b : C F) (x z : R F) :
    (onRow a b x z).renameFree ρ = onRow (ρ a) (ρ b) (ρ x) (ρ z) := by
  simp only [onRow,Q5Bounds.Frontend.Sets.rename_exists,rRecordAt]
  rfl

theorem onRowRank (a b : C F) (x z : R F) : formulaRank (onRow a b x z) = 8 := by
  simp only [onRow,formulaRank_ex,recordAtRank]
  rfl

theorem rTable (ρ : VariableRenaming F G) (a b : C F) (z : R F) :
    (table a b z).renameFree ρ = table (ρ a) (ρ b) (ρ z) := by
  simp only [table,Q5Bounds.Frontend.Sets.rename_exists,rOnRow]
  rfl

theorem tableRank (a b : C F) (z : R F) : formulaRank (table a b z) = 8 := by
  simp only [table,formulaRank_ex,onRowRank]
  rfl

theorem rLaw (ρ : VariableRenaming F G) (a b c : C F) :
    (law a b c).renameFree ρ = law (ρ a) (ρ b) (ρ c) := by
  simp only [law,rename_forall,rIff,rTable]
  rfl

theorem lawAtClass (a b : C F) :
    classLaw (table (up a) (up b) .here) =
      law (.there a) (.there b) .here := by
  unfold classLaw law
  apply congrArg (Formula.forallFreeTop (σ := language) Kind.raw)
  refine congrArg₂ Formula.iff rfl ?_
  rw [underParam,rTable]
  rfl

abbrev Pairs (Γ : Assumptions F) (d : Nat) :=
  Deduction Γ (.fromSentence RawRelationCodes.unorderedPairs) 5961 d

theorem liftPairs (s : Kind) (h : Pairs Γ d) : Pairs (liftHyps s Γ) (d+1) := by
  cases F <;> exact h.lift s

theorem liftEdge (s : Kind) (h : Deduction Γ (Graph.edge c x y) k d) :
    Deduction (liftHyps s Γ) (Graph.edge (.there c) (.there x) (.there y)) k (d+1) := by
  have t := h.lift s
  rw [weaken,rEdge] at t
  exact t

theorem liftLaw (h : Deduction Γ (law a b c) k d) :
    Deduction (liftHyps .raw Γ) (law (up a) (up b) (up c)) k (d+1) := by
  have t := h.lift .raw
  rw [weaken,rLaw] at t
  exact t

theorem useLaw (h : Deduction Γ (law a b c) 6000 200) (z : R F) :
    Deduction Γ ((belongs (nm z) (.fvar c)).iff (table a b z)) 6000 201 := by
  unfold law at h
  have t := h.allE (nm z)
  rw [atRaw,rIff,rTable] at t
  apply t.enlarge
  · simp only [formulaRank,rank_belongs,tableRank]
    decide
  · exact le_rfl

theorem join (h : Deduction Γ (Graph.edge a x u) 6000 500)
    (g : Deduction Γ (Graph.edge b u y) 6000 500) :
    Deduction Γ (link a b x y) 6000 510 := by
  let p := between (up a) (up b) (up x) (up y) .here
  have t : Deduction Γ (p.instantiateFreeTop (nm u)) 6000 505 := by
    erw [atRaw,rBetween]
    apply (h.andI g).enlarge
    · simp only [formulaRank,edgeRank]
      decide
    · decide
  apply (ex u t).enlarge
  · erw [betweenRank]
    decide
  · decide

private theorem inTable (z : R F)
    (q : Deduction Γ (coord (nm x) (nm y) (nm z)) 0 0)
    (p : Deduction Γ (link a b x y) 6000 512) :
    Deduction Γ (table a b z) 6000 520 := by
  let stepY := recordAt (up a) (up b) (up x) .here (up z)
  have h : Deduction Γ (stepY.instantiateFreeTop (nm y)) 6000 514 := by
    erw [atRaw,rRecordAt]
    apply (q.andI p).enlarge
    · simp only [formulaRank,rank_coord,linkRank]
      decide
    · decide
  let stepX := onRow (up a) (up b) .here (up z)
  have t : Deduction Γ (stepX.instantiateFreeTop (nm x)) 6000 516 := by
    erw [atRaw,rOnRow]
    apply (ex y h).enlarge
    · erw [recordAtRank]
      decide
    · decide
  apply (ex x t).enlarge
  · erw [onRowRank]
    decide
  · decide

private theorem chooseCode (h : Deduction Γ (law a b c) 6000 198)
    (p : Deduction Γ (link a b x y) 6000 510) :
    Deduction (coord (nm (up x)) (nm (up y)) top :: liftHyps .raw Γ)
      ((Graph.edge c x y).weakenFree Kind.raw) 6000 530 := by
  let q := coord (nm (up x)) (nm (up y)) top
  let Δ := q :: liftHyps .raw Γ
  have r : Deduction Δ q 0 0 := .hyp .here
  have s : Deduction Δ (link (up a) (up b) (up x) (up y)) 6000 512 := by
    have m := p.lift .raw
    rw [weaken,rLink] at m
    exact m.weaken q
  have z := (useLaw ((liftLaw h).weaken q) .here).backward.mp (inTable .here r s)
  have w : Deduction Δ (coded c x y) 6000 525 := by
    apply (r.andI z).enlarge
    · simp only [q,formulaRank,rank_coord,rank_belongs,tableRank]
      decide
    · decide
  obtain ⟨t,m,n⟩ := w
  refine ⟨t.exIHere,?_,?_⟩
  · erw [rank_exIHere,codedRank]
    exact max_le m (by decide)
  · erw [height_exIHere]
    omega

theorem insertEdge (pairs : Pairs Γ 156)
    (h : Deduction Γ (law a b c) 6000 198)
    (f : Deduction Γ (Graph.edge a x u) 6000 500)
    (g : Deduction Γ (Graph.edge b u y) 6000 500) :
    Deduction Γ (Graph.edge c x y) 6000 1510 := by
  have d := codeAt x y (pairAll_cost pairs)
  unfold codeFor at d
  apply (d.exE (q := Graph.edge c x y) (chooseCode h (join f g))).enlarge
  · simp only [rank_coord,edgeRank]
    decide
  · decide

end Compose
end Q5Bounds.Frontend.CodeInduction.Quot
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeQuotComposeTable

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeQuotComposeRead
section


/-! # Recovering the intermediate point by uniqueness of both coordinates -/
noncomputable section
namespace Q5Bounds.Frontend.CodeInduction.Quot
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Source (Deduction)
open Proof
variable {F : Ctx} {Γ : Assumptions F} {k d : Nat}

open Graph
namespace Compose
variable {G : Ctx} {a b c : C F} {x y z u v w : R F}

open private fwd from Hub.CodeCoordBase

private theorem changeArg {p : Form (.raw :: F)}
    (e : Deduction Γ (.equal (nm x) (nm y)) 1200 1100)
    (r : formulaRank p = 8) (h : Deduction Γ (p.instantiateFreeTop (nm x)) 1200 d) :
    Deduction Γ (p.instantiateFreeTop (nm y)) 1200 (max d 1101 + 1) := by
  obtain ⟨u,m,n⟩ := e
  obtain ⟨v,a,b⟩ := h
  refine ⟨u.eqSubst p v,?_,?_⟩
  · rw [rank_eqSubst,r]
    omega
  · rw [height_eqSubst]
    omega

private theorem decoded (w : Deduction Γ (recordAt a b u v z) 0 0)
    (r : Deduction Γ (coord (nm x) (nm y) (nm z)) 64 32) :
    Deduction Γ (link a b x y) 1200 1150 := by
  unfold recordAt at w
  have e := uniqueAt (Γ:=Γ) u v x y z
  unfold determined at e
  have f := (e.mp w.left).mp r
  have l : Deduction Γ (.equal (nm u) (nm x)) 1200 1100 := by
    apply f.left.enlarge
    · simp only [formulaRank,rank_coord,linkRank]
      decide
    · decide
  have j : Deduction Γ (.equal (nm v) (nm y)) 1200 1100 := by
    apply f.right.enlarge
    · simp only [formulaRank,rank_coord,linkRank]
      decide
    · decide
  have i : Deduction Γ (link a b x v) 1200 1111 := by
    let p := link (up a) (up b) .here (up v)
    have d : Deduction Γ (p.instantiateFreeTop (nm u)) 1200 1110 := by
      erw [atRaw,rLink]
      apply w.right.enlarge
      · simp only [formulaRank,rank_coord,linkRank]
        decide
      · decide
    have t := changeArg l (linkRank _ _ _ _) d
    erw [atRaw,rLink] at t
    exact t
  let p := link (up a) (up b) (up x) .here
  have d : Deduction Γ (p.instantiateFreeTop (nm v)) 1200 1111 := by
    erw [atRaw,rLink]
    exact i
  have t := changeArg j (linkRank _ _ _ _) d
  erw [atRaw,rLink] at t
  exact t.enlarge le_rfl (by decide)

private theorem liftCoord (h : Deduction Γ (coord (nm x) (nm y) (nm z)) k d) :
    Deduction (liftHyps .raw Γ) (coord (nm (up x)) (nm (up y)) (nm (up z))) k (d+1) := by
  have t := h.lift .raw
  rw [weaken,rCoord] at t
  exact t

private theorem fromTable (h : Deduction Γ (table a b z) 6000 210)
    (r : Deduction Γ (coord (nm x) (nm y) (nm z)) 64 28) :
    Deduction Γ (link a b x y) 6000 1200 := by
  let row := onRow (up a) (up b) .here (up z)
  let point := recordAt (up (up a)) (up (up b)) (up .here) .here (up (up z))
  let Δ := row :: liftHyps .raw Γ
  let Θ := point :: liftHyps .raw Δ
  have t : Deduction Θ point 0 0 := .hyp .here
  have k := decoded t ((liftCoord ((liftCoord r).weaken row)).weaken point)
  have p : Deduction Δ (point.existsFreeTop Kind.raw) 0 0 := .hyp .here
  have w : Deduction Δ (link (up a) (up b) (up x) (up y)) 1200 1160 := by
    let q := link (up a) (up b) (up x) (up y)
    have d : Deduction Θ (q.weakenFree Kind.raw) 1200 1150 := by
      erw [weaken,rLink]
      exact k
    apply (p.exE (q := q) d).enlarge
    · simp only [point,q,recordAtRank,linkRank]
      decide
    · decide
  have v : Deduction Δ ((link a b x y).weakenFree Kind.raw) 1200 1160 := by
    rw [weaken,rLink]
    exact w
  unfold table at h
  apply (h.exE (q := link a b x y) v).enlarge
  · simp only [onRowRank,linkRank]
    decide
  · decide

theorem readEdge (h : Deduction Γ (law a b c) 6000 198)
    (w : Deduction Γ (Graph.edge c x y) 0 0) :
    Deduction Γ (link a b x y) 6000 1210 := by
  let Δ := coded c x y :: liftHyps .raw Γ
  have d : Deduction Δ (coded c x y) 0 0 := .hyp .here
  unfold coded at d
  have r : Deduction Δ (coord (nm (up x)) (nm (up y)) top) 64 28 := by
    apply d.left.enlarge
    · simp only [formulaRank,rank_coord,rank_belongs]
      decide
    · decide
  have m : Deduction Δ (table (up a) (up b) .here) 6000 210 := by
    apply ((fwd (useLaw ((liftLaw h).weaken (coded c x y)) .here)).mp d.right).enlarge
    · simp only [formulaRank,rank_coord,rank_belongs,tableRank]
      decide
    · decide
  have v : Deduction Δ ((link a b x y).weakenFree Kind.raw) 6000 1200 := by
    rw [weaken,rLink]
    exact fromTable m r
  unfold Graph.edge at w
  apply (w.exE (q := link a b x y) v).enlarge
  · simp only [codedRank,linkRank]
    decide
  · decide

end Compose
end Q5Bounds.Frontend.CodeInduction.Quot
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeQuotComposeRead

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeQuotComposeMatch
section


/-! # Matching children through the intermediate point -/
noncomputable section
namespace Q5Bounds.Frontend.CodeInduction.Quot
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Source (Deduction)
open Proof
variable {F : Ctx} {Γ : Assumptions F} {k d : Nat}

open Graph
namespace Compose
variable {G : Ctx} {a b c : C F} {x y z u v w : R F}

theorem liftSound (s : Kind) (h : Deduction Γ (Graph.sound c) k d) :
    Deduction (liftHyps s Γ) (Graph.sound (.there c)) k (d+1) := by
  have t := h.lift s
  rw [weaken,rSound] at t
  exact t

theorem advance (h : Deduction Γ (Graph.sound c) 6000 200)
    (e : Deduction Γ (Graph.edge c x y) 6000 200) :
    Deduction Γ ((forth c x y).conj (back c x y)) 6000 210 := by
  unfold Graph.sound at h
  have l : Deduction Γ ((Graph.step (up c) (up x) .here).forallFreeTop Kind.raw) 6000 201 := by
    have m := h.allE (nm x)
    rw [atRaw,rename_forall,rStep] at m
    apply m.enlarge
    · simp only [formulaRank_all,stepRank]
      decide
    · exact le_rfl
  have r : Deduction Γ (Graph.step c x y) 6000 202 := by
    have m := l.allE (nm y)
    rw [atRaw,rStep] at m
    apply m.enlarge
    · rw [stepRank]
      decide
    · exact le_rfl
  unfold Graph.step at r
  exact (r.mp e).enlarge (by decide) (by decide)

theorem followRight (h : Deduction Γ (forth c x y) 6000 300)
    (l : Deduction Γ (lit u x) 6000 300) :
    Deduction Γ (rightMatch c u y) 6000 310 := by
  unfold forth at h
  have v := h.allE (nm u)
  rw [atRaw,rImp,rRight] at v
  apply (v.mp l).enlarge
  · simp only [formulaRank,litRank,rightRank]
    decide
  · decide

theorem followLeft (h : Deduction Γ (back c x y) 6000 300)
    (l : Deduction Γ (lit u y) 6000 300) :
    Deduction Γ (leftMatch c x u) 6000 310 := by
  unfold back at h
  have v := h.allE (nm u)
  rw [atRaw,rImp,rLeft] at v
  apply (v.mp l).enlarge
  · simp only [formulaRank,litRank,leftRank]
    decide
  · decide

private theorem finishRight (p : Pairs Γ 154) (h : Deduction Γ (law a b c) 6000 196)
    (f : Deduction Γ (Graph.edge a u v) 6000 498)
    (g : Deduction Γ (rightMatch b v z) 6000 310) :
    Deduction Γ (rightMatch c u z) 6000 1530 := by
  let q := (lit .here (up z)).conj (Graph.edge (up b) (up v) .here)
  let Δ := q :: liftHyps .raw Γ
  have w : Deduction Δ q 0 0 := .hyp .here
  unfold q at w
  have l : Deduction Δ (lit .here (up z)) 32 1 := by
    apply w.left.enlarge
    · simp only [formulaRank,litRank,edgeRank]
      decide
    · exact le_rfl
  have t : Deduction Δ (Graph.edge (up b) (up v) .here) 6000 500 := by
    apply w.right.enlarge
    · simp only [formulaRank,litRank,edgeRank]
      decide
    · decide
  have s := (liftEdge .raw f).weaken q
  have m := insertEdge ((liftPairs .raw p).weaken q) ((liftLaw h).weaken q) s t
  let goal := (lit .here (up z)).conj (Graph.edge (up c) (up u) .here)
  have r : Deduction Δ goal 6000 1515 := by
    apply (l.andI m).enlarge
    · simp only [formulaRank,litRank,edgeRank]
      decide
    · decide
  obtain ⟨j,js,jt⟩ := r
  have o : Deduction Δ ((rightMatch c u z).weakenFree Kind.raw) 6000 1520 := by
    refine ⟨j.exIHere,?_,?_⟩
    · erw [rank_exIHere]
      simp only [goal,formulaRank,litRank,edgeRank]
      exact max_le js (by decide)
    · erw [height_exIHere]
      omega
  unfold rightMatch at g
  apply (g.exE (q := rightMatch c u z) o).enlarge
  · simp only [formulaRank,litRank,edgeRank,rightRank]
    decide
  · decide

theorem relayRight (p : Pairs Γ 152) (h : Deduction Γ (law a b c) 6000 194)
    (f : Deduction Γ (rightMatch a u y) 6000 310)
    (g : Deduction Γ (forth b y z) 6000 250) :
    Deduction Γ (rightMatch c u z) 6000 1540 := by
  let q := (lit .here (up y)).conj (Graph.edge (up a) (up u) .here)
  let Δ := q :: liftHyps .raw Γ
  have k : Deduction Δ q 0 0 := .hyp .here
  unfold q at k
  have l : Deduction Δ (lit .here (up y)) 6000 300 := by
    apply k.left.enlarge
    · simp only [formulaRank,litRank,edgeRank]
      decide
    · decide
  have t : Deduction Δ (Graph.edge (up a) (up u) .here) 6000 498 := by
    apply k.right.enlarge
    · simp only [formulaRank,litRank,edgeRank]
      decide
    · decide
  have v := (g.lift .raw).weaken q
  rw [weaken,rForth] at v
  have d := followRight (v.enlarge le_rfl (by decide)) l
  have b : Deduction Δ ((rightMatch c u z).weakenFree Kind.raw) 6000 1530 := by
    rw [weaken,rRight]
    exact finishRight ((liftPairs .raw p).weaken q) ((liftLaw h).weaken q) t d
  unfold rightMatch at f
  apply (f.exE (q := rightMatch c u z) b).enlarge
  · simp only [formulaRank,litRank,edgeRank,rightRank]
    decide
  · decide

private theorem finishLeft (p : Pairs Γ 154) (h : Deduction Γ (law a b c) 6000 196)
    (f : Deduction Γ (Graph.edge b v w) 6000 498)
    (g : Deduction Γ (leftMatch a x v) 6000 310) :
    Deduction Γ (leftMatch c x w) 6000 1530 := by
  let q := (lit .here (up x)).conj (Graph.edge (up a) .here (up v))
  let Δ := q :: liftHyps .raw Γ
  have r₀ : Deduction Δ q 0 0 := .hyp .here
  unfold q at r₀
  have l : Deduction Δ (lit .here (up x)) 32 1 := by
    apply r₀.left.enlarge
    · simp only [formulaRank,litRank,edgeRank]
      decide
    · exact le_rfl
  have t : Deduction Δ (Graph.edge (up a) .here (up v)) 6000 500 := by
    apply r₀.right.enlarge
    · simp only [formulaRank,litRank,edgeRank]
      decide
    · decide
  have s := (liftEdge .raw f).weaken q
  have m := insertEdge ((liftPairs .raw p).weaken q) ((liftLaw h).weaken q) t s
  let goal := (lit .here (up x)).conj (Graph.edge (up c) .here (up w))
  have r : Deduction Δ goal 6000 1515 := by
    apply (l.andI m).enlarge
    · simp only [formulaRank,litRank,edgeRank]
      decide
    · decide
  obtain ⟨j,js,jt⟩ := r
  have o : Deduction Δ ((leftMatch c x w).weakenFree Kind.raw) 6000 1520 := by
    refine ⟨j.exIHere,?_,?_⟩
    · erw [rank_exIHere]
      simp only [goal,formulaRank,litRank,edgeRank]
      exact max_le js (by decide)
    · erw [height_exIHere]
      omega
  unfold leftMatch at g
  apply (g.exE (q := leftMatch c x w) o).enlarge
  · simp only [formulaRank,litRank,edgeRank,leftRank]
    decide
  · decide

theorem relayLeft (p : Pairs Γ 152) (h : Deduction Γ (law a b c) 6000 194)
    (f : Deduction Γ (leftMatch b y w) 6000 310)
    (g : Deduction Γ (back a x y) 6000 250) :
    Deduction Γ (leftMatch c x w) 6000 1540 := by
  let q := (lit .here (up y)).conj (Graph.edge (up b) .here (up w))
  let Δ := q :: liftHyps .raw Γ
  have k : Deduction Δ q 0 0 := .hyp .here
  unfold q at k
  have l : Deduction Δ (lit .here (up y)) 6000 300 := by
    apply k.left.enlarge
    · simp only [formulaRank,litRank,edgeRank]
      decide
    · decide
  have t : Deduction Δ (Graph.edge (up b) .here (up w)) 6000 498 := by
    apply k.right.enlarge
    · simp only [formulaRank,litRank,edgeRank]
      decide
    · decide
  have v := (g.lift .raw).weaken q
  rw [weaken,rBack] at v
  have d := followLeft (v.enlarge le_rfl (by decide)) l
  have b : Deduction Δ ((leftMatch c x w).weakenFree Kind.raw) 6000 1530 := by
    rw [weaken,rLeft]
    exact finishLeft ((liftPairs .raw p).weaken q) ((liftLaw h).weaken q) t d
  unfold leftMatch at f
  apply (f.exE (q := leftMatch c x w) b).enlarge
  · simp only [formulaRank,litRank,edgeRank,leftRank]
    decide
  · decide

end Compose
end Q5Bounds.Frontend.CodeInduction.Quot
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeQuotComposeMatch

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeQuotComposeProof
section


/-! # A bisimulation certificate for the composite class -/
noncomputable section
namespace Q5Bounds.Frontend.CodeInduction.Quot
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Source (Deduction)
open Proof
variable {F : Ctx} {Γ : Assumptions F} {k d : Nat}

open Graph
namespace Compose
variable {G : Ctx} {a b c : C F} {x y z u v w : R F}

private theorem matchesRight (p : Pairs Γ 150) (h : Deduction Γ (law a b c) 6000 192)
    (f : Deduction Γ (forth a x y) 6000 248)
    (g : Deduction Γ (forth b y z) 6000 248) :
    Deduction Γ (forth c x z) 6000 1550 := by
  let q := lit .here (up x)
  let Δ := q :: liftHyps .raw Γ
  have l : Deduction Δ q 6000 300 := (Deduction.hyp .here).enlarge (by decide) (by decide)
  have r := (f.lift .raw).weaken q
  have s := (g.lift .raw).weaken q
  rw [weaken,rForth] at r s
  have w := followRight (r.enlarge le_rfl (by decide)) l
  have m := relayRight ((liftPairs .raw p).weaken q) ((liftLaw h).weaken q) w s
  apply m.intro.allI.enlarge
  · simp only [q,formulaRank,litRank,rightRank]
    decide
  · decide

private theorem matchesLeft (p : Pairs Γ 150) (h : Deduction Γ (law a b c) 6000 192)
    (f : Deduction Γ (back a x y) 6000 248)
    (g : Deduction Γ (back b y z) 6000 248) :
    Deduction Γ (back c x z) 6000 1550 := by
  let q := lit .here (up z)
  let Δ := q :: liftHyps .raw Γ
  have l : Deduction Δ q 6000 300 := (Deduction.hyp .here).enlarge (by decide) (by decide)
  have r := (f.lift .raw).weaken q
  have s := (g.lift .raw).weaken q
  rw [weaken,rBack] at r s
  have w := followLeft (s.enlarge le_rfl (by decide)) l
  have m := relayLeft ((liftPairs .raw p).weaken q) ((liftLaw h).weaken q) w r
  apply m.intro.allI.enlarge
  · simp only [q,formulaRank,litRank,leftRank]
    decide
  · decide

private theorem viaMiddle (p : Pairs Γ 150) (h : Deduction Γ (law a b c) 6000 192)
    (f : Deduction Γ (Graph.sound a) 6000 190)
    (g : Deduction Γ (Graph.sound b) 6000 190)
    (e : Deduction Γ (between a b x z y) 0 0) :
    Deduction Γ ((forth c x z).conj (back c x z)) 6000 1560 := by
  unfold between at e
  have l := advance (f.enlarge le_rfl (by decide)) (e.left.enlarge
    (by simp only [formulaRank,edgeRank]; decide) (by decide))
  have r := advance (g.enlarge le_rfl (by decide)) (e.right.enlarge
    (by simp only [formulaRank,edgeRank]; decide) (by decide))
  have t := matchesRight p h (l.left.enlarge (by
    simp only [formulaRank,forthRank,backRank]
    decide) (by decide)) (r.left.enlarge (by
    simp only [formulaRank,forthRank,backRank]
    decide) (by decide))
  have s := matchesLeft p h (l.right.enlarge (by
    simp only [formulaRank,forthRank,backRank]
    decide) (by decide)) (r.right.enlarge (by
    simp only [formulaRank,forthRank,backRank]
    decide) (by decide))
  apply (t.andI s).enlarge
  · simp only [formulaRank,forthRank,backRank]
    decide
  · decide

private theorem newStep (x z : R F) (p : Pairs Γ 147)
    (h : Deduction Γ (law a b c) 6000 189)
    (f : Deduction Γ (Graph.sound a) 6000 187)
    (g : Deduction Γ (Graph.sound b) 6000 187) :
    Deduction Γ (Graph.step c x z) 6000 1570 := by
  let q := Graph.edge c x z
  let Δ := q :: Γ
  let t := between (up a) (up b) (up x) (up z) .here
  let Θ := t :: liftHyps .raw Δ
  have e : Deduction Δ q 0 0 := .hyp .here
  have m := readEdge ((h.weaken q).enlarge le_rfl (by decide)) e
  unfold link at m
  let goal := (forth c x z).conj (back c x z)
  have v : Deduction Θ (goal.weakenFree Kind.raw) 6000 1560 := by
    erw [weaken,rConj,rForth,rBack]
    exact viaMiddle ((liftPairs .raw (p.weaken q)).weaken t)
      ((liftLaw (h.weaken q)).weaken t) ((liftSound .raw (f.weaken q)).weaken t)
      ((liftSound .raw (g.weaken q)).weaken t) (y := .here) (.hyp .here)
  apply (m.exE (q := goal) v).intro.enlarge
  · simp only [goal,q,formulaRank,edgeRank,forthRank,backRank,betweenRank]
    decide
  · decide

theorem newSound (p : Pairs Γ 145)
    (h : Deduction Γ (law a b c) 6000 187)
    (f : Deduction Γ (Graph.sound a) 6000 185)
    (g : Deduction Γ (Graph.sound b) 6000 185) :
    Deduction Γ (Graph.sound c) 6000 1580 := by
  have m := newStep (up .here) .here (liftPairs .raw (liftPairs .raw p))
    (liftLaw (liftLaw h)) (liftSound .raw (liftSound .raw f)) (liftSound .raw (liftSound .raw g))
  apply m.allI.allI.enlarge
  · simp only [formulaRank_all,stepRank]
    decide
  · decide

theorem newPacket (p : Pairs Γ 145)
    (h : Deduction Γ (law a b c) 6000 187)
    (f : Deduction Γ (packet a x y) 6000 180)
    (g : Deduction Γ (packet b y z) 6000 180) :
    Deduction Γ (packet c x z) 16000 1600 := by
  unfold packet at f g
  have fa := f.left.enlarge (show _ ≤ 6000 by
    simp only [formulaRank,soundRank,edgeRank]
    decide) (show _ ≤ 185 by decide)
  have gb := g.left.enlarge (show _ ≤ 6000 by
    simp only [formulaRank,soundRank,edgeRank]
    decide) (show _ ≤ 185 by decide)
  have u := newSound p h fa gb
  have m := insertEdge (p.enlarge le_rfl (by decide)) (h.enlarge le_rfl (by decide))
    (f.right.enlarge (by simp only [formulaRank,soundRank,edgeRank]; decide) (by decide))
    (g.right.enlarge (by simp only [formulaRank,soundRank,edgeRank]; decide) (by decide))
  apply (u.andI m).enlarge
  · simp only [formulaRank,soundRank,edgeRank]
    decide
  · decide

end Compose
end Q5Bounds.Frontend.CodeInduction.Quot
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeQuotComposeProof

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeQuotCompose
section


/-! # Transitivity of the class-coded equality pattern at the input -/
noncomputable section
namespace Q5Bounds.Frontend.CodeInduction.Quot
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Source (Deduction)
open Proof
variable {F : Ctx} {Γ : Assumptions F} {k d : Nat}

open Graph
namespace Compose
variable {a b c : C F} {x y z : R F}

theorem liftPacket (s : Kind) (h : Deduction Γ (packet c x y) k d) :
    Deduction (liftHyps s Γ) (packet (.there c) (.there x) (.there y)) k (d+1) := by
  unfold packet at h
  have t := h.lift s
  rw [weaken,rConj,rSound,rEdge] at t
  exact t

private theorem viaClass (small : F.length ≤ 100) (short : Γ.length ≤ 100)
    (p : Pairs Γ 143)
    (f : Deduction Γ (packet a x y) 6000 178)
    (g : Deduction Γ (packet b y z) 6000 178) :
    Deduction Γ (ep x z) 16000 1610 := by
  let P := table (up a) (up b) .here
  let Δ := classLaw P :: liftHyps .cls Γ
  have r : formulaRank P ≤ 1000 := (tableRank _ _ _).le.trans (by decide)
  have l : Deduction Δ (law (.there a) (.there b) .here) 6000 187 := by
    rw [← lawAtClass]
    exact (Deduction.hyp .here).enlarge (by decide) (by decide)
  have m := newPacket ((liftPairs .cls p).weaken (classLaw P)) l
    ((liftPacket .cls f).weaken _) ((liftPacket .cls g).weaken _)
  exact (byClass (x:=x) (y:=z) P small short r m).enlarge le_rfl (by decide)

private theorem openRight (small : F.length ≤ 99) (short : Γ.length ≤ 99)
    (p : Pairs Γ 141)
    (f : Deduction Γ (packet a x y) 6000 176)
    (g : Deduction Γ (ep y z) 6000 176) :
    Deduction Γ (ep x z) 16000 1620 := by
  let q := packet .here (.there y) (.there z)
  let Δ := q :: liftHyps .cls Γ
  have h : Deduction Δ q 6000 178 := (Deduction.hyp .here).enlarge (by decide) (by decide)
  have t : Deduction Δ ((ep x z).weakenFree Kind.cls) 16000 1610 := by
    rw [weaken,rEp]
    exact viaClass (Nat.succ_le_succ small)
      (by simp only [Δ,List.length_cons,liftHyps,List.length_map]; omega)
      ((liftPairs .cls p).weaken q) ((liftPacket .cls f).weaken q) h
  rw [epOpen] at g
  apply (g.exE (q := ep x z) t).enlarge
  · rw [packetRank]
    have := epRank x z
    omega
  · decide

private theorem openLeft (small : F.length ≤ 98) (short : Γ.length ≤ 98)
    (p : Pairs Γ 139)
    (f : Deduction Γ (ep x y) 6000 174)
    (g : Deduction Γ (ep y z) 6000 174) :
    Deduction Γ (ep x z) 16000 1630 := by
  let q := packet .here (.there x) (.there y)
  let Δ := q :: liftHyps .cls Γ
  have h : Deduction Δ q 6000 176 := (Deduction.hyp .here).enlarge (by decide) (by decide)
  have t : Deduction Δ ((ep x z).weakenFree Kind.cls) 16000 1620 := by
    have r := g.lift .cls
    rw [weaken,rEp] at r ⊢
    exact openRight (Nat.succ_le_succ small)
      (by simp only [Δ,List.length_cons,liftHyps,List.length_map]; omega)
      ((liftPairs .cls p).weaken q) h (r.weaken q)
  rw [epOpen] at f
  apply (f.exE (q := ep x z) t).enlarge
  · rw [packetRank]
    have := epRank x z
    omega
  · decide

/-- Transitivity follows by comprehending all codes of pairs joined through
an intermediate variable in the two witness classes. -/
theorem transitive (x y z : R F) (small : F.length ≤ 98) (short : Γ.length ≤ 96)
    (p : Pairs Γ 137) : Deduction Γ (composition x y z) 16000 14000 := by
  let Δ := ep y z :: ep x y :: Γ
  have f : Deduction Δ (ep x y) 6000 174 :=
    (Deduction.hyp (.there .here)).enlarge (by decide) (by decide)
  have g : Deduction Δ (ep y z) 6000 174 :=
    (Deduction.hyp .here).enlarge (by decide) (by decide)
  have t := openLeft small (by simp only [List.length_cons]; omega)
    ((p.weaken (ep x y)).weaken (ep y z)) f g
  apply t.intro.intro.enlarge
  · have := epRank x z
    have l := epRank x y
    have r := epRank y z
    simp only [formulaRank]
    omega
  · decide

end Compose

namespace Input
open Source.Forcing.Realize.Critical

theorem comp : Deduction (pick X A :: liftHyps .raw (inside context))
    (composition (.there Y) (.there X) .here) 16000 14000 := by
  refine Compose.transitive (Γ := pick X A :: liftHyps .raw (inside context))
    (.there Y) (.there X) .here (by decide) (by decide) ?_
  exact ((Compose.liftPairs .raw pairsInside).weaken _).enlarge le_rfl (by decide)

end Input

end Q5Bounds.Frontend.CodeInduction.Quot
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeQuotCompose

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeQuotMergeClass
section


/-! # Extending the union of the two directions of bisimilarity

The class includes every coded edge of a bisimulation, every reversed
edge, and the proposed new pair. Quantification over all readings of
one code permits direct elimination of the class membership test. -/
noncomputable section
namespace Q5Bounds.Frontend.CodeInduction.Quot
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Source (Deduction)
open Proof
open Graph
namespace Merge
variable {F : Ctx} {Γ : Assumptions F} {k d : Nat}
variable {c l : C F} {x y u v a b z : R F}

open private fwd raiseRef from Hub.CodeCoordBase

abbrev liftC {s : Kind} (x : Variable F s) : Variable (.cls :: F) s := .there x

def ready (x y : R F) : Form F :=
  (packet .here (liftC x) (liftC y)).existsFreeTop Kind.cls

def either (x y : R F) := (ready x y).disj (ready y x)
def root (x y u v : R F) := (Diagonal.same x u).conj (Diagonal.same y v)
def link (x y u v : R F) := (either u v).disj (root x y u v)

def readCode (x y z u v : R F) :=
  (coord (nm u) (nm v) (nm z)).imp (link x y u v)

def row (x y z u : R F) : Form F :=
  (readCode (up x) (up y) (up z) (up u) .here).forallFreeTop Kind.raw

def block (x y z : R F) : Form F :=
  (row (up x) (up y) (up z) .here).forallFreeTop Kind.raw

abbrev predicate (x y : R F) := block (up x) (up y) .here

def law (c : C F) (x y : R F) : Form F :=
  ((belongs top (.fvar (up c))).iff (predicate x y)).forallFreeTop Kind.raw

theorem readyRank (x y : R F) : formulaRank (ready x y) = 18 := by
  rw [ready,formulaRank_ex,packetRank]; rfl

theorem eitherRank (x y : R F) : formulaRank (either x y) = 18 := by
  rw [either,formulaRank,readyRank,readyRank]; rfl

theorem rootRank (x y a b : R F) : formulaRank (root x y a b) = 0 := rfl

theorem linkRank (x y a b : R F) : formulaRank (link x y a b) = 18 := by
  rw [link,formulaRank,eitherRank,rootRank]; rfl

theorem readRank (x y z u v : R F) : formulaRank (readCode x y z u v) = 20 := by
  rw [readCode,formulaRank,rank_coord,linkRank]; rfl

theorem rowRank (x y z u : R F) : formulaRank (row x y z u) = 22 := by
  rw [row,formulaRank_all,readRank]

theorem blockRank (x y z : R F) : formulaRank (block x y z) = 24 := by
  rw [block,formulaRank_all,rowRank]

open Compose (rConj rIff rImp rEp rEdge rCoord atRaw)
variable {G : Ctx}

theorem rReady (ρ : VariableRenaming F G) (u v : R F) :
    (ready u v).renameFree ρ = ready (ρ u) (ρ v) := by
  have h := rEp ρ u v
  rw [epOpen,epOpen] at h
  exact h

theorem rEither (ρ : VariableRenaming F G) (u v : R F) :
    (either u v).renameFree ρ = either (ρ u) (ρ v) := by
  unfold either
  exact congrArg₂ Formula.disj (rReady ρ u v) (rReady ρ v u)

theorem rLink (ρ : VariableRenaming F G) (x y a b : R F) :
    (link x y a b).renameFree ρ = link (ρ x) (ρ y) (ρ a) (ρ b) :=
  congrArg₂ Formula.disj (rEither ρ a b) rfl

theorem rReadCode (ρ : VariableRenaming F G) (x y z u v : R F) :
    (readCode x y z u v).renameFree ρ = readCode (ρ x) (ρ y) (ρ z) (ρ u) (ρ v) :=
  congrArg₂ Formula.imp (rCoord ρ u v z) (rLink ρ x y u v)

theorem rRow (ρ : VariableRenaming F G) (x y z u : R F) :
    (row x y z u).renameFree ρ = row (ρ x) (ρ y) (ρ z) (ρ u) := by
  rw [row,rename_forall,rReadCode]
  rfl

theorem rBlock (ρ : VariableRenaming F G) (x y z : R F) :
    (block x y z).renameFree ρ = block (ρ x) (ρ y) (ρ z) := by
  rw [block,rename_forall,rRow]
  rfl

theorem rLaw (ρ : VariableRenaming F G) (c : C F) (x y : R F) :
    (law c x y).renameFree ρ = law (ρ c) (ρ x) (ρ y) := by
  simp only [law,rename_forall,rIff,predicate,rBlock]
  rfl

theorem lawAtClass (x y : R F) :
    classLaw (predicate x y) = law .here (liftC x) (liftC y) := by
  unfold classLaw law
  apply congrArg (Formula.forallFreeTop (σ := language) Kind.raw)
  refine congrArg₂ Formula.iff rfl ?_
  rw [underParam,predicate,rBlock]
  rfl

def raise (h : Ref Γ (law c x y)) : Ref (liftHyps .raw Γ) (law (up c) (up x) (up y)) := by
  have t := raiseRef h
  rw [Compose.weaken,rLaw] at t
  exact t

theorem readLaw (h : Ref Γ (law c x y)) (q : Form (.raw :: F)) :
    Deduction (q :: liftHyps .raw Γ)
      ((belongs top (.fvar (up c))).iff (predicate x y)) 32 1 := by
  have a : Deduction (q :: liftHyps .raw Γ) (law (up c) (up x) (up y)) 0 0 :=
    .hyp (.there (raise h))
  unfold law at a
  have t := a.allE (nm .here)
  rw [atRaw,rIff,predicate,rBlock] at t
  apply t.enlarge _ le_rfl
  simp only [formulaRank,rank_belongs,blockRank]; decide

private theorem useBlock (u v : R F) (h : Deduction Γ (block x y z) 64 4) :
    Deduction Γ (readCode x y z u v) 64 6 := by
  have t : Deduction Γ (row x y z u) 64 5 := by
    unfold block at h
    have w := h.allE (nm u)
    rw [atRaw,rRow] at w
    apply w.enlarge _ le_rfl
    rw [rowRank]; decide
  unfold row at t
  have w := t.allE (nm v)
  rw [atRaw,rReadCode] at w
  apply w.enlarge _ le_rfl
  rw [readRank]; decide

theorem collapse (h : Ref Γ (law c x y)) (u v : R F) :
    Deduction Γ ((edge c u v).imp (link x y u v)) 128 16 := by
  let Δ := edge c u v :: Γ
  let Θ := coded c u v :: liftHyps .raw Δ
  have d : Deduction Δ ((coded c u v).existsFreeTop Kind.raw) 0 0 := .hyp .here
  have w : Deduction Θ (coded c u v) 0 0 := .hyp .here
  unfold coded at w
  have b : Deduction Θ (predicate x y) 64 4 := by
    apply ((fwd (readLaw (.there (q := edge c u v) h) (coded c u v))).mp w.right).enlarge
    · simp only [formulaRank,rank_coord,rank_belongs,predicate,blockRank]; decide
    · decide
  have a := (useBlock (up u) (up v) b).mp w.left
  have s : Deduction Θ ((link x y u v).weakenFree Kind.raw) 64 7 := by
    rw [Compose.weaken,rLink]
    apply a.enlarge _ le_rfl
    simp only [formulaRank,rank_coord,rank_belongs]; decide
  apply (d.exE (q:=link x y u v) s).intro.enlarge
  · simp only [formulaRank,codedRank,edgeRank,linkRank]; decide
  · decide

end Merge
end Q5Bounds.Frontend.CodeInduction.Quot
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeQuotMergeClass

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeQuotMergeFlow
section


/-! # Matching a literal member along either direction of a bisimulation -/
noncomputable section
namespace Q5Bounds.Frontend.CodeInduction.Quot
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Source (Deduction)
open Proof
open Graph
namespace Merge
variable {F : Ctx} {Γ : Assumptions F} {k d : Nat}
variable {c l : C F} {x y u v a b z : R F}

open Compose (rImp rConj rEdge rSound rForth rBack rightRank leftRank atRaw)
open Source.Forcing.Realize.Critical.Local.Owner (opened)
open private Q5Bounds.Frontend.Sets.rename_exists from Q5Bounds.Frontend.Sets

def witness (u y v : R F) : Form F := (lit v y).conj (either u v)
def track (u y : R F) : Form F := (witness (up u) (up y) .here).existsFreeTop Kind.raw
def flow (x y : R F) : Form F :=
  ((lit .here (up x)).imp (track .here (up y))).forallFreeTop Kind.raw
def matchBoth (x y : R F) := (flow x y).conj (flow y x)

theorem witRank (u y v : R F) : formulaRank (witness u y v) = 18 := by
  rw [witness,formulaRank,litRank,eitherRank]; rfl

theorem trackRank (u y : R F) : formulaRank (track u y) = 18 := by
  rw [track,formulaRank_ex,witRank]; rfl

theorem flowRank (x y : R F) : formulaRank (flow x y) = 22 := by
  rw [flow,formulaRank_all,formulaRank,litRank,trackRank]; rfl

theorem bothRank (x y : R F) : formulaRank (matchBoth x y) = 22 := by
  rw [matchBoth,formulaRank,flowRank,flowRank]; rfl

variable {G : Ctx}

theorem rTrack (ρ : VariableRenaming F G) (u y : R F) :
    (track u y).renameFree ρ = track (ρ u) (ρ y) := by
  simp only [track,Q5Bounds.Frontend.Sets.rename_exists,witness,rConj,rEither]; rfl

theorem rFlow (ρ : VariableRenaming F G) (x y : R F) :
    (flow x y).renameFree ρ = flow (ρ x) (ρ y) := by
  simp only [flow,rename_forall,rImp,rTrack]; rfl

theorem rBoth (ρ : VariableRenaming F G) (x y : R F) :
    (matchBoth x y).renameFree ρ = matchBoth (ρ x) (ρ y) := by
  simp only [matchBoth,rConj,rFlow]

theorem orL {p q : Form F} (h : Deduction Γ p k d) :
    Deduction Γ (p.disj q) (max k (formulaRank (p.imp (p.disj q)))) (d+1) := by
  obtain ⟨a,r,t⟩ := h
  exact ⟨a.orL,max_le_max r le_rfl,Nat.succ_le_succ (max_le t (Nat.zero_le _))⟩

theorem orR {p q : Form F} (h : Deduction Γ q k d) :
    Deduction Γ (p.disj q) (max k (formulaRank (q.imp (p.disj q)))) (d+1) := by
  obtain ⟨a,r,t⟩ := h
  exact ⟨a.orR,max_le_max r le_rfl,Nat.succ_le_succ (max_le t (Nat.zero_le _))⟩

private def replaceClass (c : C F) : VariableRenaming (.cls :: F) F := fun {_} i =>
  match i with
  | .here => c
  | .there j => j

private theorem instPacket (c : C F) (x y : R F) :
    (packet .here (liftC x) (liftC y)).instantiateFreeTop (.fvar c) = packet c x y := by
  let p := packet .here (liftC x) (liftC y)
  have t : p.instantiateFreeTop (.fvar c) = p.renameFree (replaceClass c) := by
    rw [show p.renameFree (replaceClass c) =
        inst p (VariableSubstitution.of_renaming (replaceClass c))
        from (Formula.substituteMapped_of_renaming _ _).symm]
    simp only [inst,Formula.substituteFree,Substitution.free_map,Formula.instantiateFreeTop,
      Substitution.instantiateFreeTop,Formula.substitute]
    congr 1
    funext s i
    cases i <;> rfl
  change p.instantiateFreeTop (.fvar c) = _
  rw [t]
  simp only [p,packet,rConj,rSound,rEdge]; rfl

private theorem record (s : Deduction Γ (sound c) 64 6)
    (e : Deduction Γ (edge c u v) 64 6) :
    Deduction Γ (ready u v) 64 10 := by
  let b := packet .here (liftC u) (liftC v)
  have t : Deduction Γ (b.instantiateFreeTop (.fvar c)) 64 8 := by
    rw [instPacket]
    apply (s.andI e).enlarge _ le_rfl
    simp only [formulaRank,soundRank,edgeRank]; decide
  obtain ⟨w,r,h⟩ := t
  refine ⟨w.exI b (.fvar c),?_,?_⟩
  · erw [rank_exI,packetRank]; exact max_le r (by decide)
  · erw [height_exI]; omega

private theorem finishTrack
    (m : Deduction Γ (lit v y) 64 4) (a : Deduction Γ (either u v) 64 12) :
    Deduction Γ (track u y) 64 16 := by
  have e : Deduction Γ ((witness (up u) (up y) .here).instantiateFreeTop (nm v)) 64 13 := by
    rw [Compose.atRaw,witness,rConj,rEither]
    apply (m.andI a).enlarge _ le_rfl
    simp only [formulaRank,litRank,eitherRank]; decide
  apply (Compose.ex v e).enlarge
  · rw [witRank]; decide
  · decide

theorem viaForth (s : Deduction Γ (sound c) 64 4)
    (h : Deduction Γ (rightMatch c u y) 64 12) :
    Deduction Γ (track u y) 64 24 := by
  let b := (lit .here (up y)).conj (edge (up c) (up u) .here)
  let Δ := b :: liftHyps .raw Γ
  have r : Deduction Δ b 0 0 := .hyp .here
  have t := (s.lift .raw).weaken b
  rw [Compose.weaken,rSound] at t
  have a : Deduction Δ (either (up u) .here) 64 12 := by
    apply (orL (record (u:=up u) (v:=.here) t
      (r.right.enlarge (by simp only [formulaRank,litRank,edgeRank]; decide) (by decide)))).enlarge
    · simp only [formulaRank,readyRank]; decide
    · decide
  have p : Deduction Δ ((track u y).weakenFree Kind.raw) 64 16 := by
    rw [Compose.weaken,rTrack]
    exact finishTrack (r.left.enlarge (by simp only [formulaRank,litRank,edgeRank]; decide)
      (by decide)) a
  apply (h.exE (b:=b) (q:=track u y) p).enlarge
  · simp only [b,formulaRank,litRank,edgeRank,trackRank]; decide
  · decide

theorem viaBack (s : Deduction Γ (sound c) 64 4)
    (h : Deduction Γ (leftMatch c y u) 64 12) :
    Deduction Γ (track u y) 64 24 := by
  let b := (lit .here (up y)).conj (edge (up c) .here (up u))
  let Δ := b :: liftHyps .raw Γ
  have r : Deduction Δ b 0 0 := .hyp .here
  have t := (s.lift .raw).weaken b
  rw [Compose.weaken,rSound] at t
  have a : Deduction Δ (either (up u) .here) 64 12 := by
    apply (orR (record (u:=.here) (v:=up u) t
      (r.right.enlarge (by simp only [formulaRank,litRank,edgeRank]; decide) (by decide)))).enlarge
    · simp only [formulaRank,readyRank]; decide
    · decide
  have p : Deduction Δ ((track u y).weakenFree Kind.raw) 64 16 := by
    rw [Compose.weaken,rTrack]
    exact finishTrack (r.left.enlarge (by simp only [formulaRank,litRank,edgeRank]; decide)
      (by decide)) a
  apply (h.exE (b:=b) (q:=track u y) p).enlarge
  · simp only [b,formulaRank,litRank,edgeRank,trackRank]; decide
  · decide

end Merge
end Q5Bounds.Frontend.CodeInduction.Quot
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeQuotMergeFlow

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeQuotMergeMatch
section


/-! # Member matching for certified edges and the two given columns -/
noncomputable section
namespace Q5Bounds.Frontend.CodeInduction.Quot
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Source (Deduction)
open Proof
open Graph
namespace Merge
variable {F : Ctx} {Γ : Assumptions F} {k d : Nat}
variable {c l : C F} {x y u v a b z : R F}

open Compose (rImp rConj rEdge rSound rForth rBack rStep rightRank leftRank atRaw)
open Source.Forcing.Realize.Critical.Local.Owner (opened)

private theorem openSound (x y : R F) (s : Deduction Γ (sound c) 64 1) :
    Deduction Γ (Graph.step c x y) 64 3 := by
  have t := s.allE (b:=(Graph.step (up (up c)) (up .here) .here).forallFreeTop Kind.raw)
    (nm x)
  rw [atRaw,rename_forall,rStep] at t
  have r := t.allE (nm y)
  rw [atRaw,rStep] at r
  apply r.enlarge _ le_rfl
  simp only [formulaRank_all,stepRank]; decide

private theorem bothPacket (h : Deduction Γ (packet c x y) 0 0) :
    Deduction Γ (matchBoth x y) 64 30 := by
  have s : Deduction Γ (sound c) 64 1 := by
    apply h.left.enlarge _ le_rfl
    simp only [formulaRank,soundRank,edgeRank]; decide
  have e : Deduction Γ (edge c x y) 64 1 := by
    apply h.right.enlarge _ le_rfl
    simp only [formulaRank,soundRank,edgeRank]; decide
  have w := (openSound x y s).mp e
  have t := s.lift .raw
  rw [Compose.weaken,rSound] at t
  have f : Deduction Γ (flow x y) 64 26 := by
    let p := lit .here (up x)
    have b : Deduction (p :: liftHyps .raw Γ) (rightMatch (up c) .here (up y)) 64 12 := by
      have a := opened (D:=(lit .here (up x)).imp (rightMatch (up c) .here (up y))) w.left
      apply ((a.weaken p).mp (.hyp .here)).enlarge
      · simp only [formulaRank,forthRank,backRank,litRank,rightRank]; decide
      · decide
    apply (viaForth ((t.weaken p).enlarge le_rfl (by decide)) b).intro.allI.enlarge _ le_rfl
    simp only [p,formulaRank,litRank,trackRank]; decide
  have b : Deduction Γ (flow y x) 64 26 := by
    let p := lit .here (up y)
    have a : Deduction (p :: liftHyps .raw Γ) (leftMatch (up c) (up x) .here) 64 12 := by
      have r := opened (D:=(lit .here (up y)).imp (leftMatch (up c) (up x) .here)) w.right
      apply ((r.weaken p).mp (.hyp .here)).enlarge
      · simp only [formulaRank,forthRank,backRank,litRank,leftRank]; decide
      · decide
    apply (viaBack ((t.weaken p).enlarge le_rfl (by decide)) a).intro.allI.enlarge _ le_rfl
    simp only [p,formulaRank,litRank,trackRank]; decide
  apply (f.andI b).enlarge
  · simp only [formulaRank,flowRank]; decide
  · decide

theorem fromReady (h : Ref Γ (ready x y)) :
    Deduction Γ (matchBoth x y) 64 36 := by
  have d : Deduction Γ ((packet .here (liftC x) (liftC y)).existsFreeTop Kind.cls) 0 0 := .hyp h
  let Δ := packet .here (liftC x) (liftC y) :: liftHyps .cls Γ
  have t : Deduction Δ ((matchBoth x y).weakenFree Kind.cls) 64 30 := by
    rw [Compose.weaken,rBoth]
    exact bothPacket (c:=.here) (.hyp .here)
  apply (d.exE (q:=matchBoth x y) t).enlarge
  · simp only [packetRank,bothRank]; decide
  · decide



private theorem fromMem (h : Deduction Γ (mem u y) 64 6) :
    Deduction Γ (track u y) 64 22 := by
  rw [memOpen] at h
  let Δ := pick u y :: liftHyps .raw Γ
  have h' : Deduction Δ (pick u y) 0 0 := .hyp .here
  unfold pick at h'
  rw [epOpen] at h'
  have a : Deduction Δ (lit .here (up y)) 64 4 := by
    apply h'.left.enlarge
    · simp only [formulaRank,litRank,formulaRank_ex,packetRank]; decide
    · decide
  have b : Deduction Δ (either (up u) .here) 64 12 := by
    have r : Deduction Δ (ready (up u) .here) 64 1 := by
      apply h'.right.enlarge _ le_rfl
      simp only [formulaRank,litRank,formulaRank_ex,packetRank]; decide
    apply (orL r).enlarge
    · simp only [formulaRank,readyRank]; decide
    · decide
  have p : Deduction Δ ((track u y).weakenFree Kind.raw) 64 16 := by
    rw [Compose.weaken,rTrack]; exact Merge.finishTrack a b
  apply (h.exE (b:=pick u y) (q:=track u y) p).enlarge
  · rw [trackRank]
    have := pickRank u y
    omega
  · decide

theorem fromColumn (h : Ref Γ (col x y)) :
    Deduction Γ (flow x y) 64 24 := by
  let p := lit .here (up x)
  have t : Deduction (p :: liftHyps .raw Γ) (mem .here (up y)) 64 6 := by
    have a := opened (D:=p.imp (mem .here (up y))) (Deduction.hyp h)
    apply ((a.weaken p).mp (.hyp .here)).enlarge
    · have := memRank .here (up y)
      simp only [p,litRank,formulaRank]; omega
    · decide
  apply (fromMem t).intro.allI.enlarge _ le_rfl
  simp only [p,litRank,trackRank,formulaRank]; decide

end Merge
end Q5Bounds.Frontend.CodeInduction.Quot
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeQuotMergeMatch
