import Hub.Domain
import Hub.CodeOwnerTransfer
import Hub.ForcingPinnedTest
import Hub.CodeOwnerNames
import Hub.CodeLinkUnary
import Hub.CodeUnionAgreement

-- BEGIN Q5Bounds.Q5.Lower.Frontend.ForcingHeadGraphDomain
section




/-! # Guarded graph values on all literal members of the source level

A raw edge out of a guarded child carries the guard to its target
by one of the essential tests. The raw level and all its child
witnesses use the same key in the initial context. -/
noncomputable section
namespace Q5Bounds.Frontend.Source.Forcing.Realize.Critical.Local.GraphDomain
open Q5Bounds.Q5 Q5Bounds.Q5.Lower GraphKit
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Uniform (inputScope)
open Proof
open RawAccessibleNames (guard)
open private Q5Bounds.Frontend.Sets.rename_exists from Q5Bounds.Frontend.Sets
open private Local.Owner.renameGuard from Hub.CodeOwnerNames

abbrev candidate : Pred inputScope := low.conj eligible
abbrev value : Pred inputScope := (Owner.arc.conj (guard top)).existsFreeTop Kind.raw
abbrev source := candidate :: liftHyps .raw context
abbrev target := Owner.arc :: liftHyps .raw source

private theorem live : Deduction target (guard top) 5961 122 := by
  let lifted := candidate.weakenFree Kind.raw
  have f : Deduction target Owner.first 5961 116 :=
    ((((startEdge.lift .raw).lift .raw).weaken lifted).weaken Owner.arc)
  have e : Deduction target Owner.arc 0 0 := .hyp .here
  have t := (((Owner.guardTransferAt.weaken lifted).weaken Owner.arc).mp e).mp f
  have a : Deduction source candidate 0 0 := .hyp .here
  have b : Deduction target (eligible.weakenFree Kind.raw) 5961 120 := by
    apply ((a.right.lift .raw).weaken Owner.arc).enlarge <;> decide +kernel
  exact across (by decide +kernel) (by decide +kernel) t b

theorem total : Deduction context ((candidate.imp value).forallFreeTop Kind.raw) 5961 142 := by
  have a : Deduction source candidate 0 0 := .hyp .here
  have b : Deduction source imageExists 5961 136 := by
    apply (((Owner.opened totality).weaken candidate).mp a.left).enlarge <;> decide +kernel
  have e : Deduction target Owner.arc 0 0 := .hyp .here
  have c : Deduction source value 5961 140 := by
    apply Owner.replaceBody (D:=Owner.arc) b
    · apply (e.andI live).enlarge <;> decide +kernel
    all_goals decide +kernel
  apply c.intro.allI.enlarge <;> decide +kernel

abbrev opened := description :: liftHyps .raw context
abbrev atChild := RankStep.child inputScope :: liftHyps .raw opened
abbrev holds : Pred (.raw :: inputScope) :=
  ((edge (((key.weakenFree Kind.raw).weakenFree Kind.raw).weakenFree Kind.raw)
      (old top) top).conj (guard top)).existsFreeTop Kind.raw
abbrev covers : Pred inputScope :=
  ((RankStep.child inputScope).imp holds).forallFreeTop Kind.raw
abbrev packet : Pred inputScope := description.conj (eligible.conj covers)

private theorem raw : Deduction opened description 0 0 := .hyp .here

private theorem member : Deduction atChild accepts 100 6 := by
  obtain ⟨d,r,h⟩ := (Owner.opened raw).weaken (RankStep.child inputScope)
  refine ⟨d.forward.mp (.hyp .here),?_,?_⟩
  · rw [Proof.rank,rank_forward,Proof.rank]
    simp only [max_le_iff]
    repeat' apply And.intro
    all_goals first | decide +kernel | exact r.trans (by decide +kernel : _ ≤ 100)
  · rw [height,height_forward,height]
    omega

theorem guarded : Deduction opened eligible 100 33 := by
  apply RankStep.guardI
  apply member.right.intro.allI.enlarge <;> decide +kernel

private theorem shift :
    ((((candidate.imp value).forallFreeTop Kind.raw : Form inputScope).weakenFree Kind.raw) :
      Form (.raw :: inputScope)) = (accepts.imp holds).forallFreeTop Kind.raw := by
  rw [weaken_forall]
  let r : VariableRenaming inputScope (.raw :: inputScope) := VariableRenaming.weaken Kind.raw
  apply congrArg (Formula.forallFreeTop (σ:=language) Kind.raw)
  refine congrArg₂ Formula.imp (congrArg₂ Formula.conj rfl (Local.Owner.renameGuard r)) ?_
  change value.renameFree (VariableRenaming.lift r) = _
  rw [value,Q5Bounds.Frontend.Sets.rename_exists]
  apply congrArg (Formula.existsFreeTop (σ:=language) Kind.raw)
  exact congrArg₂ Formula.conj rfl (Local.Owner.renameGuard (G:=.raw :: inputScope)
    (H:=.raw :: .raw :: inputScope) (VariableRenaming.lift r))

theorem edges : Deduction opened covers 5961 151 := by
  have t := (total.lift .raw).weaken description
  rw [shift] at t
  have q := ((Owner.opened t).weaken (RankStep.child inputScope)).mp member
  apply q.intro.allI.enlarge <;> decide +kernel

theorem domainWithEdges :
    Deduction context (packet.existsFreeTop Kind.raw) 5961 161 := by
  have h : Deduction opened packet 5961 154 := by
    apply (raw.andI (guarded.andI edges)).enlarge <;> decide +kernel
  obtain ⟨x,kx,hx⟩ := domain
  obtain ⟨y,ky,hy⟩ := h
  refine ⟨x.exE y.exIHere,?_,?_⟩
  · erw [rank_exE,rank_exIHere]
    simp only [max_le_iff]
    repeat' apply And.intro
    all_goals first | assumption | decide +kernel
  · erw [height_exE,height_exIHere]
    omega

end Q5Bounds.Frontend.Source.Forcing.Realize.Critical.Local.GraphDomain
end
end
-- END Q5Bounds.Q5.Lower.Frontend.ForcingHeadGraphDomain

-- BEGIN Q5Bounds.Q5.Lower.Frontend.ForcingHeadGraph
section





/-! # The remaining raw proof of the graph premise

The domain packet supplies a guarded raw owner A whose literal children
are precisely the guarded names below the right cutoff r. Each has a
guarded target under the common class key G. The following steps still
need priced deductions in the scope of that packet.

1. For raw x and w form the relation
   C(x,w) := ∃ y, edge G x y ∧ guard y ∧ guard w ∧ ordered(x,y,w).
   Here ordered is the ambient quotient formula. The child guard and
   the packet's edge give the inputs to three uses of Pairing. This
   supplies a witness w for each literal x in A.
2. Use the outer test with argument A, unary descriptor
   ∃ x, member x A ∧ C(x,w), and binary relation C. The binary
   class needs to encode the raw key as a parameter. Ordinary
   Collection for a pure membership formula does not supply it.
   For each child x the order tests put x below the new owner E.
   Collection gives a small w satisfying C, and the descriptor puts w
   in E. Conversely every literal w in E satisfies the descriptor.
   Consequently E is guarded.
3. Use quotient equality and membership transfer on actual edges,
   together with pair injectivity and uniqueness, to show that E
   represents the partial map on the quotient of A. An arbitrary
   representative of a point of A need not itself be below r.
   First open its literal witness, then transport along equality.
   Functionality, downward closure and the registered clause laws
   must all use this same E.
4. Follow Ground.common_sentence with E. The fixed hierarchy and
   Critical.stageGaps still need bounded proofs, including the
   dependent choice argument of Critical.dependentChoice. Assemble
   the eight witnesses of the graph sentence in the one scope.
   The semantic theorem Critical.gives has no height estimate here.

The final step below eliminates A and enters the closed result in the
decoder background. It reserves four levels for elimination and ten
for the existing setup translation. -/
noncomputable section
namespace Q5Bounds.Frontend.Source.Forcing.Realize.Critical.Local.GraphDomain
open Q5Bounds.Q5 Q5Bounds.Q5.Lower GraphKit
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Uniform (inputScope)
open Proof
open RawAccessibleNames (guard)
open SetProof (Background closedAtInput)
open SetProof.Prepared.Bearing (matrix)
open private SetProof.Prepared.Bearing.matrixDepth
  from Hub.ForcingPinnedTest
open CodeInduction.ForcedFinish.Link.Accept.Natural (ambientCost)

abbrev scope := packet :: liftHyps .raw context

private theorem size : depth Critical.graph ≤ 704 := by
  change depth (VonNeumannArithmetic.ex (VonNeumannArithmetic.ex
    (VonNeumannArithmetic.ex (VonNeumannArithmetic.ex (VonNeumannArithmetic.ex
      (VonNeumannArithmetic.ex (VonNeumannArithmetic.ex
        (VonNeumannArithmetic.ex matrix)))))))) ≤ 704
  simp only [depth_ex]
  have h := SetProof.Prepared.Bearing.matrixDepth
  omega

/-- The remaining obligation in the raw context, with one domain
witness already selected and all its literal edges available. -/
def remaining : Prop :=
  Deduction scope (ambient Critical.graph Fin.elim0) (2^256) (2^254-14)

theorem inContext (proof : remaining) :
    Deduction context (ambient Critical.graph Fin.elim0) (2^256) (2^254-10) := by
  let goal : Form inputScope := ambient Critical.graph Fin.elim0
  have shift : goal.weakenFree Kind.raw = ambient Critical.graph Fin.elim0 := by
    rw [show goal = ambient Critical.graph Fin.elim0 from rfl,
      CodeInduction.ForcedFinish.Link.Accept.Natural.shift]
    exact congrArg (ambient Critical.graph) (funext fun i => i.elim0)
  have q : Deduction scope (goal.weakenFree Kind.raw) (2^256) (2^254-14) := by
    rw [shift]
    exact proof
  have low : formulaRank packet ≤ 100 := by decide +kernel
  have bound : formulaRank goal ≤ 18 + 4*704 :=
    (ambientCost Critical.graph Fin.elim0).trans
      (Nat.add_le_add_left (Nat.mul_le_mul_left 4 size) _)
  apply (domainWithEdges.exE (q:=goal) q).enlarge
  · omega
  · decide

theorem addGraph {Ω : List (HF.Formula 1)} (b : Background Ω) (proof : remaining) :
    Background (closedAtInput Critical.graph :: Ω) :=
  b.consClosed (Vacant.closedAtSetup (inContext proof)) le_rfl (by decide)

end Q5Bounds.Frontend.Source.Forcing.Realize.Critical.Local.GraphDomain
end
end
-- END Q5Bounds.Q5.Lower.Frontend.ForcingHeadGraph

-- BEGIN Q5Bounds.Q5.Lower.Frontend.ForcingGraphCollectBase
section



/-! # The predicate used to collect the raw edges of the common key

The key g is a class variable. Only the ordered pair test is interpreted
in the hereditary quotient. The variable x is a literal child of the
chosen domain, and p is a possible literal child of the new owner. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect
open Q5Bounds.Q5 Q5Bounds.Q5.Lower
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Source (Deduction)
open Source.Forcing.Realize.Critical
open CodeInduction CodeInduction.Quot
open RawAccessibleNames (guard)
open Proof
open RawUnion (Idx lower)
open Graph (C up edgeRank litRank)
open Compose (atRaw rConj rIff rImp)
open Merge (liftC)
open GraphKit (ambient depth)
open ForcedFinish.Link.Accept.Natural (ambientCost)
open VonNeumannArithmetic (ordered)
open SetArithmetic (three)
variable {F : Ctx} {Γ : Assumptions F} {G : Ctx} {k d : Nat}
  {x y p a b : Idx F} {g c l : C F}
open private Q5Bounds.Frontend.Sets.rename_exists from Q5Bounds.Frontend.Sets
open private fwd raiseRef from Hub.CodeCoordBase

def orderedAt (x y p : Idx F) : Form F :=
  ambient (ordered 0 1 2) (three (nm x) (nm y) (nm p))

def rowAt (g : C F) (x y p : Idx F) : Form F :=
  (ScopeCalculus.edge (.fvar g) (nm x) (nm y)).conj
    ((guard (nm y)).conj ((guard (nm p)).conj (orderedAt x y p)))

def candidate (g : C F) (x p : Idx F) : Form F :=
  (rowAt (up g) (up x) .here (up p)).existsFreeTop Kind.raw

def selectPair (g : C F) (a p : Idx F) : Form F :=
  ((lit .here (up a)).conj (candidate (up g) .here (up p))).existsFreeTop Kind.raw

theorem rOrderedAt (ρ : VariableRenaming F G) (x y p : Idx F) :
    (orderedAt x y p).renameFree ρ = orderedAt (ρ x) (ρ y) (ρ p) := by
  refine Eq.trans (Formula.substituteMapped_of_renaming ρ (orderedAt x y p)).symm ?_
  change inst (ambient (ordered 0 1 2) (three (nm x) (nm y) (nm p)))
    (VariableSubstitution.of_renaming ρ) = _
  rw [Local.substAmbient]
  exact congrArg (ambient (ordered 0 1 2)) (funext
    (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl fun i => i.elim0))))

theorem rRowAt (ρ : VariableRenaming F G) (g : C F) (x y p : Idx F) :
    (rowAt g x y p).renameFree ρ = rowAt (ρ g) (ρ x) (ρ y) (ρ p) :=
  congrArg₂ Formula.conj rfl
    (congrArg₂ Formula.conj rfl (congrArg₂ Formula.conj rfl (rOrderedAt ρ x y p)))

theorem rCandidate (ρ : VariableRenaming F G) (g : C F) (x p : Idx F) :
    (candidate g x p).renameFree ρ = candidate (ρ g) (ρ x) (ρ p) := by
  rw [candidate,Q5Bounds.Frontend.Sets.rename_exists,rRowAt]
  rfl

theorem rSelect (ρ : VariableRenaming F G) (g : C F) (a p : Idx F) :
    (selectPair g a p).renameFree ρ = selectPair (ρ g) (ρ a) (ρ p) := by
  rw [selectPair,Q5Bounds.Frontend.Sets.rename_exists,rConj,rCandidate]
  rfl

theorem orderedRank (x y p : Idx F) : formulaRank (orderedAt x y p) ≤ 150 :=
  (ambientCost (ordered 0 1 2) _).trans (by decide +kernel)

theorem rowRank (g : C F) (x y p : Idx F) : formulaRank (rowAt g x y p) ≤ 150 := by
  rw [rowAt,formulaRank,formulaRank,formulaRank]
  exact max_le (of_decide_eq_true rfl) (max_le (of_decide_eq_true rfl)
    (max_le (of_decide_eq_true rfl) (orderedRank ..)))

theorem candidateRank (g : C F) (x p : Idx F) : formulaRank (candidate g x p) ≤ 150 := by
  rw [candidate,formulaRank_ex]
  exact max_le (by decide) (rowRank ..)

theorem selectRank (g : C F) (a p : Idx F) : formulaRank (selectPair g a p) ≤ 150 := by
  rw [selectPair,formulaRank_ex,formulaRank]
  exact max_le (by decide) (max_le (of_decide_eq_true rfl) (candidateRank ..))

end Q5Bounds.Frontend.SetProof.GraphCollect
end
end
-- END Q5Bounds.Q5.Lower.Frontend.ForcingGraphCollectBase

-- BEGIN Q5Bounds.Q5.Lower.Frontend.ForcingGraphCollectUnary
section


/-! # The unary descriptor excludes extraneous edges and guards the owner -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect
open Q5Bounds.Q5 Q5Bounds.Q5.Lower
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Source (Deduction)
open Source.Forcing.Realize.Critical
open CodeInduction CodeInduction.Quot
open RawAccessibleNames (guard)
open Proof
open RawUnion (Idx lower)
open Graph (C up edgeRank litRank)
open Compose (atRaw rConj rIff rImp)
open Merge (liftC)
open GraphKit (ambient depth)
open ForcedFinish.Link.Accept.Natural (ambientCost)
open VonNeumannArithmetic (ordered)
open SetArithmetic (three)
variable {F : Ctx} {Γ : Assumptions F} {G : Ctx} {k d : Nat}
  {x y p a b : Idx F} {g c l : C F}
open private Q5Bounds.Frontend.Sets.rename_exists from Q5Bounds.Frontend.Sets
open private fwd raiseRef from Hub.CodeCoordBase

open RawCollect (packet raisePacket memberAt lowerRank guardRank)

def marks (g : C F) (a : Idx F) (l : C F) : Form F :=
  ((belongs top (.fvar (up l))).iff
    (selectPair (up g) (up a) .here)).forallFreeTop Kind.raw

def safe (g : C F) (a b : Idx F) : Form F :=
  ((lit .here (up b)).imp (selectPair (up g) (up a) .here)).forallFreeTop Kind.raw

theorem rMarks (ρ : VariableRenaming F G) (g : C F) (a : Idx F) (l : C F) :
    (marks g a l).renameFree ρ = marks (ρ g) (ρ a) (ρ l) := by
  rw [marks,rename_forall,rIff,rSelect]
  rfl

theorem rSafe (ρ : VariableRenaming F G) (g : C F) (a b : Idx F) :
    (safe g a b).renameFree ρ = safe (ρ g) (ρ a) (ρ b) := by
  rw [safe,rename_forall,rImp,rSelect]
  rfl

theorem safeRank (g : C F) (a b : Idx F) : formulaRank (safe g a b) ≤ 160 := by
  rw [safe,formulaRank_all,formulaRank,litRank]
  have r := selectRank (up g) (up a) .here
  omega

theorem marksAtClass (g : C F) (a : Idx F) :
    classLaw (selectPair (up g) (up a) .here) = marks (liftC g) (liftC a) .here := by
  unfold classLaw marks
  apply congrArg (Formula.forallFreeTop (σ := language) Kind.raw)
  refine congrArg₂ Formula.iff rfl ?_
  rw [underParam,rSelect]
  rfl

def raiseMarks (h : Ref Γ (marks g a l)) :
    Ref (liftHyps .raw Γ) (marks (up g) (up a) (up l)) := by
  have t := raiseRef h
  rw [Compose.weaken,rMarks] at t
  exact t

theorem getMark (h : Ref Γ (marks g a l)) (p : Idx F) :
    Deduction Γ ((belongs (nm p) (.fvar l)).iff (selectPair g a p)) 512 1 := by
  have t := Deduction.hyp h
  unfold marks at t
  have j := t.allE (nm p)
  rw [atRaw,rIff,rSelect] at j
  apply j.enlarge _ le_rfl
  have r := selectRank (up g) (up a) .here
  simp only [formulaRank,rank_belongs]
  omega

theorem readMark (h : Ref Γ (packet a l c b)) (i : Ref Γ (marks g a l))
    (m : Ref Γ (lit p b)) : Deduction Γ (selectPair g a p) 512 8 := by
  have t := (fwd (getMark i p)).mp ((fwd (memberAt h p)).mp (Deduction.hyp m)).right
  apply t.enlarge _ (by decide)
  refine max_le (of_decide_eq_true rfl) (max_le le_rfl ?_)
  simp only [formulaRank,rank_belongs]
  have r := selectRank g a p
  omega

theorem safeAt (h : Ref Γ (packet a l c b)) (i : Ref Γ (marks g a l)) :
    Deduction Γ (safe g a b) 512 10 := by
  let m := lit .here (up b)
  have t := readMark (.there (q:=m) (raisePacket h)) (.there (raiseMarks i)) (p:=.here) .here
  apply t.intro.allI.enlarge _ le_rfl
  simp only [m,formulaRank,litRank]
  have r := selectRank (up g) (up a) .here
  omega

theorem holdMark (m : Ref Γ (lit x a)) (r : Deduction Γ (candidate g x p) 512 17) :
    Deduction Γ (selectPair g a p) 512 20 := by
  let body := (lit .here (up a)).conj (candidate (up g) .here (up p))
  have m' : Deduction Γ (body.instantiateFreeTop (nm x)) 512 19 := by
    rw [atRaw,rConj,rCandidate]
    apply ((Deduction.hyp m).andI r).enlarge _ (by decide)
    have t := candidateRank g x p
    simp only [formulaRank,litRank]
    omega
  obtain ⟨t,tr,th⟩ := m'
  refine ⟨.exI body (nm x) t,?_,?_⟩
  · erw [rank_exI]
    have s := candidateRank (up g) .here (up p)
    simp only [body,formulaRank,sortRank,litRank]
    omega
  · erw [height_exI]; omega

theorem putLow (h : Ref Γ (packet a l c b)) (i : Ref Γ (marks g a l))
    (r : Deduction Γ (lower p b) 100 1) (s : Deduction Γ (selectPair g a p) 512 20) :
    Deduction Γ (lit p b) 512 26 := by
  have u : Deduction Γ (belongs (nm p) (.fvar l)) 512 21 := by
    apply ((getMark i p).backward.mp s).enlarge _ le_rfl
    have t := selectRank g a p
    simp only [formulaRank,rank_belongs]
    omega
  apply ((memberAt h p).backward.mp (r.andI u)).enlarge _ (by decide)
  exact of_decide_eq_true rfl

private theorem candidateGuard (h : Deduction Γ (candidate g x p) 512 1) :
    Deduction Γ (guard (nm p)) 512 8 := by
  let q := rowAt (up g) (up x) .here (up p)
  have w : Deduction (q :: liftHyps .raw Γ) q 0 0 := .hyp .here
  have s : Deduction (q :: liftHyps .raw Γ) ((guard (nm p)).weakenFree Kind.raw) 512 3 := by
    unfold q rowAt at w
    apply w.right.right.left.enlarge _ le_rfl
    have a := orderedRank (up x) .here (up p)
    have b : formulaRank (ScopeCalculus.edge (.fvar (up g)) (nm (up x)) (nm .here)) = 0 := rfl
    simp only [formulaRank,guardRank,b]
    omega
  unfold candidate at h
  apply (h.exE (q:=guard (nm p)) s).enlarge _ (by decide)
  have a := rowRank (up g) (up x) .here (up p)
  rw [guardRank]
  omega

theorem markGuard (h : Deduction Γ (selectPair g a p) 512 8) :
    Deduction Γ (guard (nm p)) 512 12 := by
  let q := (lit .here (up a)).conj (candidate (up g) .here (up p))
  have w : Deduction (q :: liftHyps .raw Γ) q 0 0 := .hyp .here
  have r := candidateRank (up g) .here (up p)
  have s := candidateGuard (g:=up g) (x:=.here) (p:=up p)
    (w.right.enlarge (by simp only [formulaRank,litRank]; omega) le_rfl)
  unfold selectPair at h
  apply (h.exE (q:=guard (nm p)) s).enlarge _ le_rfl
  simp only [formulaRank,litRank,guardRank]
  omega

theorem guardOwner {Ξ : Assumptions (.raw :: F)} {a : Idx (.raw :: F)} {l c g : C (.raw :: F)}
    (h : Ref Ξ (packet a l c .here)) (i : Ref Ξ (marks g a l)) :
    Deduction Ξ (guard top) 512 36 := by
  let m := lit .here (up (.here : Idx (.raw :: F)))
  have u := markGuard (readMark (.there (q:=m) (raisePacket h))
    (.there (raiseMarks i)) (p:=.here) .here)
  have v : Deduction Ξ (Local.RankStep.guardedChildren F) 512 14 := by
    apply u.intro.allI.enlarge _ le_rfl
    simp only [m,formulaRank,litRank,guardRank]
    decide
  have d : Deduction (Local.RankStep.guardedChildren F :: Ξ) (guard top) 100 33 :=
    Local.RankStep.guardI ((Deduction.hyp .here).enlarge (by decide) (by decide))
  apply (v.cut d).enlarge _ (by decide)
  exact of_decide_eq_true rfl

end Q5Bounds.Frontend.SetProof.GraphCollect
end
end
-- END Q5Bounds.Q5.Lower.Frontend.ForcingGraphCollectUnary

-- BEGIN Q5Bounds.Q5.Lower.Frontend.ForcingGraphRelation
section


/-! # Coding a binary relation with a free class parameter

At z impose the candidate test on every decoding of z as a raw
ordered pair. For the forward implication open the pair witnessing
the edge, specialize the class law to its code and then choose its
two coordinates in the universal test. The reverse implication will
use uniqueness of raw coordinates. The class parameter stays free
throughout, including under the two new raw binders.

The candidate has rank at most 150. Two universal binders and the
coordinate implication fit rank 384, so the same rank and height
allowances as for the literal collection argument suffice. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect
open Q5Bounds.Q5.Lower
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Source (Deduction)
open Source.Forcing.Realize.Critical
open CodeInduction CodeInduction.Quot
open Proof
open RawUnion (Idx)
open Graph (C up coded edgeRank codedRank)
open Compose (atRaw rCoord rIff)
open Merge (liftC)
variable {F : Ctx} {Γ : Assumptions F} {G : Ctx} {d : Nat}
  {x y z a b u v : Idx F} {g c : C F}

open private fwd raiseRef from Hub.CodeCoordBase

def readCode (g : C F) (z x y : Idx F) : Form F :=
  (coord (nm x) (nm y) (nm z)).imp (candidate g x y)

def row (g : C F) (z x : Idx F) : Form F :=
  (readCode (up g) (up z) (up x) .here).forallFreeTop Kind.raw

def block (g : C F) (z : Idx F) : Form F :=
  (row (up g) (up z) .here).forallFreeTop Kind.raw

abbrev predicate (g : C F) := block (up g) .here

def law (g c : C F) : Form F :=
  ((belongs top (.fvar (up c))).iff (predicate g)).forallFreeTop Kind.raw

theorem codeRank (g : C F) (z x y : Idx F) :
    formulaRank (readCode g z x y) ≤ 380 := by
  have h := candidateRank g x y
  rw [readCode,formulaRank,rank_coord]; omega

theorem codeRowRank (g : C F) (z x : Idx F) :
    formulaRank (row g z x) ≤ 382 := by
  rw [row,formulaRank_all]
  exact Nat.add_le_add_right (codeRank ..) 2

theorem blockRank (g : C F) (z : Idx F) :
    formulaRank (block g z) ≤ 384 := by
  rw [block,formulaRank_all]
  exact Nat.add_le_add_right (codeRowRank ..) 2

theorem rCode (ρ : VariableRenaming F G) (g : C F)
    (z x y : Idx F) : (readCode g z x y).renameFree ρ =
      readCode (ρ g) (ρ z) (ρ x) (ρ y) :=
  congrArg₂ Formula.imp (rCoord ρ x y z) (rCandidate ρ g x y)

theorem rRow (ρ : VariableRenaming F G) (g : C F)
    (z x : Idx F) : (row g z x).renameFree ρ = row (ρ g) (ρ z) (ρ x) := by
  rw [row,rename_forall,rCode]
  rfl

theorem rBlock (ρ : VariableRenaming F G) (g : C F)
    (z : Idx F) : (block g z).renameFree ρ = block (ρ g) (ρ z) := by
  rw [block,rename_forall,rRow]
  rfl

theorem rLaw (ρ : VariableRenaming F G) (g c : C F) : (law g c).renameFree ρ = law (ρ g) (ρ c) := by
  simp only [law,rename_forall,rIff,predicate,rBlock]
  rfl

theorem lawAtClass (g : C F) :
    classLaw (predicate g) = law (liftC g) .here := by
  unfold classLaw law
  apply congrArg (Formula.forallFreeTop (σ := language) Kind.raw)
  refine congrArg₂ Formula.iff rfl ?_
  rw [underParam,predicate,rBlock]
  rfl

def raise (h : Ref Γ (law g c)) :
    Ref (liftHyps .raw Γ) (law (up g) (up c)) := by
  have t := raiseRef h
  rw [Compose.weaken,rLaw] at t
  exact t

theorem readLaw (h : Ref Γ (law g c)) (q : Form (.raw :: F)) :
    Deduction (q :: liftHyps .raw Γ)
      ((belongs top (.fvar (up c))).iff (predicate g)) 512 1 := by
  have a : Deduction (q :: liftHyps .raw Γ) (law (up g) (up c)) 0 0 :=
    .hyp (.there (raise h))
  unfold law at a
  have t := a.allE (nm .here)
  rw [atRaw,rIff,predicate,rBlock] at t
  apply t.enlarge _ le_rfl
  simp only [formulaRank,rank_belongs]
  have a := blockRank (up (up g)) .here
  omega

private theorem useBlock (u v : Idx F)
    (h : Deduction Γ (block g z) 512 4) : Deduction Γ (readCode g z u v) 512 6 := by
  have t : Deduction Γ (row g z u) 512 5 := by
    unfold block at h
    have w := h.allE (nm u)
    rw [atRaw,rRow] at w
    apply w.enlarge _ le_rfl
    exact max_le le_rfl ((Nat.add_le_add_right (codeRowRank ..) 3).trans (by decide))
  unfold row at t
  have w := t.allE (nm v)
  rw [atRaw,rCode] at w
  apply w.enlarge _ le_rfl
  exact max_le le_rfl ((Nat.add_le_add_right (codeRank ..) 3).trans (by decide))

theorem collapse (h : Ref Γ (law g c)) (u v : Idx F) :
    Deduction Γ ((Graph.edge c u v).imp (candidate g u v)) 512 16 := by
  let Δ := Graph.edge c u v :: Γ
  let Θ := coded c u v :: liftHyps .raw Δ
  have d : Deduction Δ ((coded c u v).existsFreeTop Kind.raw) 0 0 := .hyp .here
  have w : Deduction Θ (coded c u v) 0 0 := .hyp .here
  unfold coded at w
  have b : Deduction Θ (predicate g) 512 4 := by
    apply ((fwd (readLaw (.there (q := Graph.edge c u v) h) (coded c u v))).mp w.right).enlarge
    · have r : formulaRank (predicate g) ≤ 384 := blockRank _ _
      simp only [formulaRank,rank_coord,rank_belongs]; omega
    · decide
  have a := (useBlock (up u) (up v) b).mp w.left
  have s : Deduction Θ ((candidate g u v).weakenFree Kind.raw) 512 7 := by
    rw [Compose.weaken,rCandidate]
    apply a.enlarge _ le_rfl
    simp only [formulaRank,rank_coord,rank_belongs]; decide
  apply (d.exE (q:=candidate g u v) s).intro.enlarge
  · have t := candidateRank g u v
    simp only [formulaRank,codedRank,edgeRank]; omega
  · decide

open private RawCollect.classify from Hub.CodeUnionAgreement

/-- Introduce the relation class while retaining the original parameter. -/
theorem withRelation {Q : Form F} (g : C F)
    (small : F.length ≤ 20) (short : Γ.length ≤ 20) (w : 100 ≤ d)
    (qr : formulaRank Q ≤ 384)
    (body : Deduction (law (liftC g) .here :: liftHyps .cls Γ)
      (Q.weakenFree Kind.cls) 6000 d) : Deduction Γ Q 6000 (d+4) := by
  refine RawCollect.classify (A:=predicate g) small short w qr (blockRank ..) ?_
  rw [lawAtClass]
  exact body

end Q5Bounds.Frontend.SetProof.GraphCollect
end
end
-- END Q5Bounds.Q5.Lower.Frontend.ForcingGraphRelation

-- BEGIN Q5Bounds.Q5.Lower.Frontend.ForcingGraphRelationEncode
section


/-! # Installing a candidate as an edge of the relation class

Pair the candidate coordinates and compare any other decomposition
of that pair with the given coordinates. Equality substitution in the
two raw places transports the candidate while fixing the class key.
The defining class law then gives membership of the code. This proves
the converse of collapse and carries the existential witness through
to the choice premise of literal Collection. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect
open Q5Bounds.Q5.Lower
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Source (Deduction)
open Source.Forcing.Realize.Critical
open CodeInduction CodeInduction.Quot
open Proof
open RawUnion (Idx)
open Graph (C up coded edgeRank codedRank)
open Compose (atRaw rCoord rIff)
open Merge (liftC)
variable {F : Ctx} {Γ : Assumptions F} {G : Ctx} {d : Nat}
  {x y z a b u v : Idx F} {g c : C F}

open Graph (codeAt codeFor uniqueAt)
open Merge (pairs)
open private RawCollect.subst from Hub.CodeUnionAgreement
open private Q5Bounds.Frontend.Sets.rename_exists from Q5Bounds.Frontend.Sets

private theorem transport (h : Deduction Γ (candidate g a b) 512 8)
    (ha : Deduction Γ (Diagonal.same a u) 1100 1040)
    (hb : Deduction Γ (Diagonal.same b v) 1100 1040) :
    Deduction Γ (candidate g u v) 1100 1050 := by
  let q := candidate (up g) .here (up b)
  have premise : Deduction Γ (q.instantiateFreeTop (nm a)) 1100 8 := by
    rw [atRaw,rCandidate]; exact h.enlarge (by decide) le_rfl
  have t := RawCollect.subst (q:=q) ha premise ((candidateRank ..).trans (by decide))
  rw [atRaw,rCandidate] at t
  let r := candidate (up g) (up u) .here
  have s : Deduction Γ (r.instantiateFreeTop (nm b)) 1100 1042 := by
    rw [atRaw,rCandidate]; exact t
  have k := RawCollect.subst (q:=r) hb s ((candidateRank ..).trans (by decide))
  rw [atRaw,rCandidate] at k
  exact k.enlarge le_rfl (by decide)

private theorem unique (u v : Idx F)
    (w : Deduction Γ (coord (nm a) (nm b) (nm z)) 16 6)
    (h : Deduction Γ (candidate g a b) 512 7) :
    Deduction Γ (readCode g z u v) 1100 1051 := by
  let q := coord (nm u) (nm v) (nm z)
  let Δ := q :: Γ
  have i : Deduction Δ q 0 0 := .hyp .here
  have d := (uniqueAt (Γ:=Δ) a b u v z |>.mp (w.weaken _)).mp i
  have l : Deduction Δ (Diagonal.same a u) 1100 1040 := by
    apply d.left.enlarge <;> exact of_decide_eq_true rfl
  have r : Deduction Δ (Diagonal.same b v) 1100 1040 := by
    apply d.right.enlarge <;> exact of_decide_eq_true rfl
  apply (transport (h.weaken _) l r).intro.enlarge _ le_rfl
  exact max_le le_rfl ((codeRank ..).trans (by decide))

private theorem build (w : Deduction Γ (coord (nm a) (nm b) (nm z)) 0 0)
    (h : Deduction Γ (candidate g a b) 512 4) :
    Deduction Γ (block g z) 1100 1053 := by
  let Δ := liftHyps .raw (liftHyps .raw Γ)
  have t : Deduction Δ (coord (nm (up (up a))) (nm (up (up b))) (nm (up (up z)))) 0 2 :=
    (w.lift .raw).lift .raw
  have l : Deduction Δ (candidate (up (up g)) (up (up a)) (up (up b))) 512 6 := by
    have w := (h.lift .raw).lift .raw
    simp only [Compose.weaken,rCandidate] at w
    exact w
  have r := unique (up .here) .here (t.enlarge (by decide) (by decide))
    (l.enlarge le_rfl (by decide))
  apply r.allI.allI.enlarge _ le_rfl
  rw [formulaRank_all]
  have h := codeRank (up (up g)) (up (up z)) (up .here) .here
  omega

private theorem onCode (h : Ref Γ (law g c))
    (r : Ref Γ (candidate g a b)) :
    Deduction (coord (nm (up a)) (nm (up b)) top :: liftHyps .raw Γ)
      ((Graph.edge c a b).weakenFree Kind.raw) 1200 1064 := by
  let q := coord (nm (up a)) (nm (up b)) top
  let Δ := q :: liftHyps .raw Γ
  have w : Deduction Δ q 0 0 := .hyp .here
  have l : Deduction Δ (candidate (up g) (up a) (up b)) 512 4 := by
    have t := (Deduction.hyp r).lift .raw
    rw [Compose.weaken,rCandidate] at t
    exact (t.weaken q).enlarge (by decide) (by decide)
  have e := build w l
  have t : Deduction Δ (coded c a b) 1200 1060 := by
    apply (w.andI ((readLaw h q).backward.mp e)).enlarge
    · have j : formulaRank (predicate g) ≤ 384 := blockRank _ _
      simp only [q,formulaRank,rank_belongs,rank_coord]; omega
    · decide
  obtain ⟨proof,gr,gh⟩ := t
  refine ⟨proof.exIHere,?_,?_⟩
  · erw [rank_exIHere,codedRank]; exact max_le gr (by decide)
  · erw [height_exIHere]; omega

theorem install (h : Ref Γ (law g c)) (w : pairs Γ 155)
    (r : Ref Γ (candidate g a b)) :
    Deduction Γ (Graph.edge c a b) 6000 1600 := by
  have q := codeAt a b (pairAll_cost (w.enlarge le_rfl (by decide)))
  unfold codeFor at q
  apply (q.exE (q:=Graph.edge c a b) (onCode h r)).enlarge
  · simp only [edgeRank,rank_coord]; decide
  · decide

open private iffIntro from Hub.CodeCoordBase

theorem edgeIff (h : Ref Γ (law g c)) (w : pairs Γ 154) (x y : Idx F) :
    Deduction Γ ((Graph.edge c x y).iff (candidate g x y)) 6000 1602 := by
  let q := candidate g x y
  have back := install (.there (q:=q) h) (w.weaken q)
    (show Ref (q :: Γ) (candidate g x y) from .here)
  apply (iffIntro (collapse h x y) back.intro).enlarge _ le_rfl
  have b := candidateRank g x y
  simp only [q,formulaRank,edgeRank]
  omega

def found (g : C F) (x : Idx F) : Form F :=
  (candidate (up g) (up x) .here).existsFreeTop Kind.raw

theorem foundRank (g : C F) (x : Idx F) :
    formulaRank (found g x) ≤ 378 := by
  rw [found,formulaRank_ex]
  exact max_le (by decide) ((candidateRank ..).trans (by decide))

theorem rFound (ρ : VariableRenaming F G) (g : C F) (x : Idx F) :
    (found g x).renameFree ρ = found (ρ g) (ρ x) := by
  rw [found,Q5Bounds.Frontend.Sets.rename_exists,rCandidate]
  rfl

theorem someEdge (h : Ref Γ (law g c)) (w : pairs Γ 153)
    (r : Deduction Γ (found g x) 0 0) :
    Deduction Γ (RawCollect.choice c x) 6000 1605 := by
  let l := candidate (up g) (up x) .here
  let Δ := l :: liftHyps .raw Γ
  have i : Ref Δ (law (up g) (up c)) := .there (raise h)
  have t := install i ((Merge.liftPairs .raw w).weaken l)
    (show Ref Δ (candidate (up g) (up x) .here) from .here)
  obtain ⟨u,ur,uh⟩ := t
  have s : Deduction Δ ((RawCollect.choice c x).weakenFree Kind.raw) 6000 1601 := by
    refine ⟨u.exIHere,?_,?_⟩
    · erw [rank_exIHere,edgeRank]; exact max_le ur (by decide)
    · erw [height_exIHere]; omega
  unfold found at r
  apply (r.exE (q:=RawCollect.choice c x) s).enlarge _ le_rfl
  have t := candidateRank (up g) (up x) .here
  simp only [RawCollect.choice,formulaRank_ex,edgeRank,sortRank]; omega

end Q5Bounds.Frontend.SetProof.GraphCollect
end
end
-- END Q5Bounds.Q5.Lower.Frontend.ForcingGraphRelationEncode

-- BEGIN Q5Bounds.Q5.Lower.Frontend.ForcingGraphCollectBoth
section



/-! # From a candidate edge to one inside the collected owner

The registration uses the same key for the unary test and the binary
test. Thus the small candidate promised by collection passes the
owner's descriptor with its original source as witness. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect
open Q5Bounds.Q5 Q5Bounds.Q5.Lower
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Source (Deduction)
open Source.Forcing.Realize.Critical
open CodeInduction CodeInduction.Quot
open RawAccessibleNames (guard)
open Proof
open RawUnion (Idx lower)
open Graph (C up edgeRank litRank)
open Compose (atRaw rConj rIff rImp)
open Merge (liftC)
open GraphKit (ambient depth)
open ForcedFinish.Link.Accept.Natural (ambientCost)
open VonNeumannArithmetic (ordered)
open SetArithmetic (three)
variable {F : Ctx} {Γ : Assumptions F} {G : Ctx} {k d : Nat}
  {x y p a b : Idx F} {g c l : C F}
open private Q5Bounds.Frontend.Sets.rename_exists from Q5Bounds.Frontend.Sets
open private fwd raiseRef from Hub.CodeCoordBase

open RawCollect (packet raisePacket lowerRank guardRank low sequentAt choice)
open private RawCollect.belowAt from Hub.CodeUnionAgreement

def inside (g : C F) (x b : Idx F) : Form F :=
  ((lit .here (up b)).conj (candidate (up g) (up x) .here)).existsFreeTop Kind.raw

def complete (g : C F) (a b : Idx F) : Form F :=
  ((lit .here (up a)).imp ((found (up g) .here).imp
    (inside (up g) .here (up b)))).forallFreeTop Kind.raw

theorem insideRank (g : C F) (x b : Idx F) : formulaRank (inside g x b) ≤ 150 := by
  rw [inside,formulaRank_ex,formulaRank]
  exact max_le (by decide) (max_le (Nat.zero_le _) (candidateRank ..))

theorem completeRank (g : C F) (a b : Idx F) : formulaRank (complete g a b) ≤ 384 := by
  have u := foundRank (up g) .here
  have v := insideRank (up g) .here (up b)
  simp only [complete,formulaRank_all,formulaRank,litRank]
  omega

theorem rInside (ρ : VariableRenaming F G) (g : C F) (x b : Idx F) :
    (inside g x b).renameFree ρ = inside (ρ g) (ρ x) (ρ b) := by
  rw [inside,Q5Bounds.Frontend.Sets.rename_exists,rConj,rCandidate]
  rfl

theorem rComplete (ρ : VariableRenaming F G) (g : C F) (a b : Idx F) :
    (complete g a b).renameFree ρ = complete (ρ g) (ρ a) (ρ b) := by
  simp only [complete,rename_forall,rImp,rFound,rInside]
  rfl

private theorem smallEdge (f : Ref Γ (packet a l c b))
    (h : Ref Γ (law g c)) (o : RawUnion.OrderTests Γ 130) (w : Merge.pairs Γ 153)
    (m : Ref Γ (lit x a)) (r : Ref Γ (found g x)) :
    Deduction Γ (low c x b) 6000 1607 := by
  have y := (RawCollect.belowAt f o m).andI (someEdge h w (Deduction.hyp r))
  apply ((sequentAt f x).mp y).enlarge _ (by decide)
  simp only [formulaRank,choice,formulaRank_ex,edgeRank]
  exact of_decide_eq_true rfl

theorem finishLow (f : Ref Γ (packet a l c b)) (m : Ref Γ (lit x a))
    (i : Ref Γ (marks g a l)) (h : Ref Γ (law g c))
    (r : Deduction Γ (low c x b) 6000 1607) :
    Deduction Γ (inside g x b) 6000 1608 := by
  let q := (lower .here (up b)).conj (Graph.edge (up c) (up x) .here)
  let Δ := q :: liftHyps .raw Γ
  have j : Ref Δ (law (up g) (up c)) := .there (raise h)
  have u : Ref Δ (marks (up g) (up a) (up l)) := .there (raiseMarks i)
  have w : Deduction Δ q 0 0 := .hyp .here
  have e : Deduction Δ (candidate (up g) (up x) .here) 512 17 := by
    apply ((collapse j (up x) .here).mp w.right).enlarge _ le_rfl
    simp only [formulaRank,lowerRank,edgeRank]
    decide
  have v := putLow (.there (q:=q) (raisePacket f)) u
    (w.left.enlarge (by simp only [formulaRank,lowerRank,edgeRank]; decide) le_rfl)
    (holdMark (.there (raiseRef m)) e)
  have t : Deduction Δ ((lit .here (up b)).conj (candidate (up g) (up x) .here)) 512 28 := by
    apply (v.andI e).enlarge _ le_rfl
    have k := candidateRank (up g) (up x) .here
    simp only [formulaRank,litRank]; omega
  obtain ⟨d,er,eh⟩ := t
  have s : Deduction Δ ((inside g x b).weakenFree Kind.raw) 512 29 := by
    refine ⟨d.exIHere,?_,?_⟩
    · erw [rank_exIHere]
      have k := candidateRank (up g) (up x) .here
      simp only [formulaRank,litRank,sortRank]; omega
    · erw [height_exIHere]; omega
  unfold low at r
  apply (r.exE (q:=inside g x b) s).enlarge _ (by decide)
  have t := insideRank g x b
  simp only [formulaRank,lowerRank,edgeRank]; omega

theorem completeAt (f : Ref Γ (packet a l c b)) (i : Ref Γ (marks g a l))
    (h : Ref Γ (law g c)) (o : RawUnion.OrderTests Γ 127) (w : Merge.pairs Γ 150) :
    Deduction Γ (complete g a b) 6000 1611 := by
  let m := lit .here (up a)
  let r := found (up g) .here
  let Δ := r :: m :: liftHyps .raw Γ
  have u : Ref Δ (law (up g) (up c)) := .there (.there (raise h))
  have v : Ref Δ (marks (up g) (up a) (up l)) := .there (.there (raiseMarks i))
  have j : Ref Δ (packet (up a) (up l) (up c) (up b)) := .there (.there (raisePacket f))
  have z : Ref Δ (lit .here (up a)) := .there .here
  have t := smallEdge j u ((o.lift.weaken m).weaken r)
    (((Merge.liftPairs .raw w).weaken m).weaken r) z .here
  have q := finishLow j z v u t
  apply q.intro.intro.allI.enlarge _ le_rfl
  have k := foundRank (up g) .here
  have s := insideRank (up g) .here (up b)
  simp only [m,r,formulaRank,litRank]; omega

end Q5Bounds.Frontend.SetProof.GraphCollect
end
end
-- END Q5Bounds.Q5.Lower.Frontend.ForcingGraphCollectBoth
