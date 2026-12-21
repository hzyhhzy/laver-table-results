import Hub.CodeSetOrderPairs
import Hub.CodeLinkUnary
import Hub.ForcingHeadGraphDomain
import Q5Bounds.Q5.Lower.Frontend.ForcingGraphCollectOwner

-- BEGIN Q5Bounds.Q5.Lower.Frontend.ForcingGraphPairSet
section



/-! # A low-rank proof of ordered-pair existence

Start with two free slots. Adjoin the singleton of x, the doubleton
of x and y, and their doubleton. In the last context these witnesses
occupy slots 2, 1 and 0. The proof uses only Pairing.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect
open LaverWA0 VonNeumannArithmetic
open SetArithmetic (rename)
open Q5Bounds.Frontend.SetProof.Order (pairs pairLaw)

private theorem rawDoubleton {n : Nat} {Δ : List (HF.Formula n)}
    (h : pairLaw n ∈ Δ) (x y : Fin n) :
    Deriv Δ (ex (doubleton x.succ y.succ 0)) 512 4 := by
  have a : Deriv Δ (.all (.all (ex (doubleton 2 1 0)))) 0 0 := .hyp h
  exact ((a.allE x).allE y).enlarge (of_decide_eq_true rfl) le_rfl

theorem setPairs (x y : Fin 2) : Deriv [pairLaw 2] (pairs x y) 512 228 := by
  let A := doubleton x.succ x.succ 0
  let B := doubleton x.succ.succ y.succ.succ 0
  let C : HF.Formula 5 := doubleton 2 1 0
  let Δ := [A,pairLaw 3]
  let Ξ := [B,rename Fin.succ A,pairLaw 4]
  let Θ := C :: Ξ.map (rename Fin.succ)
  have held (p : HF.Formula 5) (i : p ∈ Θ) : Deriv Θ p 512 0 :=
    (Deriv.hyp i).enlarge (Nat.zero_le _) le_rfl
  have a := held (doubleton x.succ.succ.succ x.succ.succ.succ 2)
    (.tail _ (.tail _ List.mem_cons_self))
  have b := held (doubleton x.succ.succ.succ y.succ.succ.succ 1) (.tail _ List.mem_cons_self)
  have c := held C List.mem_cons_self
  have z := a.andI (b.andI c (of_decide_eq_true rfl)) (of_decide_eq_true rfl)
  have t : Deriv Θ (ordered x.succ.succ.succ y.succ.succ.succ 0) 512 72 := by
    refine Deriv.exI 2 ?_ (of_decide_eq_true rfl)
    change Deriv Θ (ex (andF (doubleton x.succ.succ.succ.succ x.succ.succ.succ.succ 3)
      (andF (doubleton x.succ.succ.succ.succ y.succ.succ.succ.succ 0) (doubleton 3 0 1)))) 512 60
    exact Deriv.exI 1 z (of_decide_eq_true rfl)
  have j : Deriv Ξ (pairs x.succ.succ y.succ.succ) 512 132 :=
    (rawDoubleton (Δ:=Ξ) (.tail _ (.tail _ List.mem_cons_self)) 1 0).exE
      (q:=pairs x.succ.succ y.succ.succ) (t.exFresh (of_decide_eq_true rfl))
      (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  have i : Deriv Δ (pairs x.succ y.succ) 512 180 :=
    (rawDoubleton (Δ:=Δ) (.tail _ List.mem_cons_self) x.succ y.succ).exE
      (q:=pairs x.succ y.succ) j (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  exact (rawDoubleton (Δ:=[pairLaw 2]) List.mem_cons_self x x).exE (q:=pairs x y) i
    (of_decide_eq_true rfl) (of_decide_eq_true rfl)

end Q5Bounds.Frontend.SetProof.GraphCollect
end
end
-- END Q5Bounds.Q5.Lower.Frontend.ForcingGraphPairSet

-- BEGIN Q5Bounds.Q5.Lower.Frontend.ForcingGraphPairBase
section



/-! # Literal guarded ordered pairs in the scope of graph collection

Supply Pairing and the two live coordinates to a bounded set proof.
Its conclusion is the guarded existential of the hereditary quotient.
Move that witness to a raw existential, retaining the guard explicitly.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect
open Q5Bounds.Q5 Q5Bounds.Q5.Lower
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Source (Deduction)
open CodeInduction CodeInduction.Quot
open RawAccessibleNames (guard)
open Proof
open RawUnion (Idx)
open Graph (up)
open GraphKit (ambient depth)
open ForcedFinish.Link (quantified)
open ForcedFinish.Link.Accept.Natural (ambientCost)
open SetArithmetic (two three)
variable {F : Ctx} {Γ : Assumptions F} {d : Nat}

open private Pairing.proveIn from Hub.CodeOwnerNames

theorem ambientPairing (h : RawCollect.Inputs Γ d) (ed : d ≤ 14) :
    Deduction Γ (ambient (PureZFCore.sentence .pairing) Fin.elim0) 6000 600 := by
  have raw : Deduction Γ (RawRelationCodes.unorderedIn F) 5961 (108+d) := by
    cases F <;> exact h.pairs
  have localLaw := Pairing.proveIn (Γ:=RawRelationCodes.unorderedIn F :: Γ)
    ((Deduction.hyp .here).enlarge (by decide) (by decide))
  apply (raw.cut localLaw).enlarge
  · have a : formulaRank (RawRelationCodes.unorderedIn F) ≤ 100 := of_decide_eq_true rfl
    have b : formulaRank (ambient (PureZFCore.sentence .pairing)
        (Fin.elim0 : Fin 0 → Raw F)) ≤ 150 :=
      (ambientCost _ _).trans (by decide +kernel)
    rw [formulaRank]
    omega
  · omega

open VonNeumannArithmetic (ordered ex)

private theorem readEx {n : Nat} (p : HF.Formula (n+1)) (ρ : Fin n → Raw F) :
    ambient (ex p) ρ =
      quantified (ambient p (Fin.cases top (fun i => (ρ i).weakenFree Kind.raw))) := rfl

theorem readPair (x y : Idx F) :
    ambient (Order.pairs 0 1) (two (nm x) (nm y)) =
      quantified (orderedAt (up x) (up y) .here) := by
  let ρ := two (nm x) (nm y)
  let τ : Fin 3 → Raw (.raw :: F) := Fin.cases top (fun i => (ρ i).weakenFree Kind.raw)
  let f : Fin 3 → Fin 3 := three 1 2 0
  have eq : ordered (1 : Fin 3) 2 0 = SetArithmetic.rename f (ordered 0 1 2) :=
    (Order.renameOrdered f 0 1 2).symm
  rw [Order.pairs,readEx]
  change quantified (ambient (ordered 1 2 0) τ) = _
  rw [eq,Source.Forcing.Realize.Critical.Local.ambientRename]
  apply congrArg quantified
  apply congrArg (ambient (ordered 0 1 2))
  exact funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun j => j.elim0))))

end Q5Bounds.Frontend.SetProof.GraphCollect
end
end
-- END Q5Bounds.Q5.Lower.Frontend.ForcingGraphPairBase

-- BEGIN Q5Bounds.Q5.Lower.Frontend.ForcingGraphPair
section


/-! # Guarded ordered pairs from bounded graph collection inputs -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect
open Q5Bounds.Q5 Q5Bounds.Q5.Lower
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Source (Deduction)
open CodeInduction CodeInduction.Quot
open RawAccessibleNames (guard)
open Proof
open RawUnion (Idx)
open Graph (up)
open GraphKit (ambient depth)
open ForcedFinish.Link (quantified)
open ForcedFinish.Link.Accept.Natural (ambientCost)
open SetArithmetic (two three)
variable {F : Ctx} {Γ : Assumptions F} {d : Nat}

theorem pairAmbient (h : RawCollect.Inputs Γ d) (ed : d ≤ 14) (x y : Idx F)
    (gx : Deduction Γ (guard (nm x)) 6000 256)
    (gy : Deduction Γ (guard (nm y)) 6000 256) :
    Deduction Γ (quantified (orderedAt (up x) (up y) .here)) 6000 828 := by
  let ρ := two (nm x) (nm y)
  have s : Supply Γ ρ [Order.pairLaw 2] 6000 600 := by
    constructor
    · exact Fin.cases (gx.enlarge le_rfl (by decide))
        (Fin.cases (gy.enlarge le_rfl (by decide)) (fun i => i.elim0))
    · intro u hu
      obtain rfl := List.mem_singleton.mp hu
      rw [Order.pairLaw,Line.read_rename,Line.read_ambient]
      rw [show ρ ∘ (Fin.elim0 : Fin 0 → Fin 2) = Fin.elim0 from funext fun i => i.elim0]
      exact ambientPairing h ed
  have q := (setPairs 0 1).transport (k:=6000) (by decide) s
  rw [Line.read_ambient] at q
  rw [← readPair]
  exact q

private theorem expose {p : Form (.raw :: F)} (r : formulaRank p ≤ 150)
    (u : Deduction Γ (quantified p) 6000 828) :
    Deduction Γ (((guard top).conj p).existsFreeTop Kind.raw) 6000 830 := by
  have g : formulaRank (guard (top : Raw (.raw :: F))) = 11 := rfl
  have b : Deduction (p :: guard top :: liftHyps .raw Γ) ((guard top).conj p) 6000 2 := by
    apply ((Deduction.hyp (.there .here)).andI (Deduction.hyp .here)).enlarge _ le_rfl
    simp only [formulaRank,g]
    omega
  have rp : formulaRank p + 20 + 8 * 1 ≤ 6000 := by omega
  have rq : formulaRank ((guard top).conj p) + 20 + 8 * 1 ≤ 6000 := by
    rw [formulaRank,g]
    omega
  have v := ForcedFinish.Link.moveBlock (Γ:=Γ) (k:=6000) (d:=2) 1 p ((guard top).conj p) (by decide)
    rp rq b
  change Deduction (quantified p :: Γ) (((guard top).conj p).existsFreeTop Kind.raw)
    6000 (2+24*1) at v
  apply (u.cut v).enlarge _ (by decide)
  simp only [quantified,formulaRank_all,formulaRank_ex,formulaRank,g,sortRank]
  omega

theorem pairWitness (h : RawCollect.Inputs Γ d) (ed : d ≤ 14) (x y : Idx F)
    (gx : Deduction Γ (guard (nm x)) 6000 256)
    (gy : Deduction Γ (guard (nm y)) 6000 256) :
    Deduction Γ (((guard top).conj (orderedAt (up x) (up y) .here)).existsFreeTop Kind.raw)
      (2^64) (2^64) :=
  (expose (orderedRank ..) (pairAmbient h ed x y gx gy)).enlarge (by decide) (by decide)

end Q5Bounds.Frontend.SetProof.GraphCollect
end
end
-- END Q5Bounds.Q5.Lower.Frontend.ForcingGraphPair

-- BEGIN Q5Bounds.Q5.Lower.Frontend.ForcingGraphCollectTotal
section



/-! # Every literal child of the domain has a candidate edge -/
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

open RawCollect (guardRank Inputs)
open Uniform (inputScope)


def liveEdge (g : C F) (x y : Idx F) : Form F :=
  (ScopeCalculus.edge (.fvar g) (nm x) (nm y)).conj (guard (nm y))

def ready (g : C F) (a : Idx F) : Form F :=
  ((lit .here (up a)).imp (found (up g) .here)).forallFreeTop Kind.raw

theorem readyRank (g : C F) (a : Idx F) : formulaRank (ready g a) ≤ 384 := by
  have h := foundRank (up g) .here
  simp only [ready,formulaRank_all,formulaRank,litRank]
  omega

theorem rReady (ρ : VariableRenaming F G) (g : C F) (a : Idx F) :
    (ready g a).renameFree ρ = ready (ρ g) (ρ a) := by
  rw [ready,rename_forall,rImp,rFound]
  rfl

private theorem putCandidate (h : Ref Γ (liveEdge g x y))
    (r : Ref Γ ((guard (nm p)).conj (orderedAt x y p))) :
    Deduction Γ (candidate g x p) 6000 10 := by
  have i : Deduction Γ (liveEdge g x y) 0 0 := .hyp h
  unfold liveEdge at i
  have j : Deduction Γ ((guard (nm p)).conj (orderedAt x y p)) 0 0 := .hyp r
  have e : formulaRank (ScopeCalculus.edge (.fvar g) (nm x) (nm y)) = 0 := rfl
  let body := rowAt (up g) (up x) .here (up p)
  have w : Deduction Γ (body.instantiateFreeTop (nm y)) 6000 9 := by
    rw [atRaw,rRowAt]
    apply (i.left.andI (i.right.andI j)).enlarge _ (by decide)
    have t := orderedRank x y p
    simp only [formulaRank,guardRank,e]
    omega
  obtain ⟨v,vr,vh⟩ := w
  refine ⟨.exI body (nm y) v,?_,?_⟩
  · erw [rank_exI]
    have t : formulaRank body ≤ 150 := rowRank ..
    simp only [sortRank]
    omega
  · erw [height_exI]
    omega

theorem existsAt (h : Inputs Γ d) (ed : d ≤ 14) (r : Ref Γ (liveEdge g x y))
    (gx : Deduction Γ (guard (nm x)) 6000 256) :
    Deduction Γ (found g x) 6000 831 := by
  have i : Deduction Γ (liveEdge g x y) 0 0 := .hyp r
  have gy : Deduction Γ (guard (nm y)) 6000 256 :=
    i.right.enlarge (of_decide_eq_true rfl) (by decide)
  have t := expose (orderedRank ..) (pairAmbient h ed x y gx gy)
  let q := (guard top).conj (orderedAt (up x) (up y) .here)
  let Δ := q :: liftHyps .raw Γ
  have m : Ref Δ (liveEdge (up g) (up x) (up y)) := .there (raiseRef r)
  obtain ⟨v,vr,vh⟩ := putCandidate (p:=.here) m .here
  have u : Deduction Δ ((found g x).weakenFree Kind.raw) 6000 11 := by
    refine ⟨v.exIHere,?_,?_⟩
    · erw [rank_exIHere]
      have a := candidateRank (up g) (up x) .here
      simp only [sortRank]; omega
    · erw [height_exIHere]
      omega
  apply (t.exE (q:=found g x) u).enlarge _ (by decide)
  have a := foundRank g x
  have b := orderedRank (up x) (up y) .here
  simp only [formulaRank,guardRank]
  omega

theorem fromTarget (h : Inputs Γ d) (ed : d ≤ 12)
    (r : Deduction Γ ((liveEdge (up g) (up x) .here).existsFreeTop Kind.raw) 6000 100)
    (gx : Deduction Γ (guard (nm x)) 6000 100) :
    Deduction Γ (found g x) 6000 835 := by
  let q := liveEdge (up g) (up x) .here
  let Δ := q :: liftHyps .raw Γ
  have u : Deduction Δ ((found g x).weakenFree Kind.raw) 6000 831 := by
    rw [Compose.weaken,rFound]
    exact existsAt (h.push .raw q) (by omega) (y:=.here) .here
      (((gx.lift .raw).weaken q).enlarge le_rfl (by decide))
  apply (r.exE (q:=found g x) u).enlarge _ le_rfl
  have a := foundRank g x
  have b : formulaRank (liveEdge (up g) (up x) .here) = 11 := rfl
  omega

open Local.GraphDomain (scope packet description covers holds)

abbrev classKey : C (.raw :: inputScope) := .there (.there .here)
abbrev withChild := Local.RankStep.child inputScope :: liftHyps .raw scope

theorem setupInputs : Inputs scope 2 :=
  RawCollect.inputs.push .raw packet

private theorem firstGuard : Deduction withChild (guard top) 6000 100 := by
  have h : Deduction scope packet 0 0 := .hyp .here
  have s : Deduction scope description 100 1 := h.left.enlarge (by decide +kernel) le_rfl
  have t := (Local.Owner.opened s).weaken (Local.RankStep.child inputScope)
  apply ((fwd t).mp (Deduction.hyp .here)).right.enlarge <;> decide +kernel

private theorem image : Deduction withChild holds 6000 100 := by
  have h : Deduction scope packet 0 0 := .hyp .here
  have s : Deduction scope covers 100 2 := h.right.right.enlarge (by decide +kernel) le_rfl
  have t := (Local.Owner.opened s).weaken (Local.RankStep.child inputScope)
  apply (t.mp (Deduction.hyp .here)).enlarge <;> decide +kernel

private theorem generalReady
    (i : Deduction (lit .here (up a) :: liftHyps .raw Γ) (found (up g) .here) 6000 835) :
    Deduction Γ (ready g a) 6000 837 := by
  apply i.intro.allI.enlarge _ le_rfl
  have r := foundRank (up g) .here
  simp only [formulaRank,litRank]
  omega

private theorem oneChild : Deduction withChild (found (up classKey) .here) 6000 835 :=
  fromTarget (setupInputs.push .raw (Local.RankStep.child inputScope))
    (g:=up classKey) (x:=.here) (by decide) image firstGuard

theorem domainReady : Deduction scope (ready classKey .here) 6000 837 :=
  generalReady oneChild

end Q5Bounds.Frontend.SetProof.GraphCollect
end
end
-- END Q5Bounds.Q5.Lower.Frontend.ForcingGraphCollectTotal

-- BEGIN Q5Bounds.Q5.Lower.Frontend.ForcingGraphCollect
section


/-! # A single guarded domain and its restricted graph

The first existential fixes the domain A. The second fixes E, using the
same key throughout. Its literal members are all certified edges and
every literal member of A has an edge in E. This is the raw part of the
graph construction, before descent to quotient membership. -/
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

open RawCollect (guardRank)
open Uniform (inputScope)
open Local.GraphDomain (packet scope domainWithEdges)

def coverage (g : C F) (a b : Idx F) : Form F :=
  ((lit .here (up a)).imp (inside (up g) .here (up b))).forallFreeTop Kind.raw

def roster (g : C F) (a : Idx F) : Form (.raw :: F) :=
  (guard top).conj ((safe (up g) (up a) .here).conj (coverage (up g) (up a) .here))

def collection (g : C F) (a : Idx F) : Form F :=
  (roster g a).existsFreeTop Kind.raw

theorem coverageRank (g : C F) (a b : Idx F) : formulaRank (coverage g a b) ≤ 160 := by
  have h := insideRank (up g) .here (up b)
  simp only [coverage,formulaRank_all,formulaRank,litRank]
  omega

theorem rosterRank (g : C F) (a : Idx F) : formulaRank (roster g a) ≤ 160 := by
  rw [roster,formulaRank,guardRank,formulaRank]
  exact max_le (by decide) (max_le (safeRank ..) (coverageRank ..))

theorem collectionRank (g : C F) (a : Idx F) : formulaRank (collection g a) ≤ 160 := by
  rw [collection,formulaRank_ex]
  exact max_le (by decide) (rosterRank ..)

private theorem applyToAll {m p q : Form (.raw :: F)}
    (r : formulaRank m = 0) (s : formulaRank p ≤ 378) (t : formulaRank q ≤ 150)
    (h : Deduction Γ ((m.imp (p.imp q)).forallFreeTop Kind.raw) 6000 10)
    (j : Deduction Γ ((m.imp p).forallFreeTop Kind.raw) 6000 840) :
    Deduction Γ ((m.imp q).forallFreeTop Kind.raw) 6000 848 := by
  have i : Deduction (m :: liftHyps .raw Γ) m 0 0 := .hyp .here
  have u := ((Local.Owner.opened h).weaken m).mp i
  have v := ((Local.Owner.opened j).weaken m).mp i
  apply (u.mp v).intro.allI.enlarge _ (by decide)
  simp only [formulaRank,r,max_le_iff]
  repeat' apply And.intro
  all_goals omega

theorem cover (h : Deduction Γ (complete g a b) 6000 10)
    (j : Deduction Γ (ready g a) 6000 840) : Deduction Γ (coverage g a b) 6000 848 := by
  exact applyToAll (litRank ..) (foundRank ..) (insideRank ..) h j

private theorem repack {p q r t : Form F}
    (kp : formulaRank p ≤ 384) (kq : formulaRank q ≤ 384)
    (kr : formulaRank r ≤ 384) (kt : formulaRank t ≤ 384)
    (w : Deduction Γ (p.conj (q.conj r)) 0 0) (z : Deduction Γ t 6000 848) :
    Deduction Γ (p.conj (q.conj t)) 6000 850 := by
  apply (w.left.andI (w.right.left.andI z)).enlarge _ le_rfl
  simp only [formulaRank,max_le_iff]
  repeat' apply And.intro
  all_goals omega

private theorem projectRoster {p q r : Form F}
    (a : formulaRank p ≤ 384) (b : formulaRank q ≤ 384) (c : formulaRank r ≤ 384)
    (w : Deduction Γ (p.conj (q.conj r)) 0 0) : Deduction Γ r 6000 10 := by
  apply w.right.right.enlarge _ (by decide)
  simp only [formulaRank]; omega

private theorem realizeRoster (h : Deduction Γ (ready g a) 6000 837) :
    Deduction (claim g a :: liftHyps .raw Γ) (roster g a) 6000 850 := by
  let Δ := claim g a :: liftHyps .raw Γ
  have j := (h.lift .raw).weaken (claim g a)
  rw [Compose.weaken,rReady] at j
  have w : Deduction Δ (claim g a) 0 0 := .hyp .here
  unfold claim at w
  have t := safeRank (up g) (up a) .here
  have s := completeRank (up g) (up a) .here
  have v := coverageRank (up g) (up a) .here
  have p : Deduction Δ (complete (up g) (up a) .here) 6000 10 :=
    projectRoster (by rw [guardRank]; decide) (t.trans (by decide)) s w
  have z := cover p (j.enlarge le_rfl (by decide))
  exact repack (by rw [guardRank]; decide) (t.trans (by decide)) s (v.trans (by decide)) w z

theorem realizeCollection (h : Deduction Γ (ready g a) 6000 837)
    (i : Deduction Γ (promise g a) 6000 1628) :
    Deduction Γ (collection g a) 6000 1629 := by
  obtain ⟨u,ur,uh⟩ := realizeRoster h
  unfold promise at i
  unfold collection
  obtain ⟨z,zr,zh⟩ := i
  refine ⟨z.exE u.exIHere,?_,?_⟩
  · erw [rank_exE,rank_exIHere]
    have p := claimRank g a
    have q := rosterRank g a
    simp only [sortRank,formulaRank_ex]
    omega
  · erw [height_exE,height_exIHere]; omega

theorem edges : Deduction scope (collection classKey .here) 6000 1629 :=
  realizeCollection domainReady
    (collect setupInputs (by decide) (by decide +kernel) (by decide +kernel) classKey .here)

abbrev bothSets : Form (.raw :: inputScope) :=
  packet.conj (collection classKey .here)

private theorem pairEx {A B : Form (.raw :: F)} (s : formulaRank A ≤ 100)
    (t : formulaRank B ≤ 160)
    (u : Deduction Γ (A.existsFreeTop Kind.raw) 5961 161)
    (v : Deduction (A :: liftHyps .raw Γ) B 6000 1629) :
    Deduction Γ ((A.conj B).existsFreeTop Kind.raw) 6000 1635 := by
  have w : Deduction (A :: liftHyps .raw Γ) A 0 0 := .hyp .here
  have j : Deduction (A :: liftHyps .raw Γ) (A.conj B) 6000 1630 := by
    apply (w.andI v).enlarge _ le_rfl
    simp only [formulaRank]
    omega
  obtain ⟨x,ur,uh⟩ := u
  obtain ⟨y,vr,vh⟩ := j
  refine ⟨x.exE y.exIHere,?_,?_⟩
  · erw [rank_exE,rank_exIHere,formulaRank_ex]
    simp only [formulaRank,sortRank]
    omega
  · erw [height_exE,height_exIHere]; omega

theorem paired : Deduction context (bothSets.existsFreeTop Kind.raw) 6000 1635 :=
  pairEx (A:=packet) (by decide +kernel) (collectionRank ..) domainWithEdges edges

theorem atSetup : Deduction ForcedFinish.start
    (Telescope.lift (bothSets.existsFreeTop Kind.raw) [.num,.num]) 6000 1645 :=
  Local.Vacant.inSetup paired

end Q5Bounds.Frontend.SetProof.GraphCollect
end
end
-- END Q5Bounds.Q5.Lower.Frontend.ForcingGraphCollect
