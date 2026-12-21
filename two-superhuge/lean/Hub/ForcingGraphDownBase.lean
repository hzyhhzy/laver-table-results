import Q5Bounds.Q5.Lower.Frontend.ForcingGraphWide
import Hub.CodeUnionAgreement
import Q5Bounds.Q5.Lower.Frontend.ForcingGraphAssembleSet
import Hub.Bundle
import Hub.CodeForcedFinish
import Q5Bounds.Q5.Lower.Frontend.ForcingGraphFunction
import Hub.Domain
import Hub.CodeCoordBase

-- BEGIN Q5Bounds.Q5.Lower.Frontend.ForcingGraphDownBase
section



/-! # Closure and totality on the literal domain of the graph

First use the order tests and heredity before the deeper row scopes.
The two resulting universal deductions can be carried under any number
of binders without repeating the derivation of the child guard. -/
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

open RawUnion (lower)
open private Q5Bounds.Frontend.Sets.rename_exists from Q5Bounds.Frontend.Sets

def transitiveA (a : Idx F) : Form F :=
  (((lit (xSlot F) (twice a)).imp ((lit .here (xSlot F)).imp
    (lit .here (twice a)))).forallFreeTop Kind.raw).forallFreeTop Kind.raw

theorem rTransitiveA (ρ : VariableRenaming F G) (a : Idx F) :
    (transitiveA a).renameFree ρ = transitiveA (ρ a) := by
  rw [transitiveA,rename_forall,rename_forall]; rfl

def readyA (g : C F) (a : Idx F) : Form F :=
  ((lit .here (up a)).imp ((liveEdge (twice g) (xSlot F) .here).existsFreeTop
    Kind.raw)).forallFreeTop Kind.raw

theorem rReadyA (ρ : VariableRenaming F G) (g : C F) (a : Idx F) :
    (readyA g a).renameFree ρ = readyA (ρ g) (ρ a) := by
  rw [readyA,rename_forall,rImp,Q5Bounds.Frontend.Sets.rename_exists]; rfl

private def sectionRule (a r : Idx F) : Form F :=
  ((lit .here (up a)).iff ((lower .here (up r)).conj (guard top))).forallFreeTop Kind.raw

variable {r : Idx F}

private theorem sectionAt (h : Deduction Γ (sectionRule a r) 100 10) (t : Idx F) :
    Deduction Γ ((lit t a).iff ((lower t r).conj (guard (nm t)))) 100 11 := by
  unfold sectionRule at h
  have p := h.allE (nm t)
  rw [atRaw,rIff,rConj] at p
  exact p.enlarge (of_decide_eq_true rfl) le_rfl

private theorem stepA (h : Deduction Γ (sectionRule a r) 100 10)
    (o : RawUnion.OrderTests Γ 123) (small : F.length ≤ 20) (short : Γ.length ≤ 20)
    (i : Deduction Γ (lit u a) 100 1) (j : Deduction Γ (lit t u) 100 1) :
    Deduction Γ (lit t a) 6000 150 := by
  have low : ∀ (z : Idx F), formulaRank (lower z r) = 0 := fun _ => rfl
  have q : Deduction Γ ((lower u r).conj (guard (nm u))) 100 13 := by
    apply ((fwd (sectionAt h u)).mp i).enlarge _ (by decide)
    simp only [formulaRank,litRank,guardRank,low]; decide
  have p := o.step (b:=r) (d:=20) j (q.left.enlarge (by
    simp only [formulaRank,guardRank,low]; decide) (by decide))
  have m := RawUnion.childGuard (d:=20) small short
    (q.right.enlarge (by simp only [formulaRank,guardRank,low]; decide) (by decide)) j
  apply ((sectionAt h t).backward.mp (p.andI m)).enlarge _ (by decide)
  simp only [formulaRank,litRank,guardRank,low]; decide

private theorem closeA (h : Deduction Γ (sectionRule a r) 100 2)
    (o : RawUnion.OrderTests Γ 110) (small : F.length ≤ 18) (short : Γ.length ≤ 18) :
    Deduction Γ (transitiveA a) 6000 154 := by
  let i := lit (xSlot F) (twice a)
  let j := lit .here (xSlot F)
  let Δ := j :: i :: liftHyps .raw (liftHyps .raw Γ)
  have v : Deduction Δ (sectionRule (twice a) (twice r)) 100 10 := by
    have w := (((h.lift .raw).lift .raw).weaken i).weaken j
    rw [sectionRule,weaken_forall,weaken_forall] at w
    exact w.enlarge le_rfl (by decide)
  have m := (o.lift.lift.weaken i).weaken j
  have y : RawUnion.OrderTests Δ 123 :=
    ⟨m.down.enlarge le_rfl (by decide),m.trans.enlarge le_rfl (by decide)⟩
  have z := stepA (t:=.here) (u:=xSlot F) v y (by simp only [List.length_cons]; omega)
    (by simp only [Δ,liftHyps,List.length_cons,List.length_map]; omega)
    ((Deduction.hyp (.there .here)).enlarge (by decide) (by decide))
    ((Deduction.hyp .here).enlarge (by decide) (by decide))
  apply z.intro.intro.allI.allI.enlarge _ le_rfl
  simp only [i,j,formulaRank,formulaRank_all,litRank]; decide

open Local.GraphDomain (scope packet description covers)

theorem transitiveSource : Deduction scope (transitiveA .here) 6000 154 := by
  have h : Deduction scope packet 0 0 := .hyp .here
  have m : Deduction scope description 100 2 := h.left.enlarge (by decide +kernel) (by decide)
  exact closeA (Γ:=scope) (a:=.here) (r:=.there (.there (.there (.there .here)))) m setupInputs.order
    (by decide +kernel) (by decide +kernel)

theorem sourceEdges : Deduction scope (readyA classKey .here) 100 2 := by
  have h : Deduction scope packet 0 0 := .hyp .here
  have m : Deduction scope covers 100 2 := h.right.right.enlarge (by decide +kernel) le_rfl
  exact m

end Q5Bounds.Frontend.SetProof.GraphCollect.Stored
end
end
-- END Q5Bounds.Q5.Lower.Frontend.ForcingGraphDownBase

-- BEGIN Q5Bounds.Q5.Lower.Frontend.ForcingGraphDownDomain
section


/-! # A quotient graph value for every represented literal source -/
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

open private Q5Bounds.Frontend.Sets.rename_exists from Q5Bounds.Frontend.Sets

structure Lowering (Γ : Assumptions F) (g : C F) (a b : Idx F) (d : Nat) : Prop where
  m : Moves Γ g a d
  lawProof : D Γ (law g a b) (50010+d)
  coverage : Deduction Γ (readyA g a) 100 (100+d)
  closed : Deduction Γ (transitiveA a) 6000 (200+d)

theorem Lowering.weaken (h : Lowering Γ g a b d) (q : Form F) : Lowering (q :: Γ) g a b (d+1) :=
  ⟨h.m.weaken _,h.lawProof.weaken _,h.coverage.weaken _,h.closed.weaken _⟩

theorem Lowering.lift (h : Lowering Γ g a b d) :
    Lowering (liftHyps .raw Γ) (up g) (up a) (up b) (d+1) := by
  have i := h.coverage.lift .raw
  have j := h.closed.lift .raw
  rw [Compose.weaken,rReadyA] at i
  rw [Compose.weaken,rTransitiveA] at j
  exact ⟨h.m.lift,liftLaw h.lawProof,i,j⟩

theorem loweringOpened : Lowering opened (up classKey) (up .here) .here 0 := by
  have i := sourceEdges.lift .raw
  have j := transitiveSource.lift .raw
  rw [Compose.weaken,rReadyA] at i
  rw [Compose.weaken,rTransitiveA] at j
  exact ⟨movesOpened,entryLaw,(i.weaken _).enlarge le_rfl (by decide),
    (j.weaken _).enlarge le_rfl (by decide)⟩

def imageOf (b z : Idx F) := quantified (J (up b) (up z) .here)

theorem imageRank (b z : Idx F) : formulaRank (imageOf b z) ≤ 180 := by
  have q := rankJ (up b) (up z) .here
  simp only [imageOf,quantified,formulaRank,formulaRank_all,guardRank]
  omega

theorem rImage (ρ : VariableRenaming F G) (b z : Idx F) :
    (imageOf b z).renameFree ρ = imageOf (ρ b) (ρ z) := by
  rw [imageOf,quantified,rImp,rename_forall,rImp,rImp,rJ]; rfl

private theorem getEdge (h : Lowering Γ g a b d) (ed : d ≤ 60)
    (lt : D Γ (lit t a) 30000) :
    D Γ ((liveEdge (up g) (up t) .here).existsFreeTop Kind.raw) 30010 := by
  have v := h.coverage
  unfold readyA at v
  have k := v.allE (nm t)
  rw [atRaw,rImp,Q5Bounds.Frontend.Sets.rename_exists] at k
  apply (k.mp lt).enlarge (by exact max_le le_rfl (of_decide_eq_true rfl))
  omega

private theorem represented (h : Lowering Γ g a b d) (ed : d ≤ 70)
    (hz : H Γ z 30100) (lt : D Γ (lit t a) 30100) (ezt : D Γ (ep z t) 30100)
    (s : Deduction Γ (liveEdge g t w) 0 0) : D Γ (J b z w) 50110 := by
  unfold liveEdge at s
  have hw : H Γ w 30100 := s.right.enlarge (of_decide_eq_true rfl) (by decide)
  have r := reflexive h.m.l (by omega) hw
  have i : D Γ (raw g a z w t w) 30200 := by
    apply (lt.andI (s.left.andI (hw.andI (ezt.andI r)))).enlarge _ (by decide)
    have j := epRank z t
    have v := epRank w w
    have f : formulaRank (ScopeCalculus.edge (.fvar g) (nm t) (nm w)) = 0 := rfl
    simp only [formulaRank,litRank,guardRank,f,K]; omega
  have a' := specialise (d:=50100) (grow h.lawProof (by omega)) (grow hz) (grow hw)
  apply (a'.backward.mp (pack i)).enlarge _ (by decide)
  have j := rankJ b z w
  have o := rankStored g a z w
  simp only [formulaRank,K]; omega

theorem literalImage (h : Lowering Γ g a b d) (ed : d ≤ 60)
    (hz : H Γ z 30000) (lt : D Γ (lit t a) 30000) (ezt : D Γ (ep z t) 30000) :
    D Γ (imageOf b z) 50200 := by
  let q := liveEdge (up g) (up t) .here
  let Δ := q :: liftHyps .raw Γ
  have s : Deduction Δ q 0 0 := .hyp .here
  have eq := (ezt.lift .raw).weaken q
  rw [Compose.weaken,rEp] at eq
  have j := represented (t:=up t) (z:=up z) (w:=.here) (h.lift.weaken q) (by omega)
    (grow ((hz.lift .raw).weaken q)) (grow ((lt.lift .raw).weaken q)) (grow eq) s
  have u : D Δ ((imageOf b z).weakenFree Kind.raw) 50114 :=
    RawSeparate.freshAt (by decide) ((rankJ ..).trans (by decide))
      (s.right.enlarge (of_decide_eq_true rfl) (by decide)) j
  apply ((getEdge h ed lt).exE (q:=imageOf b z) u).enlarge _ (by decide)
  have r := imageRank b z
  have k : formulaRank (liveEdge (up g) (up t) .here) = 11 := rfl
  unfold K; omega

end Q5Bounds.Frontend.SetProof.GraphCollect.Stored
end
end
-- END Q5Bounds.Q5.Lower.Frontend.ForcingGraphDownDomain

-- BEGIN Q5Bounds.Q5.Lower.Frontend.ForcingGraphDown
section


/-! # Descending from an arbitrary representative of a graph source

Transport membership to the actual source before opening its child.
Only the literal child is known to be below the cutoff. -/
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

theorem moveContainer (l : RawSeparate.Laws Γ e) (ed : e ≤ d)
    (hx : H Γ x d) (hu : H Γ u d) (hz : H Γ z d)
    (eq : D Γ (ep x u) d) (m : D Γ (mem z x) d) : D Γ (mem z u) (d+13) := by
  have s := giveEq (sixSupply l ed hx hu hz hx hx hx) 0 1 eq
  have a := (env 6).push (.eq 0 1)
  have p := (a.mem (a.refl 2) (Force.get (d:=0) (.head _))).transport le_rfl s
  have f : D Γ ((mem z x).imp (mem z u)) (d+12) := by
    change D Γ ((Line.read (.mem 2 0) (nm ∘ six x u z x x x)).imp
      (Line.read (.mem 2 1) (nm ∘ six x u z x x x))) _ at p
    rw [Line.read_ambient,Line.read_ambient] at p
    exact p
  exact (f.mp m).enlarge (by simp) (by omega)

private theorem downLiteral (h : Lowering Γ g a b d) (hd : d ≤ 60)
    (lt : D Γ (lit u a) 29000) (m : D Γ (lit t u) 29000) :
    D Γ (lit t a) 30000 := by
  have s := h.closed
  unfold transitiveA at s
  have f : Deduction Γ ((lit u a).imp ((lit t u).imp (lit t a))) 6000 (200+d+2) := by
    have i := s.allE (nm u)
    rw [atRaw,rename_forall] at i
    have j := i.allE (nm t)
    rw [atRaw] at j
    apply j.enlarge _ le_rfl
    exact of_decide_eq_true rfl
  apply ((f.mp lt).mp m).enlarge (by decide)
  omega

theorem descend (h : Lowering Γ g a b d) (hd : d ≤ 58)
    (hz : H Γ z 28000) (lt : D Γ (lit u a) 28000) (m : D Γ (mem z u) 31000) :
    D Γ (imageOf b z) 50300 := by
  rw [memOpen] at m
  let q := Quot.pick z u
  let Δ := q :: liftHyps .raw Γ
  have w : D Δ ((lit .here (up u)).conj (ep (up z) .here)) 0 :=
    (Deduction.hyp .here).enlarge (by decide) le_rfl
  obtain ⟨i,j⟩ := splitBoth w ((pickRank z u).trans (by decide))
  have v := h.lift.weaken q
  have t := downLiteral (t:=.here) (u:=up u) v (by omega)
    (grow ((lt.lift .raw).weaken q)) (grow i)
  have p := literalImage (z:=up z) v (by omega) (grow ((hz.lift .raw).weaken q)) t (grow j)
  have p' : D Δ ((imageOf b z).weakenFree Kind.raw) 50200 := by
    rw [Compose.weaken,rImage]
    exact p
  apply (m.exE (b:=q) (q:=imageOf b z) p').enlarge _ (by decide)
  have r := imageRank b z
  have e : formulaRank q ≤ 18 := pickRank z u
  unfold K; omega

theorem fromRow (h : Lowering Γ g a b d) (hd : d ≤ 58)
    (hx : H Γ x 1000) (hz : H Γ z 1000) (m : D Γ (mem z x) 1000)
    (r : D Γ (raw g a x y u v) 0) : D Γ (imageOf b z) 50300 := by
  have lt := (splitBoth r ((rankRaw ..).trans (by decide))).1
  have hu := sourceLive h.m (by omega) (grow r)
  have e := (rawParts (grow r)).2.2.1
  have i := moveContainer (d:=30100) h.m.l (by omega) (grow hx) hu (grow hz) e (grow m)
  exact descend h hd (grow hz) (grow lt) (grow i)

theorem fromStored (h : Lowering Γ g a b d) (hd : d ≤ 54)
    (hx : H Γ x 100) (hz : H Γ z 100) (m : D Γ (mem z x) 100)
    (s : D Γ (stored g a x y) 50050) : D Γ (imageOf b z) 50308 := by
  refine useRow (P:=imageOf b z) (e:=50300) s ((imageRank ..).trans (by decide)) ?_
  have i := inRow m g a x y
  rw [Quot.moveMem,Quot.moveMem] at i
  simp only [Compose.weaken,rImage]
  exact fromRow (x:=twice x) (y:=twice y) (z:=twice z) (u:=xSlot F) (v:=.here)
    ((h.lift.weaken (sourceBody g a x y)).lift.weaken (rowBody g a x y)) (by omega) (grow (inRow hx g a x y))
    (grow (inRow hz g a x y)) (grow i)
    ((Deduction.hyp .here).enlarge (by decide) le_rfl)

open private guardedForall readAll readImp from Q5Bounds.Q5.Lower.Frontend.ForcingGraphFunction

private theorem readMember (i j : Fin n) (σ : Fin n → Idx F) :
    ambient (.mem i j) (nm ∘ σ) = mem (σ i) (σ j) := rfl

private def downNew (σ : Fin n → Idx F) : Fin (n+1) → Idx (.raw :: F) :=
  Fin.cases .here (up ∘ σ)

private theorem readExists (P : HF.Formula (n+1)) (σ : Fin n → Idx F) :
    ambient (VonNeumannArithmetic.ex P) (nm ∘ σ) =
      quantified (ambient P (nm ∘ downNew σ)) := by
  have k : (Fin.cases top (fun i => (nm (σ i)).weakenFree Kind.raw) : Fin (n+1) → Raw (.raw :: F))
      = nm ∘ downNew σ := funext (Fin.cases rfl fun _ => rfl)
  exact congrArg quantified (congrArg (ambient P) k)

def allDown (b : Idx F) : Form F :=
  guardedForall (guardedForall ((J (up (up b)) (xSlot F) .here).imp (guardedForall
    ((mem .here (up (xSlot F))).imp (imageOf (up (up (up b))) .here)))))

set_option maxHeartbeats 160000 in
theorem readDownward (b : Idx F) :
    ambient GraphKit.Premise.downward (fun _ => nm b) = allDown b := by
  rw [show (fun _ : Fin 1 => nm b) = nm ∘ (fun _ : Fin 1 => b) from rfl]
  rw [GraphKit.Premise.downward,readAll,readAll,readImp,readEntry,readAll,readImp,readMember,
    readExists,readEntry]
  rfl

private theorem childOfEntry (h : Lowering Γ g a b 4)
    (hx : H Γ x 0) (hy : H Γ y 0) :
    D Γ ((J b x y).imp (guardedForall
      ((mem .here (up x)).imp (imageOf (up b) .here)))) 50312 := by
  let j := J b x y
  let m := mem .here (up x)
  let Δ := m :: guard top :: liftHyps .raw (j :: Γ)
  have q := (((h.weaken j).lift).weaken (guard top)).weaken m
  have a : H Δ (up x) 100 := grow ((((hx.weaken j).lift .raw).weaken _).weaken _)
  have c : H Δ (up y) 100 := grow ((((hy.weaken j).lift .raw).weaken _).weaken _)
  have r : D Δ (J (up b) (up x) (up y)) 100 := by
    have t : Deduction (j :: Γ) (J b x y) 0 0 := .hyp .here
    have p := t.lift .raw
    rw [Compose.weaken,rJ] at p
    exact ((p.weaken _).weaken _).enlarge (by decide) (by decide)
  have v := toStored (grow q.lawProof) a c r
  have l := fromStored (z:=.here) q (by decide) a
    ((Deduction.hyp (.there .here)).enlarge (by decide) (by decide))
    ((Deduction.hyp .here).enlarge (by decide) (by decide)) v
  apply l.intro.intro.allI.intro.enlarge _ le_rfl
  have i := imageRank (up b) .here
  have k := memRank .here (up x)
  have s := rankJ b x y
  simp only [m,j,formulaRank,formulaRank_all,guardRank,K]; omega

private theorem closeTwo {P : Form (.raw :: .raw :: F)} (r : formulaRank P ≤ 256)
    (h : D (guard top :: liftHyps .raw (guard top :: liftHyps .raw Γ)) P 50312) :
    D Γ (guardedForall (guardedForall P)) 50316 := by
  apply h.intro.allI.intro.allI.enlarge _ le_rfl
  simp only [formulaRank,formulaRank_all,guardRank,K]; omega

set_option maxHeartbeats 180000 in
theorem downwardOf (h : Lowering Γ g a b 0) :
    D Γ (ambient GraphKit.Premise.downward (fun _ => nm b)) 50316 := by
  rw [readDownward]
  have q := (h.lift.weaken (guard top)).lift.weaken (guard top)
  have p := childOfEntry (x:=xSlot F) (y:=.here) q
    ((Deduction.hyp (.there .here)).enlarge (by decide) le_rfl)
    ((Deduction.hyp .here).enlarge (by decide) le_rfl)
  refine closeTwo ?_ p
  have i := imageRank (up (up (up b))) .here
  have k := memRank .here (up (xSlot F))
  have s := rankJ (up (up b)) (xSlot F) .here
  simp only [guardedForall,formulaRank,formulaRank_all,guardRank]; omega

theorem quotientDownward :
    D opened (ambient GraphKit.Premise.downward (fun _ => nm .here)) 50316 :=
  downwardOf loweringOpened

end Q5Bounds.Frontend.SetProof.GraphCollect.Stored
end
end
-- END Q5Bounds.Q5.Lower.Frontend.ForcingGraphDown

-- BEGIN Q5Bounds.Q5.Lower.Frontend.ForcingGraphAssemble
section



/-! # Two remaining deductions for the collected graph

The height witnesses and all registered clauses refer to the same
graph in the newest slot of GraphCollect.opened. Functionality and
downward closure are supplied directly from its raw description. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect.Assemble
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open GraphKit
open SetArithmetic (rename)
open Force (K Pf get pad)
open Prepared (telescope telescopeDepth shiftSlots openBlock closeBlock)
open private Line.rename_comp Line.rename_and
  from Hub.ClassCost

open YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Source.Forcing Source.Forcing.Realize
open RawAccessibleNames (guard)
open Source (Deduction)
open Proof
open CodeInduction.Quot (nm)
open Stored (D)
open RawUnion (Idx)
variable {F : Ctx} {Γ : Assumptions F} {d : Nat} {E : Idx F}
  {P Q : HF.Formula 1}

def atGraph (E : Idx F) (p : HF.Formula 1) := ambient p (fun _ => nm E)

private theorem collect {cs : List Clause} (h : depth (Clause.laws cs) ≤ 580)
    (live : D Γ (guard (nm E)) d)
    (each : ∀ e ∈ cs, D Γ (atGraph E e.law) d) :
    D Γ (atGraph E (Clause.laws cs)) (d+(2+cs.length*24)) := by
  have s : Supply Γ (fun _ : Fin 1 => nm E) (cs.map Clause.law) K d := by
    refine ⟨fun _ => live,?_⟩
    intro p hp
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hp
    rw [Line.read_ambient]
    exact each e he
  have v := (collectLaws (Δ:=cs.map Clause.law)
    (fun e he => List.mem_map_of_mem he) h).transport le_rfl s
  rw [Line.read_ambient] at v
  exact v

private theorem compile (hp : depth P ≤ 580) (hq : depth Q ≤ 580)
    (live : D Γ (guard (nm E)) d) (levels : D Γ (atGraph E (heights P)) d)
    (fn : D Γ (atGraph E (functional 0)) d) (down : D Γ (atGraph E Premise.downward) d)
    (other : D Γ (atGraph E Q) d) :
    D Γ (ambient (Premise.sentence P Q) Fin.elim0) (d+699) := by
  have s : Supply Γ (fun _ : Fin 1 => nm E) (facts P Q) K d := by
    refine ⟨fun _ => live,?_⟩
    intro p r
    rw [Line.read_ambient]
    simp only [facts,List.mem_cons,List.not_mem_nil,or_false] at r
    rcases r with rfl | rfl | rfl | rfl
    · exact levels
    · exact fn
    · exact down
    · exact other
  have v := (assemble hp hq).transport le_rfl s
  rw [closedAtInput,Line.read_rename,Line.read_ambient,
    show (fun _ : Fin 1 => nm E) ∘ (Fin.elim0 : Fin 0 → Fin 1) = Fin.elim0
      from funext fun i => i.elim0] at v
  exact v

private theorem registeredDepth : depth (Clause.laws tests.clauses) ≤ 580 := by
  have h := Clause.depth_laws (cs:=tests.clauses) (D:=470) (K:=4)
    (fun c hc => ⟨(fits.clauses c hc).1,(tests.cost c hc).2⟩)
  rw [tests.count] at h
  exact h.trans (by decide)

abbrev allowance := 2^254 - 1200

def Levels : Prop := D opened (atGraph .here (heights dcStage)) allowance

def Registered : Prop :=
  ∀ c ∈ tests.clauses, D opened (atGraph .here c.law) allowance

private theorem live : D opened (guard top) allowance := by
  have v : Deduction opened (roster classKey .here) 0 0 := .hyp .here
  apply v.left.enlarge _ (by decide)
  have r := rosterRank classKey .here
  change max 0 (formulaRank ((roster classKey .here).imp (guard top))) ≤ K
  rw [formulaRank,RawCollect.guardRank]
  unfold K
  omega

theorem ofInputs (l : Levels) (c : Registered) : remaining := by
  unfold Levels at l
  have v := collect (E:=.here) (cs:=tests.clauses) registeredDepth live c
  rw [tests.count] at v
  have t := compile (P:=dcStage) (Q:=Clause.laws tests.clauses) (d:=allowance+362) (E:=.here) Critical.stageDepth registeredDepth
    (live.enlarge le_rfl (by decide)) (l.enlarge le_rfl (by decide))
    (Stored.quotientFunctional.enlarge le_rfl (by decide))
    (Stored.quotientDownward.enlarge le_rfl (by decide)) v
  exact t.enlarge le_rfl (by decide)

theorem finish (l : Levels) (c : Registered) : Critical.Local.GraphDomain.remaining :=
  withEdges (ofInputs l c)

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble
end
end
-- END Q5Bounds.Q5.Lower.Frontend.ForcingGraphAssemble

-- BEGIN Q5Bounds.Q5.Lower.Frontend.ForcingAmbientScope
section



/-! # Ambient transfers under additional hypotheses and variables

Keep the quantified test until all local witnesses have been bound.
The resulting transfer allows arbitrary terms in the extended scope.
-/
noncomputable section
namespace Q5Bounds.Frontend.Source.Forcing.Realize.Critical
open Q5Bounds.Q5 Q5Bounds.Q5.Lower GraphKit
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open GraphSetup (names)
open GraphEntry (slots atSlot)
open private Q5Bounds.Frontend.paired Q5Bounds.Frontend.paired_at
  from Hub.Bundle
open private Q5Bounds.Q5.Lower.GraphKit.onlyRaw Q5Bounds.Q5.Lower.GraphKit.lengths
  from Hub.GraphRank
open private Q5Bounds.Frontend.CodeInduction.Line.openAt
  from Hub.CodeForcedFinish
open private bundleRank testRank from Hub.Bundle

variable {F U : Ctx} {Γ : Assumptions F} {ι : VariableRenaming names F}
  {d h r n : Nat}

structure TestScope (Γ : Assumptions F) (ι : VariableRenaming names F) (d : Nat) : Prop where
  project : ∀ {t : Test}, t ∈ standard requests → Deduction Γ (t.statement.renameFree ι) 5961 d

namespace TestScope

theorem start : TestScope context (VariableRenaming.weaken Kind.num) 108 :=
  ⟨fun ht => test ht⟩

theorem weaken (s : TestScope Γ ι d) (p : Form F) : TestScope (p :: Γ) ι (d+1) :=
  ⟨fun ht => (s.project ht).weaken p⟩

theorem lift (s : TestScope Γ ι d) (k : Kind) :
    TestScope (liftHyps k Γ) (fun i => .there (ι i)) (d+1) := by
  constructor
  intro t ht
  have u := (s.project ht).lift k
  simp only [Formula.weakenFree, Formula.renameFree, Renaming.weakenFree, Renaming.free,
    Formula.rename, Formula.renameMapped_comp] at u ⊢
  exact u

private def args (ι : VariableRenaming names F) (τ : Actual U F) : Actual (U ++ names) F :=
  fun i => (CodeInduction.Line.extend (VariableSubstitution.of_renaming ι) U i).substituteMapped
    VariableSubstitution.boundId (fill τ)

private theorem onLeft {s : Kind} (ι : VariableRenaming names F) (i : Variable U s) :
    CodeInduction.Line.extend (VariableSubstitution.of_renaming ι) U (before names i) =
      .fvar (before F i) := by
  induction i with
  | here => rfl
  | there i ih =>
    simp only [before, CodeInduction.Line.extend, VariableSubstitution.liftFree, ih]
    rfl

private theorem onRight {s : Kind} (ι : VariableRenaming names F) (U : Ctx)
    (i : Variable names s) :
    CodeInduction.Line.extend (VariableSubstitution.of_renaming ι) U (GraphKit.after U i) =
      .fvar (GraphKit.after U (ι i)) := by
  induction U with
  | nil => rfl
  | cons k U ih =>
    simp only [GraphKit.after, CodeInduction.Line.extend, VariableSubstitution.liftFree, ih]
    rfl

private theorem first {s : Kind} (ι : VariableRenaming names F) (τ : Actual U F)
    (i : Variable U s) : args ι τ (before names i) = τ i := by
  unfold args
  rw [onLeft]
  exact fill_before τ i

private theorem last {s : Kind} (ι : VariableRenaming names F) (τ : Actual U F)
    (i : Variable names s) : args ι τ (GraphKit.after U i) = .fvar (ι i) := by
  unfold args
  rw [onRight]
  exact fill_after τ (ι i)

private theorem specialise (s : TestScope Γ ι d) (P : Form (U ++ names)) (τ : Actual U F)
    {t : Test} (ht : t ∈ standard requests) (eq : t.statement = quantify names U P) :
    Deduction Γ (P.substituteFree (args ι τ)) 5961 (d+2*U.length+1) := by
  have proof := s.project ht
  have bound := testRank bundleRank ht
  rw [eq,quantify_rank] at bound
  rw [eq,show (quantify names U P).renameFree ι =
      inst (quantify names U P) (VariableSubstitution.of_renaming ι)
      from (Formula.substituteMapped_of_renaming _ _).symm] at proof
  have applied := Q5Bounds.Frontend.CodeInduction.Line.openAt
    (p:=P) (VariableSubstitution.of_renaming ι) τ proof
  exact applied.enlarge (by omega) le_rfl

private theorem discharge {G : Ctx} {P : Form G} {α : Type} {k e : Nat}
    (is : List α) (gate : α → Gate G) (σ : Actual G F)
    (a : Deduction Γ ((guardList (is.map gate) P).substituteFree σ) k e)
    (facts : ∀ i, Deduction Γ ((gate i).test.substituteFree σ) r h) :
    Deduction Γ (P.substituteFree σ) (max k r) (max e h + is.length) := by
  induction is generalizing k e with
  | nil => exact a.enlarge (le_max_left ..) (le_max_left ..)
  | cons i is ih =>
    have step := Deduction.mp (p := (gate i).test.substituteFree σ)
      (q := (guardList (is.map gate) P).substituteFree σ) a (facts i)
    exact (ih step).enlarge (by omega) (by rw [List.length_cons]; omega)

private theorem move (s : TestScope Γ ι d) {P : Form U} {closed : ∀ _ : Variable U .cls, False}
    (ht : Test.move P closed ∈ standard requests) (ρ η : Actual U F)
    (same : ∀ i : Variable U .num, ρ i = η i)
    (edges : ∀ i : Variable U .raw, Deduction Γ (edge (.fvar (ι .here)) (ρ i) (η i)) r h) :
    Deduction Γ ((inst P ρ).iff (inst P η)) (max 5961 r)
      (max (d + 2 * (slots U).length + 1) h + (indices U).length) := by
  let σ : Actual (slots U) F := Q5Bounds.Frontend.paired ρ η
  let gate := fun i : Variable U .raw =>
    GraphKit.Gate.link (label (slots U)) (GraphKit.source U i) (GraphKit.target U i)
  have all := s.specialise
    (GraphKit.transfer P (label (slots U)) (GraphKit.source U) (GraphKit.target U)) σ ht rfl
  have linked (i : Variable U .raw) : Deduction Γ ((gate i).test.substituteFree (args ι σ)) r h := by
    change Deduction Γ (edge (args ι σ (GraphKit.after (slots U) (F:=names) .here))
      (args ι σ (before names (atSlot false i))) (args ι σ (before names (atSlot true i)))) _ _
    rw [last, first, first]
    unfold σ
    rw [Q5Bounds.Frontend.paired_at, Q5Bounds.Frontend.paired_at]
    exact edges i
  have p := discharge (P := (inst P (GraphKit.source U)).iff (inst P (GraphKit.target U)))
    (indices U) gate (args ι σ) all linked
  have left : Eq (α := Actual U F) (fun i => (GraphKit.source U i).substituteMapped
      VariableSubstitution.boundId (args ι σ)) ρ := by
    funext k i
    change args ι σ (before names (atSlot false i)) = _
    rw [first]
    unfold σ
    rw [Q5Bounds.Frontend.paired_at]
    rfl
  have right : Eq (α := Actual U F) (fun i => (GraphKit.target U i).substituteMapped
      VariableSubstitution.boundId (args ι σ)) η := by
    funext k i
    cases k with
    | cls => exact (closed i).elim
    | num =>
      change args ι σ (before names (atSlot false i)) = _
      rw [first]
      unfold σ
      rw [Q5Bounds.Frontend.paired_at]
      exact same i
    | raw =>
      change args ι σ (before names (atSlot true i)) = _
      rw [first]
      unfold σ
      rw [Q5Bounds.Frontend.paired_at]
      rfl
  change Deduction Γ (((inst P (GraphKit.source U)).substituteFree (args ι σ)).iff
    ((inst P (GraphKit.target U)).substituteFree (args ι σ))) _ _ at p
  rw [inst_subst, inst_subst, left, right] at p
  exact p

end TestScope

open ScopeTransfer (actuals)

/-- Each of the n graph edges can be proved using the local branch hypotheses. -/
theorem ambientAtScope (s : TestScope Γ ι d) (P : HF.Formula n)
    (ht : ambientTest P ∈ standard requests) (ρ η : Fin n → Raw F)
    (edges : ∀ i, Deduction Γ (edge (.fvar (ι .here)) (ρ i) (η i)) r h) :
    Deduction Γ ((CodeInduction.Line.read P ρ).iff (CodeInduction.Line.read P η))
      (max 5961 r) (max (d + 4*n + 1) h + n) := by
  have links (i : Variable (ScopeTransfer.slots n) .raw) :
      Deduction Γ (edge (.fvar (ι .here)) (actuals n ρ i) (actuals n η i)) r h := by
    clear ht P
    induction n with
    | zero => cases i
    | succ n ih =>
      cases i with
      | here => exact edges 0
      | there j => exact ih (ρ ∘ Fin.succ) (η ∘ Fin.succ) (fun a => edges a.succ) j
  have a := s.move (P:=ambientPattern P)
    (closed := fun v => Kind.noConfusion (Q5Bounds.Q5.Lower.GraphKit.onlyRaw v)) ht
    (actuals n ρ) (actuals n η)
    (fun i => Kind.noConfusion (Q5Bounds.Q5.Lower.GraphKit.onlyRaw i)) links
  obtain ⟨guards,slots⟩ := Q5Bounds.Q5.Lower.GraphKit.lengths n
  refine a.enlarge le_rfl ?_
  rw [guards,slots]
  omega

end Q5Bounds.Frontend.Source.Forcing.Realize.Critical
end
end
-- END Q5Bounds.Q5.Lower.Frontend.ForcingAmbientScope

-- BEGIN Q5Bounds.Q5.Lower.Frontend.ForcingGraphTuple
section



/-! # Transporting a whole formula along equal representatives

A single substitution in the first-order frontend gives both directions
for all the coordinates together. This includes formulas with binders.
The positions are independent even if the actual names coincide. -/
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

open private Line.read_imp from Hub.ClassCost

private def liftEq (n : Nat) : Fin n → HF.Formula (n+n) :=
  fun i => .eq (Fin.castAdd n i) (Fin.natAdd n i)

private def glued (n : Nat) := List.ofFn (liftEq n) ++ theory (n+n)

private theorem glueEnv (n : Nat) : Order.EqEnv (glued n) := by
  have e := env (n+n)
  exact ⟨List.mem_append_right _ e.r, List.mem_append_right _ e.s,
    List.mem_append_right _ e.t, List.mem_append_right _ e.m⟩

private theorem glueProof (l : RawSeparate.Laws Γ e) (ed : e ≤ d) (σ τ : Fin n → Idx F)
    (hs : ∀ i, H Γ (σ i) d) (ht : ∀ i, H Γ (τ i) d)
    (p : ∀ i, D Γ (ep (σ i) (τ i)) d) :
    S Γ (Fin.append σ τ) (glued n) d := by
  have q : ∀ i, H Γ (Fin.append σ τ i) d := by
    intro i
    induction i using Fin.addCases with
    | left i => rw [Fin.append_left]; exact hs i
    | right i => rw [Fin.append_right]; exact ht i
  refine ⟨q,?_⟩
  intro r h
  rcases List.mem_append.mp h with h|h
  · obtain ⟨i,rfl⟩ := List.mem_ofFn.mp h
    rw [liftEq,readEq]
    rw [Fin.append_left,Fin.append_right]; exact p i
  exact (init l ed _ q).facts r h

theorem changeNames (l : RawSeparate.Laws Γ e) (ed : e ≤ d)
    (P : HF.Formula n) (size : depth P ≤ 580) (σ τ : Fin n → Idx F)
    (hs : ∀ i, H Γ (σ i) d) (ht : ∀ i, H Γ (τ i) d)
    (p : ∀ i, D Γ (ep (σ i) (τ i)) d) :
    D Γ ((ambient P (nm ∘ σ)).imp (ambient P (nm ∘ τ))) (d+7100) ∧
    D Γ ((ambient P (nm ∘ τ)).imp (ambient P (nm ∘ σ))) (d+7100) := by
  have s := glueProof l ed σ τ hs ht p
  have m : ∀ i : Fin n, Pf (glued n) (.eq (Fin.castAdd n i) (Fin.natAdd n i)) 0 :=
    fun i => Force.get (List.mem_append_left _ (List.mem_ofFn.mpr ⟨i,rfl⟩))
  have a := glueEnv n
  have h := a.substitute P (size.trans (by decide)) _ _ m
  have k := a.substitute P (size.trans (by decide)) _ _ (fun i => a.symm (m i))
  have fwd := (Force.pad h (show _ ≤ 7100 by omega)).transport le_rfl s
  have rev := (Force.pad k (show _ ≤ 7100 by omega)).transport le_rfl s
  have left : (nm ∘ Fin.append σ τ) ∘ Fin.castAdd n = nm ∘ σ := by
    funext i; simp only [Function.comp_apply,Fin.append_left]
  have right : (nm ∘ Fin.append σ τ) ∘ Fin.natAdd n = nm ∘ τ := by
    funext i; simp only [Function.comp_apply,Fin.append_right]
  rw [Line.read_imp, Line.read_rename, Line.read_rename, left, right,
      Line.read_ambient,Line.read_ambient] at fwd rev
  exact ⟨fwd,rev⟩

end Q5Bounds.Frontend.SetProof.GraphCollect.Stored
end
end
-- END Q5Bounds.Q5.Lower.Frontend.ForcingGraphTuple

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeOwnerReflect
section




/-! # The rank reflection test in the scope of a fresh level owner -/
namespace Q5Bounds.Frontend.Source.Forcing.Realize.Critical.Local.Owner
open Q5Bounds.Q5 Q5Bounds.Q5.Lower GraphKit
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Uniform (inputScope)
open Proof

open GraphSetup (names)
open RawAccessibleNames (guard)
open private Q5Bounds.Q5.Lower.GraphKit.ambient_rank from Hub.GraphRank

open private bundleRank testRank from Hub.Bundle

private abbrev slot : Ctx := [.raw]
private def arg : Actual slot S := VariableSubstitution.cons top VariableSubstitution.empty
private def insertNum : Actual (.raw :: names) S :=
  VariableSubstitution.of_renaming (VariableRenaming.lift (VariableRenaming.weaken Kind.num))

private theorem one (P : Form (.raw :: names)) {t : Test}
    (h : t ∈ standard requests) (eq : t.statement = P.forallFreeTop Kind.raw) :
    Deduction (liftHyps .raw context) (inst P insertNum)
      5961 110 := by
  have d := test h
  rw [eq,weaken_forall] at d
  have a := opened d
  rw [show (P.renameFree (VariableRenaming.lift (VariableRenaming.weaken Kind.num))) =
    inst P insertNum from (Formula.substituteMapped_of_renaming _ P).symm] at a
  have same : formulaRank (inst P insertNum) = formulaRank P := formulaRank_subst P _
  rw [same] at a
  have bound := testRank bundleRank h
  rw [eq,formulaRank_all] at bound
  exact a.enlarge (max_le le_rfl (bound.trans (by decide))) le_rfl

private theorem liftLaw (P : Form Two) :
    inst (graphLaw (cutAt slot) P (single slot)) insertNum = graphLaw (old cutoff) P arg := by
  change ((existence P (single slot)).substituteFree insertNum).imp
    (inst (bounded (cutAt slot) (pullNext P (single slot))) insertNum) = _
  unfold existence bounded
  rw [inst_subst,subst_exists _ insertNum]
  change (inst (P.existsFreeTop Kind.raw) _).imp
    (((below top (old (old cutoff))).conj
    ((pullNext P (single slot)).substituteFree
      (VariableSubstitution.liftFree Kind.raw insertNum))).existsFreeTop Kind.raw) = _
  unfold pullNext
  rw [inst_subst]
  refine congrArg₂ Formula.imp ?_ (congrArg (Formula.existsFreeTop (σ := language) Kind.raw)
    (congrArg₂ Formula.conj rfl ?_))
  · apply congrArg (fun t : Actual slot S => inst (P.existsFreeTop Kind.raw) t)
    funext _ i
    cases i with
    | here => rfl
    | there j => cases j
  · apply congrArg (fun t : Actual Two B => inst P t)
    funext _ i
    cases i with
    | here => rfl
    | there j => cases j with
      | here => rfl
      | there k => cases k

abbrev value (P : HF.Formula 2) := ambient P (SetArithmetic.two (top : Raw B) (old top))
abbrev witness (P : HF.Formula 2) := evidence (guard top) (value P)
abbrev reflected (P : HF.Formula 2) : Form S :=
  ((witness P).existsFreeTop Kind.raw).imp (bounded (old cutoff) (witness P))

private theorem reflectedEq (P : HF.Formula 2) :
    graphLaw (old cutoff) (counterexample (.imp P .bot)) arg = reflected P := by
  have step : pullNext (counterexample (.imp P .bot)) arg = witness P := by
    unfold counterexample pullNext
    let t : Actual (.raw :: ScopeTransfer.slots 1) B :=
      VariableSubstitution.liftFree Kind.raw arg
    refine congrArg₂ Formula.conj (subst_guard top t) (congrArg Formula.neg ?_)
    change inst (ambientPattern (.imp P .bot)) t = _
    erw [ambientPattern,substAmbient,ambient,ambient]
    refine congrArg (fun ρ => (ambient P ρ).imp .falsum) ?_
    exact funext (Fin.cases rfl fun i => Fin.cases rfl (fun j => nomatch j) i)
  erw [graphLaw,existence,subst_exists,step]

theorem reflectAtOwner (P : HF.Formula 2) (ht : failureTest (.imp P .bot) ∈ standard requests) :
    Deduction (liftHyps .raw context) (low.imp (reflected P)) 5961 110 := by
  have d := one (reflect (counterexample (.imp P .bot)) (cutAt slot) (single slot)) ht rfl
  change Deduction (liftHyps .raw context)
    (low.imp (inst (graphLaw (cutAt slot) (counterexample (.imp P .bot)) (single slot)) insertNum))
    5961 110 at d
  erw [liftLaw (counterexample (.imp P .bot)),reflectedEq] at d
  exact d

end Q5Bounds.Frontend.Source.Forcing.Realize.Critical.Local.Owner
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeOwnerReflect

-- BEGIN Q5Bounds.Q5.Lower.Frontend.ForcingGraphReflectBase
section




/-! # Reflection at the literal graph domain

Every registered reflection test has one old parameter. Apply the
corresponding unary test at the cutoff before choosing a parameter,
then keep it together with the description of the domain through
the two new declarations and subsequent row openings.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Reflect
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
open Compose (atRaw rConj rIff rImp)
open GraphKit (ambient depth)
open ForcedFinish.Link.Accept.Natural (ambientCost)
open ForcedFinish.Link (both quantified)
open VonNeumannArithmetic (entry)
open Force (K)
variable {F : Ctx} {Γ : Assumptions F} {G : Ctx} {k d e n : Nat}
  {x y z u v w t p a b : Idx F} {g : C F}

open RawCollect (guardRank)
open private fwd from Hub.CodeCoordBase

open private Stored.grow Stored.rawParts from Hub.ForcingGraphEntrySet

open RawUnion (lower)
open private Q5Bounds.Frontend.Sets.rename_exists from Q5Bounds.Frontend.Sets

open Stored

open SetArithmetic (two)
open Source.Forcing.Realize (tests)
variable {P : HF.Formula 2} {r : Idx F}

open GraphKit (Clause failureTest standard)
open Uniform (inputScope)

def value (P : HF.Formula 2) (y x : Idx F) := ambient P (two (nm y) (nm x))
def condition (P : HF.Formula 2) (x : Idx F) : Form (.raw :: F) :=
  Local.evidence (guard top) (value P .here (up x))
def atInput (P : HF.Formula 2) (r x : Idx F) : Form F :=
  ((condition P x).existsFreeTop Kind.raw).imp
    (((lower .here (up r)).conj (condition P x)).existsFreeTop Kind.raw)
def everyInput (P : HF.Formula 2) (r : Idx F) : Form F :=
  ((lower .here (up r)).imp (atInput P (up r) .here)).forallFreeTop Kind.raw

theorem valueRank (h : depth P ≤ 574) (y x : Idx F) : formulaRank (value P y x) ≤ 2400 :=
  (ambientCost P _).trans ((Nat.add_le_add_left (Nat.mul_le_mul_left 4 h) _).trans (by decide))

theorem rValue (φ : VariableRenaming F G) (P : HF.Formula 2) (y x : Idx F) :
    (value P y x).renameFree φ = value P (φ y) (φ x) := by
  refine Eq.trans (Formula.substituteMapped_of_renaming φ (value P y x)).symm ?_
  change inst (ambient P (two (nm y) (nm x))) (VariableSubstitution.of_renaming φ) = _
  rw [Local.substAmbient]
  exact congrArg (ambient P) (funext (Fin.cases rfl (Fin.cases rfl fun i => i.elim0)))

theorem rCond (φ : VariableRenaming F G) (P : HF.Formula 2) (x : Idx F) :
    (condition P x).renameFree (VariableRenaming.lift φ) = condition P (φ x) := by
  simp only [condition,Local.evidence,rConj]
  exact congrArg₂ Formula.conj rfl (congrArg Formula.neg
    (congrArg₂ Formula.imp (rValue (VariableRenaming.lift φ) P .here (up x)) rfl))

theorem rAt (φ : VariableRenaming F G) (P : HF.Formula 2) (r x : Idx F) :
    (atInput P r x).renameFree φ = atInput P (φ r) (φ x) := by
  simp only [atInput,rImp,Q5Bounds.Frontend.Sets.rename_exists,rConj]
  rw [rCond φ P x]; rfl

theorem rEvery (φ : VariableRenaming F G) (P : HF.Formula 2) (r : Idx F) :
    (everyInput P r).renameFree φ = everyInput P (φ r) := by
  rw [everyInput,rename_forall,rImp,rAt]; rfl

theorem lowerRank (x y : Idx F) : formulaRank (lower x y) = 0 := rfl

theorem atRank (h : depth P ≤ 574) (r x : Idx F) :
    formulaRank (atInput P r x) ≤ 2450 := by
  have u := valueRank h (.here : Idx (.raw :: F)) (up x)
  simp only [atInput,condition,Local.evidence,formulaRank,formulaRank_ex,sortRank,guardRank,lowerRank]
  omega

theorem eachRank (h : depth P ≤ 574) (r : Idx F) :
    formulaRank (everyInput P r) ≤ 2470 := by
  have u := atRank h (up r) .here
  simp only [everyInput,formulaRank_all,formulaRank,lowerRank]
  omega

def right : Idx inputScope := .there (.there (.there .here))

theorem fromTest (h : depth P ≤ 574) (c : failureTest (.imp P .bot) ∈ standard requests) :
    D context (everyInput P right) 118 := by
  have v : Deduction (liftHyps .raw context)
      ((lower .here (up right)).imp (atInput P (up right) .here)) 5961 110 :=
    Local.Owner.reflectAtOwner P c
  apply v.allI.enlarge _ (by decide)
  have q := atRank h (up right) .here
  simp only [formulaRank,lowerRank,K]
  omega

structure Context (Γ : Assumptions F) (P : HF.Formula 2) (g : C F)
    (a b r : Idx F) (d : Nat) : Prop where
  graph : Lowering Γ g a b d
  size : depth P ≤ 574
  region : D Γ (Stored.sectionRule a r) (d+8)
  test : D Γ (everyInput P r) (d+130)
  live : H Γ b (d+8)

theorem Context.weaken (c : Context Γ P g a b r d) (q : Form F) :
    Context (q::Γ) P g a b r (d+1) :=
  ⟨c.graph.weaken q,c.size,c.region.weaken q,c.test.weaken q,c.live.weaken q⟩

theorem Context.lift (c : Context Γ P g a b r d) :
    Context (liftHyps .raw Γ) P (up g) (up a) (up b) (up r) (d+1) := by
  have h := c.region.lift .raw
  have p := c.test.lift .raw
  rw [Stored.sectionRule,weaken_forall] at h
  rw [Compose.weaken,rEvery] at p
  exact ⟨c.graph.lift,c.size,h,p,c.live.lift .raw⟩

theorem fromDomain (h : depth P ≤ 574) (c : failureTest (.imp P .bot) ∈ standard requests) :
    Context opened P (up classKey) (up .here) .here (up (up right)) 0 := by
  have p := fromTest h c
  have t := p.lift .raw
  rw [Compose.weaken,rEvery] at t
  have u := (t.weaken Local.GraphDomain.packet).lift .raw
  rw [Compose.weaken,rEvery] at u
  have v : Deduction Local.GraphDomain.scope Local.GraphDomain.packet 0 0 := .hyp .here
  have w : D Local.GraphDomain.scope (Stored.sectionRule .here (up right)) 3 :=
    v.left.enlarge (by decide +kernel) (by decide)
  have w' := w.lift .raw
  rw [Stored.sectionRule,weaken_forall] at w'
  have z : Deduction opened (roster classKey .here) 0 0 := .hyp .here
  refine ⟨loweringOpened,h,Stored.grow (w'.weaken _),Stored.grow (u.weaken _),?_⟩
  apply z.left.enlarge _ (by decide)
  have j := rosterRank classKey .here
  change max 0 (formulaRank ((roster classKey .here).imp (guard top))) ≤ K
  rw [formulaRank,guardRank]; unfold K; omega

theorem Context.describe (c : Context Γ P g a b r d) (ed : d ≤ 50) (x : Idx F) :
    D Γ ((lit x a).iff ((lower x r).conj (guard (nm x)))) 100 := by
  have h := c.region
  unfold Stored.sectionRule at h
  have v := h.allE (nm x)
  rw [atRaw,rIff,rConj] at v
  apply v.enlarge (of_decide_eq_true rfl)
  omega

theorem Context.raw (c : Context Γ P g a b r d) (ed : d ≤ 50)
    (s : D Γ (lower x r) 30100) : D Γ (atInput P r x) 30110 := by
  have h := c.test
  unfold everyInput at h
  have v := h.allE (nm x)
  rw [atRaw,rImp,rAt] at v
  apply (v.mp s).enlarge _ (by omega)
  have k := atRank c.size (up r) .here
  simp only [formulaRank,lowerRank,K]; omega

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Reflect
end
end
-- END Q5Bounds.Q5.Lower.Frontend.ForcingGraphReflectBase

-- BEGIN Q5Bounds.Q5.Lower.Frontend.ForcingGraphReflectLiteral
section


noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Reflect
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

open private Stored.grow Stored.rawParts from Hub.ForcingGraphEntrySet

open RawUnion (lower)
open private Q5Bounds.Frontend.Sets.rename_exists from Q5Bounds.Frontend.Sets

open Stored

open SetArithmetic (two)
open Source.Forcing.Realize (tests)
variable {P : HF.Formula 2} {r : Idx F}

/-! The witness returned below the cutoff belongs to the domain literally. -/

def ask (P : HF.Formula 2) (x : Idx F) : Form F :=
  quantified (value P .here (up x))
def answer (P : HF.Formula 2) (b x : Idx F) : Form F :=
  quantified (both (imageOf (up b) .here) (value P .here (up x)))
def gateway (r b : Idx F) : Form F :=
  ((lower .here (up r)).imp ((guard top).imp
    (imageOf (up b) .here))).forallFreeTop Kind.raw

theorem answerRank (h : depth P ≤ 574) (b x : Idx F) :
    formulaRank (answer P b x) ≤ 2500 := by
  have a := valueRank h (.here : Idx (.raw :: F)) (up x)
  have m := imageRank (up b) .here
  simp only [answer,quantified,both,formulaRank,formulaRank_all,guardRank]
  omega

theorem askRank (h : depth P ≤ 574) (x : Idx F) :
    formulaRank (ask P x) ≤ 2500 := by
  have a := valueRank h (.here : Idx (.raw :: F)) (up x)
  simp only [ask,quantified,formulaRank,formulaRank_all,guardRank]
  omega

theorem Context.entry (c : Context Γ P g a b r d) (ed : d ≤ 40) : D Γ (gateway r b) 50210 := by
  let q := lower (.here : Idx (.raw :: F)) (up r)
  let Δ := guard top :: q :: liftHyps .raw Γ
  have h := (c.lift.weaken q).weaken (guard top)
  have m : Deduction Δ q 0 0 := .hyp (.there .here)
  have t : Deduction Δ (guard top) 0 0 := .hyp .here
  have u : D Δ (lit .here (up a)) 200 := by
    apply ((h.describe (by omega) .here).backward.mp (m.andI t)).enlarge _ (by decide)
    simp only [q,formulaRank,guardRank,litRank,lowerRank,K]; omega
  have y : H Δ .here 100 := t.enlarge (by decide) (by decide)
  have e := reflexive (d:=29000) h.graph.m.l (by omega) (Stored.grow y)
  have out := literalImage (z:=.here) (t:=.here) h.graph (by omega)
    (Stored.grow y) (Stored.grow u) (Stored.grow e)
  apply out.intro.intro.allI.enlarge _ (by decide)
  have i := imageRank (up b) .here
  simp only [formulaRank,q,guardRank,lowerRank,K]
  omega

theorem Context.atLiteral (c : Context Γ P g a b r d) (ed : d ≤ 40)
    (lt : D Γ (lit x a) 30000) (yes : D Γ (ask P x) 40000) :
    D Γ (answer P b x) 50300 := by
  have small : D Γ (lower x r) 30100 := by
    apply ((fwd (c.describe (by omega) x) |>.mp lt).left).enlarge _ (by decide)
    simp only [formulaRank,lowerRank,guardRank,litRank,K]; omega
  have i : formulaRank (guard (top : Raw (.raw::F))) ≤ 3000 :=
    (guardRank _).le.trans (by decide)
  have j : formulaRank (value P (.here : Idx (.raw::F)) (up x)) ≤ 3000 :=
    (valueRank c.size ..).trans (by decide)
  have u := (c.raw (by omega) small).mp ((Local.packCost (Γ:=Γ) i j).mp yes)
  let L := gateway r b
  have g₀ : Deduction (L::Γ) L 3000 0 := (Deduction.hyp .here).enlarge (by decide) le_rfl
  have v := Local.sendCost (Γ:=L::Γ) i j
    ((lowerRank (.here : Idx (.raw::F)) (up r)).le.trans (by decide))
    ((imageRank (up b) .here).trans (by decide))
    g₀
  have out : D (L::Γ) (answer P b x) 40010 := by
    apply (v.mp (u.weaken _)).enlarge <;> decide
  apply ((c.entry (by omega)).cut out).enlarge _ (by decide)
  have n₁ := answerRank c.size b x
  have n₂ := imageRank (up b) .here
  simp only [formulaRank,gateway,formulaRank_all,guardRank,lowerRank,K]
  omega

/-! Transport the existential statements before exposing their witnesses. -/
open GraphKit (depth_ex depth_rename depth_and)
open VonNeumannArithmetic (andF ex)
open SetArithmetic (rename)


def ticket (P : HF.Formula 2) : HF.Formula 2 :=
  ex (andF (ex (entry 3 1 0)) (rename (two 0 1) P))

private theorem ticketCost (size : depth P ≤ 574) : depth (ticket P) ≤ 580 := by
  have q : depth (entry 3 1 0 : HF.Formula 4) = 24 := rfl
  rw [ticket,depth_ex,depth_and,depth_ex,q,depth_rename]
  omega

theorem readAsk (P : HF.Formula 2) (x : Idx F) :
    ambient (ex P) (nm ∘ (fun _ : Fin 1 => x)) = ask P x := by
  rw [Stored.readExists]
  exact congrArg quantified (congrArg (ambient P) (funext
    (Fin.cases rfl (Fin.cases rfl fun i => i.elim0))))

theorem readDomain (σ : Fin n → Idx F) (i j : Fin n) :
    ambient (ex (entry i.succ j.succ 0)) (nm ∘ σ) = imageOf (σ i) (σ j) := by
  rw [Stored.readExists,readEntry]
  rfl

theorem readBoth (P Q : HF.Formula n) (σ : Fin n → Idx F) :
    ambient (andF P Q) (nm ∘ σ) = both (ambient P (nm ∘ σ)) (ambient Q (nm ∘ σ)) := rfl

theorem readTicket (P : HF.Formula 2) (x b : Idx F) :
    ambient (ticket P) (nm ∘ two x b) = answer P b x := by
  rw [ticket,Stored.readExists,readBoth,Local.ambientRename]
  rw [show (3 : Fin 4) = Fin.succ 2 from rfl, show (1 : Fin 4) = Fin.succ 0 from rfl,readDomain]
  apply congrArg quantified
  refine congrArg₂ both rfl (congrArg (ambient P) ?_)
  exact funext (Fin.cases rfl (Fin.cases rfl fun i => i.elim0))

theorem Context.switch (c : Context Γ P g a b r d) (ed : d ≤ 40)
    (hx : H Γ x 30100) (hu : H Γ u 30100) (same : D Γ (ep x u) 30100)
    (lt : D Γ (lit u a) 30000) (yes : D Γ (ask P x) 1000) :
    D Γ (answer P b x) 50400 := by
  have fwd := (changeNames (d:=30100) c.graph.m.l (by omega)
    (ex P) (by rw [depth_ex]; have := c.size; omega) (fun _ : Fin 1 => x) (fun _ => u)
    (fun _ => hx) (fun _ => hu) (fun _ => same)).1
  rw [readAsk,readAsk] at fwd
  have witness := c.atLiteral ed lt ((fwd.mp yes).enlarge (by simp) (by decide))
  have hb : H Γ b 30100 := Stored.grow c.live (by omega)
  have refl := reflexive c.graph.m.l (by omega) hb
  have rev := (changeNames (d:=30200) c.graph.m.l (by omega) (ticket P) (ticketCost c.size)
    (two x b) (two u b)
    (Fin.cases (Stored.grow hx) (Fin.cases (Stored.grow hb) fun i => i.elim0))
    (Fin.cases (Stored.grow hu) (Fin.cases (Stored.grow hb) fun i => i.elim0))
    (Fin.cases (Stored.grow same) (Fin.cases (Stored.grow refl) fun i => i.elim0))).2
  rw [readTicket,readTicket] at rev
  exact (rev.mp witness).enlarge (by simp) (by decide)

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Reflect
end
end
-- END Q5Bounds.Q5.Lower.Frontend.ForcingGraphReflectLiteral

-- BEGIN Q5Bounds.Q5.Lower.Frontend.ForcingGraphReflect
section



noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Reflect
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

open private Stored.grow Stored.rawParts from Hub.ForcingGraphEntrySet

open RawUnion (lower)
open private Q5Bounds.Frontend.Sets.rename_exists from Q5Bounds.Frontend.Sets

open Stored

open SetArithmetic (two)
open Source.Forcing.Realize (tests)
variable {P : HF.Formula 2} {r : Idx F}

open VonNeumannArithmetic (andF ex)
open SetArithmetic (rename)
open GraphKit (Clause)

/-! Open a graph row to find a literal representative and transfer the two existential formulas. -/

open private Stored.sourceLive from Hub.ForcingGraphEntrySet

theorem rAsk (φ : VariableRenaming F G) (P : HF.Formula 2) (x : Idx F) :
    (ask P x).renameFree φ = ask P (φ x) := by
  rw [ask,quantified,rImp,rename_forall,rImp,rImp,rValue]; rfl

theorem rAnswer (φ : VariableRenaming F G) (P : HF.Formula 2) (b x : Idx F) :
    (answer P b x).renameFree φ = answer P (φ b) (φ x) := by
  rw [answer,quantified,rImp,rename_forall,rImp,rImp,both,rImp,rImp,rImp,rImage,rValue]; rfl

theorem Context.row (c : Context Γ P g a b r d) (ed : d ≤ 30)
    (hx : H Γ x 100) (yes : D Γ (ask P x) 1000)
    (r₀ : D Γ (Stored.raw g a x y u v) 0) : D Γ (answer P b x) 50400 := by
  have lt := (splitBoth r₀ ((rankRaw ..).trans (by decide))).1
  have hu := Stored.sourceLive c.graph.m (by omega) (Stored.grow r₀)
  have same := (Stored.rawParts (Stored.grow r₀)).2.2.1
  exact c.switch (by omega) (Stored.grow hx) hu same (Stored.grow lt) yes

theorem Context.ofStored (c : Context Γ P g a b r d) (ed : d ≤ 20)
    (hx : H Γ x 10) (yes : D Γ (ask P x) 10)
    (s : D Γ (stored g a x y) 50050) : D Γ (answer P b x) 50408 := by
  refine useRowWide (P:=answer P b x) (e:=50400) s ((answerRank c.size ..).trans (by decide)) ?_
  have i := inRow yes g a x y
  simp only [Compose.weaken,rAsk] at i
  simp only [Compose.weaken,rAnswer]
  exact Context.row (x:=twice x) (y:=twice y) (u:=xSlot F) (v:=.here)
    ((c.lift.weaken (sourceBody g a x y)).lift.weaken (rowBody g a x y)) (by omega)
    (Stored.grow (inRow hx g a x y)) (Stored.grow i)
    ((Deduction.hyp .here).enlarge (by decide) le_rfl)

theorem Context.ofImage (c : Context Γ P g a b r d) (ed : d ≤ 10)
    (hx : H Γ x 0) (yes : D Γ (ask P x) 0)
    (m : D Γ (imageOf b x) 100) : D Γ (answer P b x) 50500 := by
  let q := J (up b) (up x) .here
  let Δ := q :: guard top :: liftHyps .raw Γ
  have h := (c.lift.weaken (guard top)).weaken q
  have i : H Δ (up x) 10 := Stored.grow (((hx.lift .raw).weaken _).weaken _)
  have j : H Δ .here 100 := (Deduction.hyp (.there .here)).enlarge (by decide) (by decide)
  have t := toStored (Stored.grow h.graph.lawProof (by omega)) (Stored.grow i) j
    ((Deduction.hyp .here).enlarge (by decide) (by decide))
  have u : D Δ ((answer P b x).weakenFree Kind.raw) 50408 := by
    have y := ((yes.lift .raw).weaken (guard top)).weaken q
    rw [Compose.weaken,rAsk] at y
    rw [Compose.weaken,rAnswer]
    exact h.ofStored (by omega) i (Stored.grow y) t
  have e : formulaRank q ≤ 150 := rankJ ..
  apply (ForcedFinish.Link.useBlock 1 q (answer P b x) (Γ:=Γ) (k:=K)
    (by decide) ((Nat.add_le_add_right (Nat.add_le_add_right e 20) 8).trans (by decide))
    ((Nat.add_le_add_right (answerRank c.size ..) 20).trans (by decide)) m u).enlarge le_rfl (by decide)

/-! Recover the graph clause in its original syntax and discharge the guarded assumptions. -/

open private Clause.slot Clause.reflectLaw from Hub.LogicCost

open private Stored.guardedForall Stored.fresh Stored.readAll Stored.readImp
  from Q5Bounds.Q5.Lower.Frontend.ForcingGraphFunction
open private ForcedFinish.Link.Convert.get from Hub.CodeRootPairOrder

private theorem exactLaw (P : HF.Formula 2) :
    Clause.law (.reflect P) =
      .all (.imp (andF (ex (entry 2 1 0)) (.imp .bot .bot))
        (.imp (ex (rename (two 0 1) P)) (ticket P))) := by
  have a : Fin.cases (0 : Fin 3) (Fin.succ ∘ Clause.slot (k:=1) 1) = two (0 : Fin 3) 1 :=
    funext (Fin.cases rfl (Fin.cases rfl fun i => i.elim0))
  simp only [Clause.law,Clause.reflectLaw,a]
  rfl

private def marked (b x : Idx F) : Form F :=
  both (imageOf b x) (Formula.falsum.imp .falsum)

private theorem readReflect (P : HF.Formula 2) (b : Idx F) :
    atGraph b (Clause.reflect P).law = Stored.guardedForall
      ((marked (up b) .here).imp ((ask P .here).imp (answer P (up b) .here))) := by
  have k : Stored.fresh (fun _ : Fin 1 => b) = two .here (up b) :=
    funext (Fin.cases rfl (Fin.cases rfl fun i => i.elim0))
  rw [atGraph,show (fun _ : Fin 1 => nm b) = nm ∘ (fun _ : Fin 1 => b) from rfl]
  rw [exactLaw,Stored.readAll,k,Stored.readImp,readBoth,Stored.readImp,Stored.readImp,readTicket]
  rw [show (2 : Fin 3) = Fin.succ 1 from rfl,show (1 : Fin 3) = Fin.succ 0 from rfl,
    readDomain,Stored.readExists,Local.ambientRename]
  apply congrArg Stored.guardedForall
  refine congrArg₂ Formula.imp rfl (congrArg₂ Formula.imp ?_ rfl)
  exact congrArg quantified (congrArg (ambient P)
    (funext (Fin.cases rfl (Fin.cases rfl fun i => i.elim0))))

theorem Context.conclude (c : Context Γ P g a b r 0) :
    D Γ (atGraph b (Clause.reflect P).law) 50600 := by
  let m := marked (up b) .here
  let q := ask P (.here : Idx (.raw::F))
  let Δ := q :: m :: guard top :: liftHyps .raw Γ
  have i := imageRank (up b) .here
  have r₀ : formulaRank m + 16 ≤ K := by
    simp only [m,marked,both,formulaRank,K]; omega
  have z : D Δ m 0 := (Deduction.hyp (.there .here)).enlarge (by decide) le_rfl
  have h := (ForcedFinish.Link.Convert.get r₀ z).1
  have ctx := ((c.lift.weaken (guard top)).weaken m).weaken q
  have v := ctx.ofImage (x:=.here) (by decide)
    ((Deduction.hyp (.there (.there .here))).enlarge (by decide) le_rfl)
    ((Deduction.hyp .here).enlarge (by decide) le_rfl)
    (Stored.grow h)
  rw [readReflect]
  apply v.intro.intro.intro.allI.enlarge _ (by decide)
  have iq : formulaRank q ≤ 2500 := askRank c.size _
  have ia := answerRank c.size (up b) .here
  simp only [formulaRank,guardRank,K]
  unfold K at r₀; omega

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Reflect
namespace Q5Bounds.Frontend.SetProof.GraphCollect.Assemble
open Q5Bounds.Q5.Lower LaverWA0 Source.Forcing.Realize
open GraphKit (Clause depth failureTest standard)
open Stored (D)

theorem reflectVia {P : HF.Formula 2} (s : depth P ≤ 574)
    (h : failureTest (.imp P .bot) ∈ standard Critical.requests) :
    D opened (atGraph .here (Clause.reflect P).law) 50600 :=
  (Reflect.fromDomain s h).conclude

theorem reflectLaw {P : HF.Formula 2} (hc : Clause.reflect P ∈ tests.clauses) :
    D opened (atGraph .here (Clause.reflect P).law) allowance :=
  (reflectVia (P:=P) ((fits.clauses _ hc).1.trans (by decide)) (Critical.inNames hc)).enlarge
    le_rfl (by decide)

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble
end
end
-- END Q5Bounds.Q5.Lower.Frontend.ForcingGraphReflect

-- BEGIN Q5Bounds.Q5.Lower.Frontend.ForcingGraphAlong
section


/-! # Transfer at the literal representatives of a tuple of stored edges -/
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

open Source.Forcing.Realize (tests)
open GraphKit (Clause standard ambientTest)
open GraphSetup (names)
variable {ι : VariableRenaming names F}

open private sourceLive from Hub.ForcingGraphEntrySet
open private rawParts from Hub.ForcingGraphEntrySet
open private fwd from Hub.CodeCoordBase

private theorem bridge {X Y U V : Form F}
    (x : formulaRank X ≤ 2400) (y : formulaRank Y ≤ 2400)
    (_u : formulaRank U ≤ 2400) (_v : formulaRank V ≤ 2400)
    (left : D Γ (X.imp U) 37200) (middle : D Γ (U.imp V) 31000)
    (right : D Γ (V.imp Y) 37200) : D Γ (X.imp Y) 37500 := by
  have t := (((right.weaken X).mp ((middle.weaken X).mp
    ((left.weaken X).mp (Deduction.hyp .here)))).intro)
  apply t.enlarge _ (by decide)
  simp only [formulaRank,K]; omega

/-- There is no requirement that a chosen quotient representative be
literally small. The raw row contains an edge at equivalent names. -/
theorem along (P : HF.Formula n) (arity : n ≤ 6) (size : depth P ≤ 580)
    (hc : ambientTest P ∈ standard requests)
    (w : Moves Γ (ι .here) a d) (hd : d ≤ 100)
    (s : TestScope Γ ι (112+d)) (x y : Fin n → Idx F)
    (hx : ∀ i, H Γ (x i) 30100) (hy : ∀ i, H Γ (y i) 30100)
    (rows : ∀ i, ∃ u v, D Γ (raw (ι .here) a (x i) (y i) u v) 30000) :
    D Γ ((ambient P (nm ∘ x)).imp (ambient P (nm ∘ y))) 37500 ∧
    D Γ ((ambient P (nm ∘ y)).imp (ambient P (nm ∘ x))) 37500 := by
  choose u v r using rows
  have hu := fun i => sourceLive w hd (r i)
  have pair := fun i => rawParts (r i)
  have h₁ := changeNames w.l (d:=30100) (by omega) P size x u hx hu
    (fun i => (pair i).2.2.1)
  have h₂ := changeNames w.l (d:=30100) (by omega) P size y v hy
    (fun i => (pair i).2.1) (fun i => (pair i).2.2.2)
  have eq := ambientAtScope s P hc (nm ∘ u) (nm ∘ v) (fun i => (pair i).1)
  rw [Line.read_ambient,Line.read_ambient] at eq
  have cost (σ : Fin n → Idx F) : formulaRank (ambient P (nm ∘ σ)) ≤ 2400 :=
    (ambientCost ..).trans (by omega)
  refine ⟨bridge (cost x) (cost y) (cost u) (cost v) h₁.1
    ((fwd eq).enlarge ?_ (by omega)) h₂.2,
    bridge (cost y) (cost x) (cost v) (cost u) h₂.1
    (eq.backward.enlarge ?_ (by omega)) h₁.2⟩ <;>
    have := cost u <;> have := cost v <;> simp only [formulaRank,K] <;> omega

end Q5Bounds.Frontend.SetProof.GraphCollect.Stored
end
end
-- END Q5Bounds.Q5.Lower.Frontend.ForcingGraphAlong

-- BEGIN Q5Bounds.Q5.Lower.Frontend.ForcingGraphMoveLaw
section



/-! # Moving formulas with several graph parameters -/

noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect.Assemble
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
open GraphKit (ambient depth Clause)
open ForcedFinish.Link.Accept.Natural (ambientCost)
open ForcedFinish.Link (both)
open VonNeumannArithmetic (entry andF)
open Force (K)
open Stored (H D Moves J law)
open RawCollect (guardRank)
open GraphSetup (names)
open private Clause.keep Clause.slot Clause.block Clause.depth_block Clause.each
  from Hub.LogicCost
variable {F : Ctx} {Γ : Assumptions F} {d h k n : Nat}
  {ι : VariableRenaming names F} {a b : Idx F}

/-! ## The graph and its scope below the move clause's binders -/

/-- Two blocks of six quantifiers cost 24 scope extensions.
Opening the tuple of edges consumes one more. -/
def MoveBody (P : HF.Formula n) : Prop :=
  ∀ {F : Ctx} {Γ : Assumptions F} {ι : VariableRenaming names F} {a b : Idx F} {d : Nat},
    Moves Γ (ι .here) a d → d ≤ 30 → TestScope Γ ι (112+d) →
    D Γ (Stored.law (ι .here) a b) 50100 → ∀ x y : Fin n → Idx F,
    (∀ i, H Γ (x i) 1000) → (∀ i, H Γ (y i) 1000) → (∀ i, D Γ (J b (x i) (y i)) 1000) →
    D Γ ((ambient P (nm ∘ x)).imp (ambient P (nm ∘ y))) (2^253) ∧
    D Γ ((ambient P (nm ∘ y)).imp (ambient P (nm ∘ x))) (2^253)

structure World (Γ : Assumptions F) (ι : VariableRenaming names F) (a b : Idx F) (d : Nat) :
    Prop where
  moves : Moves Γ (ι .here) a d
  scope : TestScope Γ ι (112+d)
  record : D Γ (Stored.law (ι .here) a b) (50010+d)

theorem World.weaken (w : World Γ ι a b d) (q : Form F) :
    World (q::Γ) ι a b (d+1) :=
  ⟨w.moves.weaken q,w.scope.weaken q,w.record.weaken q⟩

theorem World.lift (w : World Γ ι a b d) :
    World (liftHyps .raw Γ) (fun i => .there (ι i)) (up a) (up b) (d+1) :=
  ⟨w.moves.lift,w.scope.lift .raw,Stored.liftLaw w.record⟩

abbrev initial : VariableRenaming names (.raw :: .raw :: Uniform.inputScope) :=
  fun i => .there (.there (.there i))

theorem World.start : World opened initial (up .here) .here 0 :=
  ⟨Stored.movesOpened,(((TestScope.start.lift .raw).weaken Local.GraphDomain.packet).lift .raw).weaken
    (roster classKey .here),Stored.entryLaw⟩

/-! ## Closing a tuple of guarded variables

The graph index survives the whole tuple. Every variable in the
resulting environment, old or new, is still accompanied by its guard.
-/

section
open private Stored.guardedForall Stored.readAll Stored.fresh
  from Q5Bounds.Q5.Lower.Frontend.ForcingGraphFunction

private theorem moreLive (σ : Fin k → Idx F)
    (live : ∀ i, H Γ (σ i) (100+d)) :
    ∀ i, H (guard top :: liftHyps .raw Γ) (Stored.fresh σ i) (100+(d+2)) := by
  intro i
  induction i using Fin.cases with
  | zero => exact (Deduction.hyp .here).enlarge (Nat.zero_le _) (Nat.zero_le _)
  | succ j => exact (((live j).lift .raw).weaken _).enlarge le_rfl (by omega)

private theorem guarded (P : HF.Formula (k+1)) (σ : Fin k → Idx F)
    (size : depth P ≤ 690)
    (r : D (guard top :: liftHyps .raw Γ) (ambient P (nm ∘ Stored.fresh σ)) h) :
    D Γ (ambient (.all P) (nm ∘ σ)) (h+2) := by
  rw [Stored.readAll]
  apply r.intro.allI.enlarge _ le_rfl
  have s := ambientCost P (nm ∘ Stored.fresh σ)
  simp only [formulaRank,guardRank,K]
  omega

theorem World.blocks (w : World Γ ι a b d)
    (σ : Fin k → Idx F) (r : Fin k) (graph : σ r = b)
    (live : ∀ i, H Γ (σ i) (100+d)) (P : HF.Formula (k+n)) (size : depth P + n ≤ 690)
    (body : ∀ {G : Ctx} {Δ : Assumptions G} {ι' : VariableRenaming names G}
        {a' b' : Idx G} {e : Nat}, World Δ ι' a' b' e → e = d+2*n →
        ∀ τ : Fin (k+n) → Idx G, τ (Clause.keep n r) = b' →
          (∀ i, H Δ (τ i) (100+e)) → D Δ (ambient P (nm ∘ τ)) h) :
    D Γ (ambient (Clause.block n P) (nm ∘ σ)) (h+2*n) := by
  induction n generalizing h with
  | zero => exact body w rfl σ graph live
  | succ n ih =>
    rw [Clause.block]
    refine (ih (h:=h+2) (.all P) (by rw [depth];omega) ?_).enlarge le_rfl (by omega)
    intro G Δ ι' a' b' e t eq τ atGraph guards
    refine guarded P τ (by omega) (body (t.lift.weaken (guard top)) (by omega)
      (Stored.fresh τ) ?_ (moreLive τ guards))
    exact congrArg up atGraph
end

/-! ## Decomposing a tuple of entries in the stored graph -/

section
open private ForcedFinish.Link.Convert.get from Hub.CodeRootPairOrder
open GraphKit (depth_and depth_rename)

private theorem splitTuple (P : Fin n → HF.Formula k) (σ : Fin k → Idx F)
    (sz : depth (Clause.each P) ≤ 690)
    (t : D Γ (ambient (Clause.each P) (nm ∘ σ)) d) :
    ∀ i, D Γ (ambient (P i) (nm ∘ σ)) (d+8*n) := by
  induction n generalizing d with
  | zero => exact fun i => i.elim0
  | succ n ih =>
    have rank := ambientCost (Clause.each P) (nm ∘ σ)
    have room : formulaRank (ambient (Clause.each P) (nm ∘ σ)) + 16 ≤ K := by
      unfold K; omega
    rw [Clause.each] at t sz room
    obtain ⟨l,r⟩ := ForcedFinish.Link.Convert.get
      (p:=ambient (P 0) (nm ∘ σ)) (q:=ambient (Clause.each (P ∘ Fin.succ)) (nm ∘ σ)) room t
    intro i
    induction i using Fin.cases with
    | zero => exact l.enlarge le_rfl (by omega)
    | succ i =>
      exact (ih (P ∘ Fin.succ) (by rw [depth_and] at sz; omega) r i).enlarge le_rfl (by omega)

private theorem joinPair {p q : Form F}
    (left : D Γ p d) (right : D Γ q d) (rank : formulaRank (both p q) ≤ 3000) :
    D Γ (both p q) (d+4) := by
  let N := p.imp (q.imp .falsum)
  have t : D (N::Γ) N 0 := (Deduction.hyp .here).enlarge (Nat.zero_le _) le_rfl
  apply ((t.mp (left.weaken N)).mp (right.weaken N)).intro.enlarge _ (by omega)
  simp only [both,N,formulaRank,K] at rank ⊢
  omega

def pairedMove (P : HF.Formula n) (r : Fin k) (x y : Fin n → Fin k) : HF.Formula k :=
  let L := SetArithmetic.rename x P
  let R := SetArithmetic.rename y P
  .imp (Clause.each (fun i => entry r (x i) (y i))) (andF (.imp L R) (.imp R L))

private theorem readAnd (P Q : HF.Formula k) (σ : Fin k → Idx F) :
    ambient (andF P Q) (nm ∘ σ) = both (ambient P (nm ∘ σ)) (ambient Q (nm ∘ σ)) := rfl

open private Stored.readImp from Q5Bounds.Q5.Lower.Frontend.ForcingGraphFunction

theorem World.paired (w : World Γ ι a b d) (hd : d ≤ 29)
    (σ : Fin k → Idx F) (r : Fin k) (graph : σ r = b)
    (live : ∀ i, H Γ (σ i) (100+d)) (P : HF.Formula n)
    (x y : Fin n → Fin k) (small : n ≤ 6) (size : depth (pairedMove P r x y) ≤ 690)
    (body : MoveBody P) :
    D Γ (ambient (pairedMove P r x y) (nm ∘ σ)) (2^253+5) := by
  let links := fun i => entry r (x i) (y i)
  let N := ambient (Clause.each links) (nm ∘ σ)
  let L := SetArithmetic.rename x P
  let R := SetArithmetic.rename y P
  let Q := andF (.imp L R) (.imp R L)
  change depth ((Clause.each links).imp Q) ≤ _ at size
  rw [depth] at size
  have old : D (N::Γ) N 0 := (Deduction.hyp .here).enlarge (Nat.zero_le _) le_rfl
  have exactEntry (i : Fin n) : D (N::Γ) (J b (σ (x i)) (σ (y i))) 1000 := by
    have t := splitTuple links σ (by omega) old i
    unfold links at t
    rw [Stored.readEntry,graph] at t
    exact t.enlarge le_rfl (by omega)
  have new := w.weaken N
  obtain ⟨fwd,rev⟩ := body new.moves (by omega) new.scope (new.record.enlarge le_rfl (by omega))
    (σ ∘ x) (σ ∘ y) (fun i => ((live (x i)).weaken N).enlarge le_rfl (by omega))
    (fun i => ((live (y i)).weaken N).enlarge le_rfl (by omega)) exactEntry
  have q := ambientCost Q (nm ∘ σ)
  have nr := ambientCost (Clause.each links) (nm ∘ σ)
  have answer : D (N::Γ) (ambient Q (nm ∘ σ)) (2^253+4) := by
    have sr : formulaRank (ambient Q (nm ∘ σ)) ≤ 3000 := by omega
    unfold Q L R at sr ⊢
    rw [readAnd,Stored.readImp,Stored.readImp,Local.ambientRename,Local.ambientRename] at sr ⊢
    exact joinPair fwd rev sr
  change D Γ (N.imp (ambient Q (nm ∘ σ))) _
  apply answer.intro.enlarge _ le_rfl
  simp only [formulaRank,N,K]
  omega
end

/-! ## Closing the move law over the stored graph
The two tuples of quantified objects share the same retained graph.
The conjunction of their edges is opened only inside both blocks.
-/

private theorem graphLive : H opened .here 100 := by
  have v : Deduction opened (roster classKey .here) 0 0 := .hyp .here
  apply v.left.enlarge _ (by decide)
  have r := rosterRank classKey .here
  change max 0 (formulaRank ((roster classKey .here).imp (guard top))) ≤ K
  rw [formulaRank,RawCollect.guardRank]
  unfold K
  omega

theorem moveLaw (P : HF.Formula n) (arity : n ≤ 6) (hp : depth P ≤ 580)
    (body : MoveBody P) : D opened (atGraph .here (Clause.move P).law) (2^253+100) := by
  let r := Clause.keep (k:=1) n 0
  let e := Clause.keep (k:=1+n) n r
  let x := Clause.keep (k:=1+n) n ∘ Clause.slot (k:=1) n
  let y := Clause.slot (k:=1+n) n
  let B := pairedMove P e x y
  let inner := Clause.block (k:=1+n) n B
  have sz : depth ((Clause.move P).law) ≤ depth P + 5*n + 40 := Clause.depth_law _
  change depth (Clause.block (k:=1) n inner) ≤ _ at sz
  rw [Clause.depth_block] at sz
  have sz' : depth inner ≤ 690 := by omega
  unfold inner at sz'
  rw [Clause.depth_block] at sz'
  refine (World.start.blocks (n:=n) (h:=2^253+5+2*n) (fun _ : Fin 1 => .here) 0 rfl
     (fun _ => graphLive) inner (by omega) ?_).enlarge le_rfl (by omega)
  intro F Γ ι a b d w dw σ marked live
  refine w.blocks (n:=n) (h:=2^253+5) σ r marked live B sz' ?_
  intro G Δ j a' b' d' w' dw' τ marked' live'
  exact w'.paired (by omega) τ e marked' live' P x y arity (by show depth B ≤ 690; omega) body

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble
end
end
-- END Q5Bounds.Q5.Lower.Frontend.ForcingGraphMoveLaw
