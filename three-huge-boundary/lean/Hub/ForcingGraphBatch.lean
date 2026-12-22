import Hub.ForcingGraphDownBase
import Q5Bounds.Q5.Lower.Frontend.GenericZFDCDepth
import Q5Bounds.Q5.Lower.Frontend.ForcingGraphDoubleRaw
import Hub.ForcingGraphGapReflect
import Q5Bounds.Q5.Lower.Frontend.ForcingGraphGapChain

-- BEGIN Q5Bounds.Q5.Lower.Frontend.ForcingGraphBatch
section



/-! # Opening a stored row with an arbitrary ambient conclusion

An entry is opened only after the two guarded arguments are supplied.
All old arguments and already opened rows lift through the two
existential eliminations. -/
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

open GraphKit (Clause)
open GraphSetup (names)
variable {ι : VariableRenaming names F}

open private fwd from Hub.CodeCoordBase

theorem openJ (h : D Γ (law g a b) 50100)
    (hx : H Γ x 1000) (hy : H Γ y 1000) (m : D Γ (J b x y) 1000) :
    D Γ (stored g a x y) 52000 := by
  have f := specialise h (x:=x) (y:=y)
    (hx.enlarge le_rfl (by decide)) (hy.enlarge le_rfl (by decide))
  apply ((fwd f).mp m).enlarge _ (by decide)
  have j := rankJ b x y
  have t := rankStored g a x y
  simp only [formulaRank,K]; omega

theorem shiftAt (P : HF.Formula n) (σ : Fin n → Idx F)
    (ρ : VariableRenaming F G) :
    (ambient P (nm ∘ σ)).renameFree ρ = ambient P (nm ∘ ρ ∘ σ) := by
  refine Eq.trans (Formula.substituteMapped_of_renaming ρ _).symm ?_
  change inst (ambient P (nm ∘ σ)) (VariableSubstitution.of_renaming ρ) = _
  rw [Local.substAmbient]; rfl

theorem useTupleRow {x₀ y₀ : Idx F} {P : HF.Formula n} {σ τ : Fin n → Idx F}
    (size : depth P ≤ 580)
    (h : D Γ (stored g a x₀ y₀) d)
    (body : D (rowScope Γ g a x₀ y₀)
      ((ambient P (nm ∘ twice ∘ σ)).imp (ambient P (nm ∘ twice ∘ τ))) e) :
    D Γ ((ambient P (nm ∘ σ)).imp (ambient P (nm ∘ τ))) (max d e + 8) := by
  let Q := (ambient P (nm ∘ σ)).imp (ambient P (nm ∘ τ))
  have small : formulaRank Q ≤ 5000 := by
    have p := ambientCost P (nm ∘ σ)
    have q := ambientCost P (nm ∘ τ)
    unfold Q; rw [formulaRank]; omega
  let Δ := sourceBody g a x₀ y₀ :: liftHyps .raw Γ
  have m : Deduction Δ (sourceBody g a x₀ y₀) 0 0 := .hyp .here
  have inner : D Δ (Q.weakenFree Kind.raw) (e+4) := by
    have b : D (rowScope Γ g a x₀ y₀) ((Q.weakenFree Kind.raw).weakenFree Kind.raw) e := by
      simp only [Q,Compose.weaken,rImp,shiftAt]
      exact body
    apply (m.exE (b:=rowBody g a x₀ y₀) (q:=Q.weakenFree Kind.raw) b).enlarge _ (by omega)
    have r : formulaRank (rowBody g a x₀ y₀) ≤ 18 := rankRaw ..
    rw [formulaRank_weaken]; unfold K; omega
  apply (h.exE (b:=sourceBody g a x₀ y₀) (q:=Q) inner).enlarge _ (by omega)
  have r : formulaRank (sourceBody g a x₀ y₀) ≤ 18 := rankTarget ..
  unfold K; omega

structure Batch (Γ : Assumptions F) (ι : VariableRenaming names F) (a : Idx F)
    (x y : Fin n → Idx F) (k d : Nat) : Prop where
  left : ∀ i, H Γ (x i) (1000+d)
  right : ∀ i, H Γ (y i) (1000+d)
  waiting : ∀ i : Fin n, i.val < k → D Γ (stored (ι .here) a (x i) (y i)) (52000+d)
  seen : ∀ i : Fin n, k ≤ i.val → ∃ u v, D Γ (raw (ι .here) a (x i) (y i) u v) d

variable {xs ys : Fin n → Idx F}

theorem Batch.advance (r : Batch Γ ι a xs ys (k+1) d) (i : Fin n) (eq : i.val = k) :
    Batch (rowScope Γ (ι .here) a (xs i) (ys i))
      (fun j => twice (ι j)) (twice a) (twice ∘ xs) (twice ∘ ys) k (d+4) := by
  refine ⟨fun j => inRow (r.left j) _ _ _ _,fun j => inRow (r.right j) _ _ _ _,?_,?_⟩
  · intro j hj
    have p := inRow (r.waiting j (by omega)) (ι .here) a (xs i) (ys i)
    simp only [Compose.weaken,rStored] at p
    exact p
  · intro j hj
    by_cases h : j = i
    · subst j
      exact ⟨xSlot F,.here,(Deduction.hyp .here).enlarge (by decide) (by omega)⟩
    have ne : i.val ≠ j.val := fun e => h (Fin.ext e.symm)
    obtain ⟨u,v,p⟩ := r.seen j (by omega)
    have q := inRow p (ι .here) a (xs i) (ys i)
    simp only [Compose.weaken,rRaw] at q
    exact ⟨twice u,twice v,q⟩

end Q5Bounds.Frontend.SetProof.GraphCollect.Stored
end
end
-- END Q5Bounds.Q5.Lower.Frontend.ForcingGraphBatch

-- BEGIN Q5Bounds.Q5.Lower.Frontend.ForcingGraphMove
section



/-! # Formula movement at an arbitrary tuple of quotient edges

The batch invariant retains a literal representative for every edge
already opened. One earlier edge is opened at each induction step.
At zero all the representatives inhabit a single scope. -/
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

open GraphKit (Clause standard ambientTest)
open GraphSetup (names)
variable {ι : VariableRenaming names F}

open Source.Forcing.Realize (tests)
private theorem moveBatch (P : HF.Formula n) (arity : n ≤ 6) (size : depth P ≤ 580)
    (hc : ambientTest P ∈ standard requests)
    (x y : Fin n → Idx F) (k : Nat) (sk : k ≤ n)
    (w : Moves Γ (ι .here) a d) (hd : d + 4*k ≤ 64)
    (s : TestScope Γ ι (112+d)) (rows : Batch Γ ι a x y k d) :
    D Γ ((ambient P (nm ∘ x)).imp (ambient P (nm ∘ y))) (53000+8*k) ∧
    D Γ ((ambient P (nm ∘ y)).imp (ambient P (nm ∘ x))) (53000+8*k) := by
  induction k generalizing F d with
  | zero =>
    have p := along P arity (size.trans (by decide)) hc w (by omega) s x y
      (fun i => (rows.left i).enlarge le_rfl (by omega))
      (fun i => (rows.right i).enlarge le_rfl (by omega)) (by
        intro i
        obtain ⟨u,v,r⟩ := rows.seen i (Nat.zero_le _)
        exact ⟨u,v,r.enlarge le_rfl (by omega)⟩)
    exact ⟨p.1.enlarge le_rfl (by decide),p.2.enlarge le_rfl (by decide)⟩
  | succ k ih =>
    let i : Fin n := ⟨k,sk⟩
    have j := rows.waiting i (Nat.lt_succ_self k)
    have z := ((s.lift .raw).weaken (sourceBody (ι .here) a (x i) (y i))).lift .raw
    have t := z.weaken (rowBody (ι .here) a (x i) (y i))
    have child := ih (ι:=fun v => twice (ι v)) (twice ∘ x) (twice ∘ y)
      (by omega) (w.inRow (x i) (y i)) (by omega) t (rows.advance i rfl)
    have cost : max (52000+d) (53000+8*k)+8 ≤ 53000+8*(k+1) := by omega
    exact ⟨(useTupleRow (σ:=x) (τ:=y) (size.trans (by decide)) j child.1).enlarge le_rfl cost,
      (useTupleRow (σ:=y) (τ:=x) (size.trans (by decide)) j child.2).enlarge le_rfl cost⟩

theorem movement (P : HF.Formula n) (arity : n ≤ 6) (size : depth P ≤ 580)
    (hc : ambientTest P ∈ standard requests) : Assemble.MoveBody P := by
  intro F Γ ι a b d w hd s p x y hx hy he
  have rows : Batch Γ ι a x y n d :=
    ⟨fun i => (hx i).enlarge le_rfl (by omega),fun i => (hy i).enlarge le_rfl (by omega),
     fun i _ => (openJ p (hx i) (hy i) (he i)).enlarge le_rfl (by omega),
     fun i lt => False.elim (Nat.not_le_of_gt i.isLt lt)⟩
  have ans := moveBatch P arity size hc x y n le_rfl w (by omega) s rows
  exact ⟨ans.1.enlarge le_rfl (by omega),ans.2.enlarge le_rfl (by omega)⟩

end Q5Bounds.Frontend.SetProof.GraphCollect.Stored
end
end
-- END Q5Bounds.Q5.Lower.Frontend.ForcingGraphMove

-- BEGIN Q5Bounds.Q5.Lower.Frontend.ForcingGraphAllMoves
section



/-! # Registration of the eleven transports on the collected graph -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect.Assemble
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open GraphKit
open SetArithmetic (rename)
open Force (K Pf get pad)
open Prepared (telescope telescopeDepth shiftSlots openBlock closeBlock)

open YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Source.Forcing Source.Forcing.Realize
open Stored (D)

theorem onTuple {n : Nat} {P : HF.Formula n} (hc : Clause.move P ∈ tests.clauses) :
    D opened (atGraph .here (Clause.move P).law) allowance := by
  have arity : n ≤ 6 := (tests.cost _ hc).2.trans (by decide)
  have hp : depth P ≤ 470 := (fits.clauses _ hc).1
  exact (moveLaw P arity (hp.trans (by decide))
    (Stored.movement P arity (hp.trans (by decide)) (Critical.inNames hc))).enlarge le_rfl (by decide)

private def reflectAtOne : Clause → Bool
  | .move _ => true
  | @Clause.reflect n _ => n == 1

theorem reflectArity {n : Nat} {P : HF.Formula (n+1)}
    (hc : Clause.reflect P ∈ tests.clauses) : n = 1 := by
  have check : tests.clauses.all reflectAtOne = true := by decide +kernel
  exact eq_of_beq (List.all_eq_true.mp check _ hc)

def Reflection : Prop := ∀ {P : HF.Formula 2}, Clause.reflect P ∈ tests.clauses →
  D opened (atGraph .here (Clause.reflect P).law) allowance

theorem registerOfReflection (r : Reflection) : Registered := by
  intro c hc
  cases c with
  | move P => exact onTuple hc
  | @reflect n P =>
    obtain rfl := reflectArity hc
    exact r hc

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble
end
end
-- END Q5Bounds.Q5.Lower.Frontend.ForcingGraphAllMoves

-- BEGIN Q5Bounds.Q5.Lower.Frontend.ForcingGraphGapTests
section




/-! # Three stage movement tests and the order relation on the same graph -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect.Assemble
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open GraphKit
open SetArithmetic (rename)
open Force (K Pf get pad)
open Prepared (telescope telescopeDepth shiftSlots openBlock closeBlock)

open YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Source.Forcing Source.Forcing.Realize
open Stored (D)

/-- All four reflection laws and all eleven movement laws hold for one graph. -/
theorem registeredAll : Registered := registerOfReflection (fun hc => reflectLaw hc)

theorem moveAtSix {n : Nat} (P : HF.Formula n) (arity : n ≤ 6) (small : depth P ≤ 580)
    (ht : ambientTest P ∈ standard Critical.requests) :
    D opened (atGraph .here (Clause.move P).law) (2^253+100) :=
  moveLaw P arity small (Stored.movement P arity small ht)

theorem moveAt {n : Nat} (P : HF.Formula n) (arity : n ≤ 4) (small : depth P ≤ 580)
    (ht : ambientTest P ∈ standard Critical.requests) :
    D opened (atGraph .here (Clause.move P).law) (2^253+100) :=
  moveAtSix P (arity.trans (by decide)) small ht

private theorem liftGap {t : Test} (h : t ∈ dcGapTests) :
    t ∈ standard Critical.requests :=
  Critical.inLift (.tail _ (List.mem_append_right _ h))

theorem boundedDepth (P : HF.Formula 1) (s : depth P ≤ 571) :
    depth (boundedStage P) ≤ 580 := by
  simp only [boundedStage,stageAbove,depth_ex,depth_and,depth_rename,depth]
  omega

theorem stageMovement :
    D opened (atGraph .here (Clause.move dcStage).law) (2^253+100) :=
  moveAt dcStage (by decide) Critical.stageDepth
    (liftGap (List.mem_append_left _ List.mem_cons_self))

theorem boundedMovement :
    D opened (atGraph .here (Clause.move (boundedStage dcStage)).law) (2^253+100) :=
  moveAt _ (by decide) (boundedDepth _ Critical.stageTight)
    (liftGap (List.mem_append_left _ (.tail _ (.tail _ List.mem_cons_self))))

theorem headMovement :
    D opened (atGraph .here (Clause.move (boundedStage goodHead)).law) (2^253+100) :=
  moveAt _ (by decide) (boundedDepth _ (Critical.goodHeadDepth.trans (by decide)))
    (liftGap (List.mem_append_right _ List.mem_cons_self))

theorem memberMovement :
    D opened (atGraph .here (Clause.move (.mem 0 1 : HF.Formula 2)).law) (2^253+100) := by
  have test : Clause.move (.mem 0 1 : HF.Formula 2) ∈ tests.clauses :=
    List.mem_append_right _ (.tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self))))
  exact moveAt _ (by decide) (by decide) (Critical.inNames test)

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble
end
end
-- END Q5Bounds.Q5.Lower.Frontend.ForcingGraphGapTests

-- BEGIN Q5Bounds.Q5.Lower.Frontend.ForcingGraphGapInput
section



/-! # Inputs to the two reflections in an arbitrary scope -/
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

def totalLaw (E R : Idx F) :=
  Stored.guardedForall ((mem .here (up R)).imp (imageOf (up E) .here))

def coveredLaw (E R : Idx F) :=
  Stored.guardedForall ((imageOf (up E) .here).imp (mem .here (up R)))

def boundLaw (W l : Idx F) := Stored.guardedForall
  ((mem .here (up W)).imp ((atGraph .here dcStage).imp (mem .here (up l))))

def fixedLaw (E L : Idx F) :=
  Stored.guardedForall ((mem .here (up L)).imp (J (up E) .here .here))

def levelLaw (L κ : Idx F) := ambient levelFormula (SetArithmetic.two (nm L) (nm κ))

structure Input (Γ : Assumptions F) (E W R κ l L : Idx F) (d : Nat) : Prop where
  live : ∀ i, H Γ (six E W R κ l L i) d
  domain : D Γ (totalLaw E R) d
  inside : D Γ (coveredLaw E R) d
  cut : D Γ (boundLaw W l) d
  left : D Γ (Stored.JC E W R) d
  compare : D Γ (Stored.axisLaw F) d
  start : D Γ (mem κ W) d
  old : D Γ (mem l R) d
  sendK : D Γ (Stored.J2 E κ l) d
  stageK : D Γ (atGraph κ dcStage) d
  levelK : D Γ (levelLaw L κ) d
  fixed : D Γ (fixedLaw E L) d
  large : D Γ (atGraph κ aboveOmega) d

structure Laws (Γ : Assumptions F) (E : Idx F) (d : Nat) : Prop where
  lower : D Γ (atGraph E GraphKit.Premise.downward) d
  send : D Γ (atGraph E (Clause.move dcStage).law) d
  pass : D Γ (atGraph E (Clause.move (boundedStage dcStage)).law) d
  reflect : D Γ (atGraph E (Clause.reflect (stageAbove dcStage)).law) d
  relate : D Γ (atGraph E (Clause.move (.mem 0 1 : HF.Formula 2)).law) d

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap
end
end
-- END Q5Bounds.Q5.Lower.Frontend.ForcingGraphGapInput

-- BEGIN Q5Bounds.Q5.Lower.Frontend.ForcingGraphGapSupply
section



/-! # Supplying the measured graph sequent in a raw proof
All 16 inputs refer to the same six slots, with E in slot 0.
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

open Measure.Pinned (registered binary image)
open private Stored.readMember Stored.readExists Stored.downNew
  from Hub.ForcingGraphDownBase


def entries : List (HF.Formula 6) :=
  [total 0 2, covered 0 2, bound 1 4, canopy 0 1 2,
    GraphKit.Premise.atIndex GraphKit.Premise.downward 0,
    registered 0 (.move dcStage), registered 0 (.move (boundedStage dcStage)),
    registered 0 (.reflect (stageAbove dcStage)), registered 0 (.move (.mem 0 1 : HF.Formula 2)),
    .mem 3 1, .mem 4 2, VonNeumannArithmetic.threeStep 0 3 4, GraphKit.Premise.atIndex dcStage 3,
    binary levelFormula 5 3, fixedOn 0 5, GraphKit.Premise.atIndex aboveOmega 3, axis 6]

private theorem readTotal (σ : Fin 6 → Idx F) :
    ambient (total 0 2) (nm ∘ σ) = totalLaw (σ 0) (σ 2) := by
  rw [total,Measure.Pinned.image,Stored.readAll,Stored.readImp,Stored.readMember,Stored.readExists,Stored.readEntry]
  rfl

private theorem readCovered (σ : Fin 6 → Idx F) :
    ambient (covered 0 2) (nm ∘ σ) = coveredLaw (σ 0) (σ 2) := by
  rw [covered,Measure.Pinned.image,Stored.readAll,Stored.readImp,Stored.readMember,Stored.readExists,Stored.readEntry]
  rfl

private theorem readBound (σ : Fin 6 → Idx F) :
    ambient (bound 1 4) (nm ∘ σ) = boundLaw (σ 1) (σ 4) := by
  rw [bound,Stored.readAll,Stored.readImp,Stored.readImp,Stored.readMember,Stored.readMember,
    GraphKit.Premise.atIndex,Local.ambientRename]
  rfl

private theorem readFixed (σ : Fin 6 → Idx F) :
    ambient (fixedOn 0 5) (nm ∘ σ) = fixedLaw (σ 0) (σ 5) := by
  rw [fixedOn,Stored.readAll,Stored.readImp,Stored.readMember,Stored.readEntry]
  rfl

private theorem readLevel (σ : Fin 6 → Idx F) :
    ambient (binary levelFormula 5 3) (nm ∘ σ) = levelLaw (σ 5) (σ 3) := by
  rw [binary,Local.ambientRename,SetArithmetic.two_map]
  rfl

theorem Input.supply (a : Input Γ E W R κ l L d) (g : Laws Γ E d) :
    Supply Γ (nm ∘ six E W R κ l L) entries K d := by
  refine ⟨a.live,?_⟩
  intro p hp
  rw [Line.read_ambient]
  simp only [entries,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · rw [readTotal]; exact a.domain
  · rw [readCovered]; exact a.inside
  · rw [readBound]; exact a.cut
  · rw [Stored.readCanopy]; exact a.left
  · rw [GraphKit.Premise.atIndex,Local.ambientRename]; exact g.lower
  · rw [registered,Local.ambientRename]; exact g.send
  · rw [registered,Local.ambientRename]; exact g.pass
  · rw [registered,Local.ambientRename]; exact g.reflect
  · rw [registered,Local.ambientRename]; exact g.relate
  · exact a.start
  · exact a.old
  · rw [Stored.readStep]; exact a.sendK
  · rw [GraphKit.Premise.atIndex,Local.ambientRename]; exact a.stageK
  · rw [readLevel]; exact a.levelK
  · rw [readFixed]; exact a.fixed
  · rw [GraphKit.Premise.atIndex,Local.ambientRename]; exact a.large
  · rw [Stored.readAxis]; exact a.compare

theorem Laws.initial : Laws opened .here (2^253+100) := by
  have p := stageTight
  have h : depth (stageAbove dcStage) ≤ 574 := by
    simp only [stageAbove,GraphKit.depth_and,depth,GraphKit.depth_rename]
    omega
  exact ⟨Stored.quotientDownward.enlarge le_rfl (by decide),stageMovement,boundedMovement,
    (reflectVia h (liftGap (List.mem_append_left _ (.tail _ List.mem_cons_self)))).enlarge
      le_rfl (by decide),memberMovement⟩

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap
end
end
-- END Q5Bounds.Q5.Lower.Frontend.ForcingGraphGapSupply

-- BEGIN Q5Bounds.Q5.Lower.Frontend.ForcingGraphGap
section



/-! # Two reflections produce the heights on the actual graph -/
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

private theorem startRows : BaseRows entries 0 1 2 3 4 5 where
  domain := Force.get (.head _)
  inside := Force.get (.tail _ (.head _))
  cut := Force.get (.tail _ (.tail _ (.head _)))
  left := Force.get (.tail _ (.tail _ (.tail _ (.head _))))
  compare := Force.get (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))
  lower := Force.get (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
  send := Force.get (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
  pass := Force.get (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))
  reflect := Force.get (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))
  relate := Force.get (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))
  start := Force.get (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))
  old := Force.get (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))
  sendK := Force.get (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))
  stageK := Force.get (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))
  levelK := Force.get (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))
  fixed := Force.get (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))
  large := Force.get (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))

theorem Input.heightsOf (a : Input Γ E W R κ l L d) (g : Laws Γ E d) :
    D Γ (atGraph E (heights dcStage)) (d+1500) := by
  have v := startRows.gaps.transport le_rfl (a.supply g)
  rw [Goal,GraphKit.Premise.atIndex,Line.read_rename,Line.read_ambient] at v
  exact v

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap
end
end
-- END Q5Bounds.Q5.Lower.Frontend.ForcingGraphGap
