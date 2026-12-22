import Hub.ForcingGraphGapOne
import Hub.ForcingGraphBatch
import Hub.ForcingGraphIndexStatement

-- BEGIN Q5Bounds.Q5.Lower.Frontend.ForcingGraphGapHead
section




/-! # Reflecting a cofinal family of good heads below the critical point

For β below κ, the witness κ lies between β and the image λ. Use the
backward half of the binary movement law on the entire bounded
existential. This never calls for a preimage of the particular witness. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open GraphKit
open SetArithmetic (rename two)
open Measure.Pinned (binary bothWays registered emptyTail emptyProof renBinary)
open Force (Pf K pad ap get carry)
open private Line.rename_comp Line.rename_and Line.rename_ex
  from Hub.ClassCost
variable {n h d : Nat} {Γ : List (HF.Formula n)} {E x y u v k l b : Fin n}

open Source.Forcing.Realize
open Premise (atIndex)
private def betweenF (x y k : Fin n) :=
  andF (.mem y k) (andF (.mem x y) (atIndex goodHead y))
private def orderedF (x y k : Fin n) :=
  andF (.mem x y) (andF (.mem y k) (atIndex goodHead y))

private theorem size (x y k : Fin n) :
    depth (betweenF x y k) ≤ 570 ∧ depth (orderedF x y k) ≤ 570 := by
  have t := Critical.goodHeadDepth
  simp only [betweenF,orderedF,depth_and,depth,Premise.atIndex,depth_rename]
  omega

private theorem betweenEq (x k : Fin n) :
    binary (boundedStage goodHead) x k = ex (betweenF x.succ 0 k.succ) := by
  simp only [binary,boundedStage,stageAbove,Line.rename_ex,Line.rename_and,rename,
    Line.rename_comp]
  rfl

private theorem introduce (b : Pf Γ (.mem x k) d) (t : Pf Γ (.mem k l) d)
    (g : Pf Γ (atIndex goodHead k) d) :
    Pf Γ (binary (boundedStage goodHead) x l) (d+60) := by
  have a := (size x k l).1
  unfold betweenF at a
  have i := b.andI g (capGap (by rw [depth_and] at a; omega))
  have j := t.andI i (capGap (a.trans (by decide)))
  rw [betweenEq]
  refine Deriv.exI k ?_ (capGap (by rw [depth_ex]; have := (size x.succ 0 l.succ).1; omega))
  simp only [betweenF,Line.rename_and,rename,renIndex]
  exact pad j (by omega)

private theorem exchange (b : Pf Γ (binary (boundedStage goodHead) x k) d) :
    Pf Γ (ex (orderedF x.succ 0 k.succ)) (d+200) := by
  rw [betweenEq] at b
  let Δ := betweenF x.succ 0 k.succ :: Γ.map (rename Fin.succ)
  have a : Pf Δ (betweenF x.succ 0 k.succ) 0 := get List.mem_cons_self
  obtain ⟨i,j⟩ := size x.succ 0 k.succ
  unfold betweenF at a i
  unfold orderedF at j
  have t := a.left (capGap (i.trans (by decide)))
  have e := a.right (capGap (i.trans (by decide)))
  rw [depth_and] at i j
  have low := e.left (capGap (by omega))
  have head := e.right (capGap (by omega))
  have pair := t.andI head (capGap (by omega))
  have order := low.andI pair (capGap (by rw [depth_and]; omega))
  have body : Pf Δ (rename Fin.succ (ex (orderedF x.succ 0 k.succ))) 132 := by
    rw [Line.rename_ex]
    refine Deriv.exI 0 ?_ (capGap (by rw [depth_ex,depth_rename]; unfold orderedF; rw [depth_and]; omega))
    simp only [orderedF,Line.rename_and,rename,renIndex]
    exact pad order (by decide)
  exact pad (b.exE body (fitsGap (by rw [depth_ex]; have := (size x.succ 0 k.succ).1; omega))
    (fitsGap (by rw [depth_ex]; have := (size x.succ 0 k.succ).2; omega))) (by omega)

/-- κ has arbitrarily high good heads below it.  Only the premises
at κ and the two actual edges are used by the reflected existential. -/
theorem cofinal
    (fixed : Pf Γ (.all (.imp (.mem 0 k.succ) (entry E.succ 0 0))) d)
    (mem : Pf Γ (.mem k l) d) (crit : Pf Γ (entry E k l) d)
    (head : Pf Γ (rename (fun _ => k) goodHead) d)
    (law : Pf Γ (registered E (.move (boundedStage goodHead))) d) :
    Pf Γ (rename (fun _ => k) cofinalHeads) (d+1000) := by
  let Δ := HF.Formula.mem 0 k.succ :: Γ.map (rename Fin.succ)
  have i : Force.extend Fin.succ Γ Δ := fun p h =>
    .tail _ (List.mem_map.mpr ⟨p,h,rfl⟩)
  have low : Pf Δ (.mem 0 k.succ) 0 := get List.mem_cons_self
  have ident : Pf Δ (.all (.imp (.mem 0 k.succ.succ) (entry E.succ.succ 0 0))) d :=
    carry i fixed
  have fix : Pf Δ ((HF.Formula.mem 0 k.succ).imp (entry E.succ 0 0)) (d+2) :=
    (ident.allE 0).enlarge (of_decide_eq_true rfl) le_rfl
  have arrow := ap fix low
  have main : Pf Δ (entry E.succ k.succ l.succ) d := carry i crit
  have data := carry i law
  rw [registered,Line.rename_comp] at data
  have mv : Pf Δ (registered E.succ (.move (boundedStage goodHead))) d := data
  have h := carry i head
  rw [Line.rename_comp] at h
  have witness := introduce (x:=0) (k:=k.succ) (l:=l.succ) (pad low (Nat.zero_le d)) (carry i mem) h
  have s := boundedDepth _ (Critical.goodHeadDepth.trans (by decide))
  have a := applyTwo (s.trans (by decide)) mv arrow (pad main (by omega))
  have imp := a.right (capGap (by
    simp only [depth_and,depth,binary,depth_rename]; omega))
  have out := exchange (ap imp witness)
  have z : Pf Γ (.all (.imp (.mem 0 k.succ) (ex (orderedF (0 : Fin (n+1)).succ 0 k.succ.succ)))) (d+1000) := by
    refine out.impI.allI.enlarge ?_ (by omega)
    have : depth (orderedF (0 : Fin (n+1)).succ 0 k.succ.succ) ≤ 570 := (size ..).2
    exact max_le (max_le le_rfl (capGap (by rw [depth,depth,depth_ex]; omega)))
      (capGap (by rw [depth,depth,depth,depth_ex]; omega))
  simp only [cofinalHeads,rename,Line.rename_ex,Line.rename_and,Line.rename_comp]
  exact z

theorem cofinalTriple {m t : Fin n}
    (fixed : Pf Γ (.all (.imp (.mem 0 k.succ) (entry E.succ 0 0))) d)
    (mem : Pf Γ (.mem k l) d) (crit : Pf Γ (entry E k m) d) (next : Pf Γ (entry E m t) d)
    (endEdge : Pf Γ (entry E t l) d)
    (head : Pf Γ (rename (fun _ => k) goodHead) d)
    (law : Pf Γ (registered E (.move (boundedStage goodHead))) d) :
    Pf Γ (rename (fun _ => k) cofinalHeads) (d+1000) := by
  let Δ := HF.Formula.mem 0 k.succ :: Γ.map (rename Fin.succ)
  have i : Force.extend Fin.succ Γ Δ := fun p h =>
    .tail _ (List.mem_map.mpr ⟨p,h,rfl⟩)
  have low : Pf Δ (.mem 0 k.succ) 0 := get List.mem_cons_self
  have ident : Pf Δ (.all (.imp (.mem 0 k.succ.succ) (entry E.succ.succ 0 0))) d :=
    carry i fixed
  have fix : Pf Δ ((HF.Formula.mem 0 k.succ).imp (entry E.succ 0 0)) (d+2) :=
    (ident.allE 0).enlarge (of_decide_eq_true rfl) le_rfl
  have arrow := ap fix low
  have main : Pf Δ (entry E.succ k.succ m.succ) d := carry i crit
  have mid : Pf Δ (entry E.succ m.succ t.succ) d := carry i next
  have last : Pf Δ (entry E.succ t.succ l.succ) d := carry i endEdge
  have data := carry i law
  rw [registered,Line.rename_comp] at data
  have mv : Pf Δ (registered E.succ (.move (boundedStage goodHead))) d := data
  have h := carry i head
  rw [Line.rename_comp] at h
  have witness := introduce (x:=0) (k:=k.succ) (l:=l.succ) (pad low (Nat.zero_le d)) (carry i mem) h
  have s := boundedDepth _ (Critical.goodHeadDepth.trans (by decide))
  have a := applyTwo (s.trans (by decide)) mv arrow (pad main (by omega))
  have imp := a.right (capGap (by
    simp only [depth_and,depth,binary,depth_rename]; omega))
  have a₂ := applyTwo (s.trans (by decide)) mv arrow (pad last (by omega))
  have imp₂ := a₂.right (capGap (by
    simp only [depth_and,depth,binary,depth_rename]; omega))
  have a₃ := applyTwo (s.trans (by decide)) mv arrow (pad mid (by omega))
  have imp₃ := a₃.right (capGap (by
    simp only [depth_and,depth,binary,depth_rename]; omega))
  have out := exchange (ap imp (ap imp₃ (ap imp₂ witness)))
  have z : Pf Γ (.all (.imp (.mem 0 k.succ) (ex (orderedF (0 : Fin (n+1)).succ 0 k.succ.succ)))) (d+1000) := by
    refine out.impI.allI.enlarge ?_ (by omega)
    have : depth (orderedF (0 : Fin (n+1)).succ 0 k.succ.succ) ≤ 570 := (size ..).2
    exact max_le (max_le le_rfl (capGap (by rw [depth,depth,depth_ex]; omega)))
      (capGap (by rw [depth,depth,depth,depth_ex]; omega))
  simp only [cofinalHeads,rename,Line.rename_ex,Line.rename_and,Line.rename_comp]
  exact z

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap
end
end
-- END Q5Bounds.Q5.Lower.Frontend.ForcingGraphGapHead

-- BEGIN Q5Bounds.Q5.Lower.Frontend.ForcingGraphIndexHead
section



/-! The head at the first rank suffices. The common graph supplies the
cofinal family of heads without a recursion through smaller forcings. -/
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

open private Line.rename_comp from Hub.ClassCost
namespace Index
open GraphKit (rankFormula)
open SetArithmetic (two)
open private Stored.guardedForall from Q5Bounds.Q5.Lower.Frontend.ForcingGraphFunction
open private Stored.grow from Hub.ForcingGraphEntrySet
variable {G : Ctx} {x y u v e b : Idx F}

open private Stored.readAll Stored.readImp from Q5Bounds.Q5.Lower.Frontend.ForcingGraphFunction
open private Stored.readMember Stored.readExists from Hub.ForcingGraphDownBase
open Measure.Pinned (binary registered)
open SetArithmetic (rename)
open Force (Pf get)

open Source.Forcing.Realize (goodHead cofinalHeads)
open GraphKit (depth_rename depth_and)
open private Line.rename_and from Hub.ClassCost

structure First : Prop where
  orders : D scope (atGraph kappa GraphKit.Orders.both) ceiling
  head : D scope (atGraph kappa goodHead) (ceiling+1024)
  smaller : D scope (mem kappa lambda) ceiling
  fixedBelow : D scope (fixedLaw (arrive E) kappa) ceiling

private def starter : List (HF.Formula 3) :=
  [fixedOn 0 1, .mem 1 2, VonNeumannArithmetic.threeStep 0 1 2, rename (fun _ => 1) goodHead,
    registered 0 (.move (boundedStage goodHead)), rename (fun _ => 1) GraphKit.Orders.both]

private def parameters : Fin 3 → Idx frame := SetArithmetic.three (arrive E) kappa lambda

private theorem cofinalCost : depth cofinalHeads ≤ 750 := by
  have b := stageTight
  rw [dcStage,depth_and,depth_and] at b
  omega

private theorem packStage : Pf starter (rename (fun _ => 1) dcStage) 1250 := by
  have h : Pf starter (rename (fun _ => 1) goodHead) 0 := (get (.tail _ (.tail _ (.tail _ (.head _)))))
  have c : Pf starter (rename (fun _ => 1) cofinalHeads) 1150 := by
    have a : Pf starter (VonNeumannArithmetic.threeStep 0 1 2) 0 :=
      get (.tail _ (.tail _ (.head _)))
    have u : Pf starter (fixedOn 0 1) 0 := get (.head _)
    have b : Pf starter (.mem 1 2) 0 := get (.tail _ (.head _))
    have l : Pf starter (registered 0 (.move (boundedStage goodHead))) 0 :=
      get (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
    apply Force.pad (openStep a (p:=rename (fun _ => 1) cofinalHeads)
      (h:=1000) (by rw [depth_rename]; exact cofinalCost) ?_) (by decide)
    intro m Δ f e y t left mid right
    have head := Force.carry e h
    rw [Line.rename_comp] at head ⊢
    exact cofinalTriple (k:=f 1) (E:=f 0) (l:=f 2) (Force.carry e u) (Force.carry e b)
      left mid right head (renLaw _ e l)
  have o : Pf starter (rename (fun _ => 1) GraphKit.Orders.both) 0 := (get (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))
  have b := stageTight
  rw [dcStage,depth_and,depth_and] at b
  rw [dcStage,Line.rename_and,Line.rename_and]
  exact Force.pad (o.andI (h.andI c (capGap (by simp only [depth_and,depth_rename]; omega)))
    (capGap (by simp only [depth_and,depth_rename]; omega))) (by decide)

private theorem firstSupply (t : First) (v : Boundary) :
    Stored.S scope parameters starter (ceiling+2000) := by
  have h : ∀ i, H scope (parameters i) (ceiling+2000) :=
    Fin.cases (Stored.grow prior.graph) (Fin.cases (Stored.grow hK)
      (Fin.cases (Stored.grow hT) fun i => i.elim0))
  refine ⟨h,?_⟩
  intro p hp
  rw [Line.read_ambient]
  simp only [starter,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl
  · rw [fixedOn,Stored.readAll,Stored.readImp,Stored.readMember,Stored.readEntry]
    exact Stored.grow t.fixedBelow
  · exact Stored.grow t.smaller
  · rw [Stored.readStep]; exact v.edge
  · rw [Local.ambientRename]; exact Stored.grow t.head
  · rw [registered,Local.ambientRename]; exact Stored.grow (saved headMovement)
  · rw [Local.ambientRename]; exact Stored.grow t.orders

theorem stageAt (t : First) (v : Boundary) :
    D scope (atGraph kappa dcStage) (ceiling+5000) := by
  have z := packStage.transport le_rfl (firstSupply t v)
  rw [Line.read_ambient,Local.ambientRename] at z
  exact Stored.grow z

structure Remaining : Prop extends First where
  compare : D scope (Stored.axisLaw frame) ceiling
  existsRank : Existence
  unique : Unique
  cut : D scope (boundLaw (arrive W) lambda) ceiling
  level : D scope (levelLaw (arrive L) kappa) ceiling
  infinity : D scope (atGraph kappa aboveOmega) ceiling

theorem ranks (r : Remaining) : Ranks := by
  have v := boundary r.unique
  exact statement r.existsRank v ⟨r.compare,r.cut,stageAt r.toFirst v,r.level,r.infinity⟩

end Index
end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early
end
end
-- END Q5Bounds.Q5.Lower.Frontend.ForcingGraphIndexHead
