import Hub.CodeInitialExclusionLocal
import Hub.ForcingMeasureRegistryMap
import Hub.CodeInitialRawSection
import Hub.ForcingGraphFirstFrame
import Hub.ForcingJointCut
import Hub.ForcingBearingPin
import Hub.GraphNameSet
import Hub.CodeSiteRankListing
import Hub.ForcingHierarchyGuard
import Hub.ForcingHierarchyTable

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeInitialExclusionTablesScope
section



/-! # Four registered tests for the two order tables

Each table is described by an extensional set equation at a single
parameter. We use the original order registrations, including the
forward moves which identify the descriptions at the second height.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion
open Q5Bounds.Q5 Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CutoffCompactness ScopeCalculus MoveLive
open Source.Forcing.Realize.Critical
open CodeInduction CodeInduction.Quot
open GraphKit
open GraphKit.Orders (carrierF edgeF setF)
open Measure.Pinned (Definition registered carrierDef orderDef)
open SetArithmetic (rename)
open Force (K)
open private Line.rename_comp from Hub.ClassCost
open private Stored.grow from Hub.ForcingGraphEntrySet
open private activate from Q5Bounds.Q5.Lower.Frontend.ForcingGraphIndexClosedInput
variable {n m : Nat} {P : HF.Formula 2}

def scopeTests (E : Fin n) : List (HF.Formula n) :=
  [Order.closed n (PureZFCore.sentence .extensionality),
    registered E (.reflect (setF carrierF)),registered E (.move (setF carrierF)),
    registered E (.reflect (setF edgeF)),registered E (.move (setF edgeF))]

theorem scopeLength (E : Fin n) : (scopeTests E).length = 5 := rfl

theorem scopeMap (f : Fin n → Fin m) (E : Fin n) :
    (scopeTests E).map (rename f) = scopeTests (f E) := by
  have h : f ∘ (Fin.elim0 : Fin 0 → Fin n) = Fin.elim0 := funext fun i => i.elim0
  simp only [scopeTests,List.map_cons,List.map_nil,Order.closed,registered,Line.rename_comp,h]
  rfl

private theorem prices (E : Fin n) (a : Definition P) :
    price (registered E (.reflect (setF P))) ≤ K ∧
    price (registered E (.move (setF P))) ≤ K := by
  have s := a.size
  constructor
  all_goals
    apply capGap
    rw [registered,depth_rename]
    apply (Clause.depth_law _).trans
    simp only [Clause.complexity,Clause.arity]
    omega

theorem scopePrice (E : Fin n) (p : HF.Formula n) (hp : p ∈ scopeTests E) :
    price p ≤ K := by
  simp only [scopeTests,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl
  · exact of_decide_eq_true rfl
  · exact (prices E carrierDef).1
  · exact (prices E carrierDef).2
  · exact (prices E orderDef).1
  exact (prices E orderDef).2

private theorem registeredTable (a : Definition P) : AvailableFunction (setF P) :=
  ⟨moveAt (setF P) (by decide) (a.size.trans (by decide)) (inNames a.send),
    reflectVia (a.size.trans (by decide)) (inNames a.reflect)⟩

theorem scopePaid : Shared (scopeTests 0) := by
  refine ⟨liveSeven,?_⟩
  intro p hp
  rw [Line.read_ambient]
  simp only [scopeTests,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl
  · rw [Order.closed,Local.ambientRename,
      show (nm ∘ seven) ∘ (Fin.elim0 : Fin 0 → Fin 7) = Fin.elim0 from funext fun i => i.elim0]
    exact Stored.grow (atRanks (Hierarchy.extensionality.enlarge (by decide) le_rfl))
  · rw [registered,Local.ambientRename]
    exact Stored.grow (activate (Stored.grow (registeredTable carrierDef).pull))
  · rw [registered,Local.ambientRename]
    exact Stored.grow (activate (registeredTable carrierDef).move)
  · rw [registered,Local.ambientRename]
    exact Stored.grow (activate (Stored.grow (registeredTable orderDef).pull))
  · rw [registered,Local.ambientRename]
    exact Stored.grow (activate (registeredTable orderDef).move)

/-- Every extension of the five hypotheses reads them at the new graph slot. -/
theorem scopeAt {E : Fin n} {f : Fin n → Fin m} {Γ : List (HF.Formula m)}
    (i : Force.extend f (scopeTests E) Γ) : ∀ p ∈ scopeTests (f E), p ∈ Γ := by
  rw [← scopeMap]
  intro p hp
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
  exact i q hq

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeInitialExclusionTablesScope

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeInitialExclusionTables
section


/-! # Both actual order tables belong to the graph domain

Reflect the defining predicate at the imageable first rank. The reflected
witness has an image. Extensionality identifies it with the input table,
so that the domain assertion holds for the original name. Movement then
identifies the definitions of the images at the second rank.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion
open Q5Bounds.Q5 Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open GraphKit
open GraphKit.Orders (carrierF edgeF setF)
open Measure.Pinned (Definition Equality registered carrierDef orderDef image binary renBinary)
open SetArithmetic (rename two)
open Force (Pf K ap pad get carry)
variable {n : Nat} {Γ : List (HF.Formula n)}
  {E W R L Y κ l p t η r x C D T U V C' D' : Fin n} {P : HF.Formula 2}

theorem tableIn (c : Initial.Context Γ E W R L Y κ l) (eq : Equality Γ)
    (a : Definition P) (reg : Pf Γ (registered E (.reflect (setF P))) 0)
    (src : Pf Γ (binary (setF P) U κ) 48) : Pf Γ (.mem U R) 1308 := by
  have dom : Pf Γ (image E κ) 1212 :=
    Deriv.exI (p:=entry E.succ κ.succ 0) l c.ranks.1 (of_decide_eq_true rfl)
  have found := pullOne (a.size.trans (by decide)) reg dom src
  let H := Measure.Pinned.ready (setF P) E.succ 0 κ.succ
  let Δ := H :: Γ.map (rename Fin.succ)
  have j := Order.added H Γ
  have s : depth H ≤ 500 := by
    have sz := a.size
    have h : depth (image E.succ 0) = 27 := rfl
    simp only [H,Measure.Pinned.ready,depth_and,h,binary,depth_rename]
    omega
  have pair : Pf Δ H 0 := get List.mem_cons_self
  have witness : Pf Δ (binary (setF P) 0 κ.succ) 24 :=
    pair.right (capGap (s.trans (by decide)))
  have old := carry j src
  rw [renBinary] at old
  have e := eq.map j
  have same := e.unique a.small (pad witness (by decide)) old
  have b := (c.map j).part.back
  have into : Pf Δ ((image E.succ 0).imp (.mem 0 R.succ)) 2 :=
    (b.allE 0).enlarge (of_decide_eq_true rfl) le_rfl
  have low := ap into (pair.left (capGap (s.trans (by decide))))
  have ok := ap (e.eq.mem same (e.eq.refl R.succ)) low
  exact found.exE (q:=.mem U R) ok
    (fitsGap (by change depth (ex H) ≤ _; rw [depth_ex]; omega)) (of_decide_eq_true rfl)

theorem tableDomain (c : Initial.Context Γ E W R L Y κ l)
    (z : LocalFailure Γ W κ p t η r x C D T) (inc : ∀ q ∈ scopeTests E, q ∈ Γ) :
    Pf Γ (.mem C R) (2^238) ∧ Pf Γ (.mem D R) (2^238) := by
  have eq : Equality Γ := ⟨c.upper.eq,inc _ (.head _)⟩
  have a := tableIn (U:=C) c eq carrierDef (get (inc _ (.tail _ (.head _))))
    (pad z.carrier (by decide))
  have b := tableIn (U:=D) c eq orderDef (get (inc _ (.tail _ (.tail _ (.tail _ (.head _))))))
    z.order
  exact ⟨pad a (by decide),pad b (by decide)⟩

private theorem shiftTable (c : Initial.Context Γ E W R L Y κ l)
    (a : Definition P) (reg : Pf Γ (registered E (.move (setF P))) 0)
    (src : Pf Γ (binary (setF P) U κ) 48) (edge : Pf Γ (entry E U V) 0) :
    Pf Γ (binary (setF P) V l) 1325 := by
  have b := applyTwo (a.size.trans (by decide)) reg (pad edge (by decide)) c.ranks.1
  have sz := a.size
  have f := b.left (capGap (by simp only [depth_and,depth,binary,depth_rename]; omega))
  exact ap f src

theorem tableDescriptions (c : Initial.Context Γ E W R L Y κ l)
    (z : LocalFailure Γ W κ p t η r x C D T) (inc : ∀ q ∈ scopeTests E, q ∈ Γ)
    (cc : Pf Γ (entry E C C') 0) (dd : Pf Γ (entry E D D') 0) :
    Pf Γ (rename (two C' l) (setF carrierF)) 1325 ∧
    Pf Γ (rename (two D' l) (setF edgeF)) 1325 :=
  ⟨shiftTable c carrierDef (get (inc _ (.tail _ (.tail _ (.head _)))))
     (pad z.carrier (by decide)) cc,
   shiftTable c orderDef (get (inc _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))
     z.order dd⟩

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeInitialExclusionTables

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeInitialExclusionMap
section


/-! # Retaining all witnesses of a failure while extending the context -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion
open Q5Bounds.Q5 Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Force (carry)
open private Line.rename_comp from Hub.ClassCost

theorem LocalFailure.map {n m : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {W κ p t η r x C D T : Fin n} {f : Fin n → Fin m}
    (s : LocalFailure Γ W κ p t η r x C D T) (i : Force.extend f Γ Δ) :
    LocalFailure Δ (f W) (f κ) (f p) (f t) (f η) (f r) (f x) (f C) (f D) (f T) := by
  have a := carry i s.carrier
  have b := carry i s.order
  have c := carry i s.check
  have d := carry i s.failure
  rw [Line.rename_comp,SetArithmetic.two_map] at a b
  rw [Line.rename_comp,SetArithmetic.three_map] at c
  rw [Hierarchy.FirstHead.renameForced] at d
  exact ⟨carry i s.low,a,b,carry i s.rule,carry i s.range,
    carry i s.shorter,carry i s.valid,c,d⟩

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeInitialExclusionMap

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeInitialExclusionImages
section



/-! # Obtaining the four images in one extension of the graph -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC
open Q5Bounds.Q5 Q5Bounds.Q5.Lower
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open CodeInduction.Quot
open CodeInduction
open RawUnion (Idx)
open Graph (up)
open GraphKit (ambient rankFormula levelFormula singleFormula Clause)
open GraphKit.Premise (atIndex)
open RawAccessibleNames (guard)
open Measure.Pinned (binary registered)
open VonNeumannArithmetic (entry andF functional)
open SetArithmetic (rename two)
open Force (Pf K get)
open Order.Compose (sub)
open Stored (D)
open private Stored.grow from Hub.ForcingGraphEntrySet

namespace Exclusion
open GraphKit (depth)
open GraphKit.Orders (carrierF edgeF setF limitStage)
open Force (carry ap pad comp)
open Measure.Pinned (image)
open private Line.rename_comp Line.rename_and from Hub.ClassCost
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {E W R L Y κ l p t η r x C B T U V : Fin n}

private theorem pickPair {i j : Fin n} (g : Pf Γ (total E R) 0)
    (a : Pf Γ (.mem i R) (2^238)) (b : Pf Γ (.mem j R) (2^238))
    (body : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ u v, Pf Δ (entry (f E) (f i) u) 0 → Pf Δ (entry (f E) (f j) v) 0 → Pf Δ .bot d) :
    Pf Γ .bot (max d (2^239)+96) := by
  have hit (x : Fin n) (m : Pf Γ (.mem x R) (2^238)) : Pf Γ (image E x) (2^239) :=
    pad (ap (u:=.mem x R) (v:=image E x)
      ((g.allE x).enlarge (of_decide_eq_true rfl) le_rfl) m) (by decide)
  refine pad (openImage (h:=max d (2^239)+48) (p:=.bot) (hit i a) (of_decide_eq_true rfl) ?_) (by omega)
  intro m Δ f h u e
  have next : Pf Δ (image (f E) (f j)) (2^239) := carry h (hit j b)
  refine pad (openImage (h:=d) (p:=.bot) next (of_decide_eq_true rfl) ?_) (by omega)
  intro k Ξ q r v w
  exact body (comp h r) (q u) v (carry r e) w

structure Images (Γ : List (HF.Formula n)) (E C B r x l C' B' r' x' : Fin n) : Prop where
  carrier : Pf Γ (entry E C C') 0
  order : Pf Γ (entry E B B') 0
  rule : Pf Γ (entry E r r') 0
  range : Pf Γ (entry E x x') 0
  highCarrier : Pf Γ (rename (two C' l) (setF carrierF)) 1325
  highOrder : Pf Γ (rename (two B' l) (setF edgeF)) 1325

theorem withImages (c : Initial.Context Γ E W R L Y κ l)
    (z : LocalFailure Γ W κ p t η r x C B T) (inc : ∀ q ∈ scopeTests E, q ∈ Γ)
    (body : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ C' B' r' x', Images Δ (f E) (f C) (f B) (f r) (f x) (f l) C' B' r' x' →
        Pf Δ .bot d) : Pf Γ .bot (max d (2^239)+192) := by
  obtain ⟨cc,bb⟩ := tableDomain c z inc
  obtain ⟨rr,xx⟩ := inDomain c z
  refine pad (pickPair (d:=max d (2^239)+96) c.domain cc bb ?_) (by omega)
  intro m Δ f h C' B' a b
  have j : Force.extend f (scopeTests E) Δ := fun _ i => h _ (inc _ i)
  obtain ⟨ha,hb⟩ := tableDescriptions (c.map h) (z.map h) (scopeAt j) a b
  refine pickPair (d:=d) (c.map h).domain (i:=f r) (j:=f x) (carry h rr) (carry h xx) ?_
  intro k Ξ g e r' x' u v
  have ra := carry e ha
  have rb := carry e hb
  rw [Line.rename_comp,SetArithmetic.two_map] at ra rb
  exact body (comp h e) (g C') (g B') r' x' ⟨carry e a,carry e b,u,v,ra,rb⟩

theorem Images.map {C' B' r' x' : Fin n} (w : Images Γ E C B r x l C' B' r' x')
    (i : Force.extend f Γ Δ) :
    Images Δ (f E) (f C) (f B) (f r) (f x) (f l) (f C') (f B') (f r') (f x') := by
  have a := carry i w.highCarrier
  have b := carry i w.highOrder
  rw [Line.rename_comp,SetArithmetic.two_map] at a b
  exact ⟨carry i w.carrier,carry i w.order,carry i w.rule,carry i w.range,a,b⟩

end Exclusion

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeInitialExclusionImages

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeInitialExclusionPreorder
section



/-! # The order used when opening a bounded failure

The closed inputs of the preorder proof can be read at any site.
Only the two defining equations and the regularity of the height
depend on the witnesses. The same proof thus applies to both orders.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion
open Q5Bounds.Q5 Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CutoffCompactness ScopeCalculus MoveLive
open Source.Forcing.Realize.Critical
open CodeInduction.Quot
open CodeInduction
open CodeInduction.ForcedFinish
open GraphKit (ambient depth depth_rename)
open GraphKit.Orders (carrierF edgeF setF)
open GraphKit.Premise (atIndex)
open SetArithmetic (rename two)
open Force (Pf K pad carry)
open Order.Compose Order.Compose.Joint.Ordinals
open private Stored.grow from Hub.ForcingGraphEntrySet
open private DC.First.orderAt from Hub.ForcingGraphFirstFrame
open private Line.rename_and Line.rename_comp from Hub.ClassCost

def orderTheory : List (HF.Formula 7) := DC.First.ordList.map (Order.closed 7)

/-- Use the original order construction with the smaller budget required
before adjoining the rest of the shared graph inputs. -/
private theorem shortOrd (p : HF.Formula 0) (h : p ∈ DC.First.ordList) :
    Stored.D context (ambient p Fin.elim0) (2^253+2^240) := by
  simp only [DC.First.ordList,List.mem_cons] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|h
  · exact RawMeet.ground.enlarge (by decide) (by decide)
  · exact (GroundRules.inductionAt Order.Change.condition (by decide)
      (Order.Change.conditionDepth.trans (by decide))).enlarge (by decide) (by decide)
  · exact (GroundRules.inductionAt Order.Compose.Q (by decide)
      (Qdepth.trans (by decide))).enlarge (by decide) (by decide)
  · exact (GroundRules.inductionAt Order.Compose.C (by decide)
      (Cdepth.trans (by decide))).enlarge (by decide) (by decide)
  · exact Pairing.ground.enlarge (by decide) (by decide)
  · exact (RawSeparate.startLaws _ h).enlarge (by decide) (by decide)

theorem orderPaid : Shared orderTheory := by
  refine ⟨liveSeven,?_⟩
  intro p hp
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
  rw [Line.read_ambient,Order.closed,Local.ambientRename,
    show (nm ∘ seven) ∘ (Fin.elim0 : Fin 0 → Fin 7) = Fin.elim0 from funext fun i => i.elim0]
  exact Stored.grow (atRanks (shortOrd q hq))

theorem orderCost (q : HF.Formula 7) (h : q ∈ orderTheory) : price q ≤ K := by
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp h
  apply capGap
  rw [Order.closed,depth_rename]
  simp only [DC.First.ordList,RawSeparate.laws,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

theorem orderLength : orderTheory.length ≤ 100 := by decide

variable {n : Nat} {Γ : List (HF.Formula n)} {f : Fin 7 → Fin n} {C D κ : Fin n}

private theorem atSite (i : Force.extend f orderTheory Γ)
    (carrier : Pf Γ (rename (two C κ) (setF carrierF)) 0)
    (order : Pf Γ (rename (two D κ) (setF edgeF)) 0)
    (lim : Pf Γ (atIndex GraphKit.Orders.limitStage κ) 0)
    (N : Fin n) : Force.OrderAt Γ ⟨C,D,N⟩ := by
  have a : Order.Inputs DC.First.ordLaws Γ (f 0) := by
    intro p hp
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hp
    have t := i _ (List.mem_map_of_mem (f:=Order.closed 7) hz)
    rw [Order.closed,Line.rename_comp] at t
    rw [closedAtInput,Line.rename_comp]
    rwa [show (fun _ : Fin 1 => f 0) ∘ (Fin.elim0 : Fin 0 → Fin 1) =
      f ∘ (Fin.elim0 : Fin 0 → Fin 7) from funext fun j => j.elim0]
  have sz : depth GraphKit.Orders.limitStage ≤ 1000 := by decide +kernel
  rw [atIndex,GraphKit.Orders.limitStage,Line.rename_and] at lim
  have r := lim.left (capGap (by rw [← Line.rename_and,depth_rename]; exact sz))
  exact DC.First.orderAt (C:=C) (s:=κ) (R:=D) a carrier order (pad r (by decide)) N

theorem preorder (i : Force.extend f orderTheory Γ)
    (carrier : Pf Γ (rename (two C κ) (setF carrierF)) 0)
    (order : Pf Γ (rename (two D κ) (setF edgeF)) 0)
    (lim : Pf Γ (atIndex GraphKit.Orders.limitStage κ) 0)
    (N : Fin n) : Force.Preorder Γ ⟨C,D,N⟩ := by
  refine ⟨atSite i carrier order lim N,?_⟩
  intro m Δ g j
  have c := carry j carrier
  have o := carry j order
  have l := carry j lim
  rw [Line.rename_comp,SetArithmetic.two_map] at c o
  rw [renIndex] at l
  exact atSite (Force.comp i j) c o l (g N)

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeInitialExclusionPreorder

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeInitialExclusionFormula
section


/-! # The last test for ruling out a container -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion
open Q5Bounds.Q5 Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open GraphKit (depth)
open Q5Bounds.Choice.SetForcing
open Q5Bounds.Choice (solution)
open Source.Forcing.Realize

def rejection : HF.Formula 6 := atomic.translate (.imp solution .bot) 0 1 2 Atomic.slots

theorem rejectionSize : depth rejection ≤ 580 := by
  have sz : depth (.imp solution .bot) ≤ 120 := by decide +kernel
  exact (Critical.forceDepth (.imp solution .bot) 0 1 2 Atomic.slots).trans (by omega)

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeInitialExclusionFormula

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeInitialExclusionLaws
section



/-! # Moving the denial and the limit-stage assertion in the same graph -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion
open Q5Bounds.Q5 Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CutoffCompactness ScopeCalculus MoveLive
open Source.Forcing.Realize.Critical
open CodeInduction.Quot
open CodeInduction
open GraphKit
open GraphKit.Premise (atIndex)
open Measure.Pinned (registered)
open Force (Pf K pad)
open private Stored.grow from Hub.ForcingGraphEntrySet
open private activate from Q5Bounds.Q5.Lower.Frontend.ForcingGraphIndexClosedInput
open private Line.rename_and from Hub.ClassCost
variable {n : Nat} {Γ : List (HF.Formula n)} {E W R L Y κ l : Fin n}

def laws (E : Fin n) : List (HF.Formula n) :=
  [registered E (.move rejection), registered E (.move Orders.limitStage)]

private theorem stageSize : depth Orders.limitStage ≤ 580 := by decide +kernel

theorem lawsPaid : Shared (laws 0) := by
  refine ⟨liveSeven,?_⟩
  intro p hp
  rw [Line.read_ambient]
  simp only [laws,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl
  · rw [registered,Local.ambientRename]
    exact Stored.grow (activate (moveAtSix rejection (by decide) rejectionSize
      (inForcing (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))
  · rw [registered,Local.ambientRename]
    exact Stored.grow (activate (moveAt Orders.limitStage (by decide) stageSize
      (inLift (.head _))))

private theorem costOf {k} (P : HF.Formula k) (arity : k ≤ 6) (sz : depth P ≤ 580) :
    price (registered E (.move P)) ≤ K := by
  apply capGap
  rw [registered,depth_rename]
  apply (Clause.depth_law _).trans
  simp only [Clause.complexity,Clause.arity]
  omega

theorem lawsCost (p : HF.Formula 7) (hp : p ∈ laws 0) : price p ≤ K := by
  rcases List.mem_cons.mp hp with rfl|hp
  · exact costOf _ (by decide) rejectionSize
  obtain rfl := List.mem_singleton.mp hp
  exact costOf _ (by decide) stageSize

theorem limits (c : Initial.Context Γ E W R L Y κ l)
    (o : Pf Γ (atIndex Orders.both κ) (2^241))
    (law : Pf Γ (registered E (.move Orders.limitStage)) 0) :
    Pf Γ (atIndex Orders.limitStage κ) (2^242) ∧
    Pf Γ (atIndex Orders.limitStage l) (2^242) := by
  have h : depth Orders.both ≤ 1000 := by decide +kernel
  rw [atIndex,Orders.both,Line.rename_and] at o
  have low : Pf Γ (atIndex Orders.limitStage κ) (2^241+24) :=
    o.right (capGap (by rw [←Line.rename_and,depth_rename]; exact h))
  have high := applyOne (stageSize.trans (by decide)) law c.ranks.1 low
  exact ⟨pad low (by decide), pad high (by decide)⟩

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeInitialExclusionLaws

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeInitialExclusionSite
section




/-! # Install the three descriptions at either rank once -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC
open Q5Bounds.Q5 Q5Bounds.Q5.Lower
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open CodeInduction.Quot
open CodeInduction
open RawUnion (Idx)
open Graph (up)
open GraphKit (ambient rankFormula levelFormula singleFormula Clause)
open GraphKit.Premise (atIndex)
open RawAccessibleNames (guard)
open Measure.Pinned (binary registered)
open VonNeumannArithmetic (entry andF functional)
open SetArithmetic (rename two)
open Force (Pf K get)
open Order.Compose (sub)
open Stored (D)
open private Stored.grow from Hub.ForcingGraphEntrySet

namespace Exclusion
open GraphKit (depth)
open GraphKit.Orders (carrierF edgeF setF limitStage)
open Force (carry ap pad comp)
open Measure.Pinned (image)
open private Line.rename_comp Line.rename_and from Hub.ClassCost
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {E W R L Y κ l p t η r x C B T U V : Fin n}

open Measure.Pinned (carrierDef orderDef)
open private renameId from Hub.CodeSetBlock

private theorem cut {a : HF.Formula n} {e : Nat}
    (h : Pf Γ a e) (sm : depth a ≤ 600) (b : Pf (a::Γ) .bot d) :
    Pf Γ .bot (max e d + 3) := by
  refine (h.cut b).enlarge ?_ (by omega)
  simp only [price,GraphKit.depth,K]
  omega

structure SiteAt (Γ : List (HF.Formula n)) (C B κ : Fin n) : Prop where
  carrier : Pf Γ (binary (setF carrierF) C κ) 0
  order : Pf Γ (binary (setF edgeF) B κ) 0
  limit : Pf Γ (atIndex limitStage κ) 0
  ground : ∃ σ, Force.extend σ orderTheory Γ

theorem SiteAt.pre (s : SiteAt Γ C B κ) (N : Fin n) : Force.Preorder Γ ⟨C,B,N⟩ := by
  obtain ⟨σ,v⟩ := s.ground
  exact preorder v s.carrier s.order s.limit N

theorem SiteAt.map (s : SiteAt Γ C B κ) (i : Force.extend f Γ Δ) :
    SiteAt Δ (f C) (f B) (f κ) := by
  have a := carry i s.carrier
  have b := carry i s.order
  have u := carry i s.limit
  rw [Measure.Pinned.renBinary] at a b
  rw [renIndex] at u
  obtain ⟨σ,v⟩ := s.ground
  exact ⟨a,b,u,_,comp v i⟩

theorem withSite {σ : Fin 7 → Fin n} (paid : Force.extend σ orderTheory Γ)
    (c : Pf Γ (binary (setF carrierF) C κ) 1325)
    (b : Pf Γ (binary (setF edgeF) B κ) 1325)
    (l : Pf Γ (atIndex limitStage κ) (2^242))
    (go : ∀ {Δ}, Force.extend id Γ Δ → SiteAt Δ C B κ → Pf Δ .bot d) :
    Pf Γ .bot (max d (2^242) + 9) := by
  let A := binary (setF carrierF) C κ
  let D := binary (setF edgeF) B κ
  let L := atIndex limitStage κ
  have i := Force.addContext Γ A
  have j := Force.addContext (A :: Γ) D
  have r := Force.addContext (D :: A :: Γ) L
  have k : Force.extend id Γ (L :: D :: A :: Γ) := comp (comp i j) r
  have h := go k ⟨get (.tail _ (.tail _ (.head _))),get (.tail _ (.head _)),get (.head _),
    _,comp paid k⟩
  have hl : depth L ≤ 600 := by
    unfold L atIndex
    rw [GraphKit.depth_rename]
    decide +kernel
  have ha : depth A ≤ 600 := (GraphKit.depth_rename ..).le.trans (carrierDef.size.trans (by decide))
  have hb : depth D ≤ 600 := (GraphKit.depth_rename ..).le.trans (orderDef.size.trans (by decide))
  have w := cut (l.weaken (fun _ h => .tail D (.tail A h))) hl h
  have v := cut (b.weaken (fun _ h => .tail A h)) hb w
  exact pad (cut c ha v) (by omega)

end Exclusion

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeInitialExclusionSite

-- BEGIN Q5Bounds.Q5.Lower.Frontend.ForcingSignedTags
section



/-! # Pulling out one registered four-slot subtest -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Measure.Pinned.Signed
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open GraphKit (depth depth_rename depth_and depth_ex)
open Force (Pf K get ap pad carry T Site valid named tr edge)
open SetArithmetic (rename two three)
open Q5Bounds.Choice.Relativize (rel)
variable {n m d k h r : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {u v a b : HF.Formula n} {E : Site n} {U p X Y : Fin n}

open GraphKit (Clause NameTests)
open Source.Forcing.Realize (tests)
open Q5Bounds.DoughertyJech.Embeddings.Relations (resultF Basic subF)
open private Line.rename_comp Line.rename_and Line.rename_ex
  from Hub.ClassCost
variable {e x y z w x' y' z' w' H H' V : Fin n}

open Q5Bounds.Frontend.SetProof.Order (added)
open Order.Compose (Hit)
open Source.Forcing.Realize (branch operations tables op)
variable {P Q : HF.Formula 4} {f : Fin n → Fin m}

theorem belowImage (down : Pf Γ (downward e) h) (im : Pf Γ (entry e H H') h)
    (m : Pf Γ (.mem x H) h) : Pf Γ (image e x) (h+8) := by
  have g := Hit.mk down (show depth (downward e) ≤ 430 from of_decide_eq_true rfl)
  have b : Hit Γ ((entry e H H').imp
      (.all (.imp (.mem 0 H.succ) (image e.succ 0)))) (h+4) :=
    (g.atSlot H).atSlot H'
  have t : Hit Γ ((HF.Formula.mem x H).imp (image e x)) (max (h+4) h+3) :=
    (b.ap im).atSlot x
  exact Force.pad (t.ap m).pf (by omega)

structure Tags (Γ : List (HF.Formula n)) (e H : Fin n) (h : Nat) : Prop where
  graph : Registry Γ e
  box : Absolute.Box Γ H h
  paid : 568 ≤ h
  pair : Order.pairLaw n ∈ Γ
  witness : ∃ H', Pf Γ (entry e H H') h
  down : Pf Γ (downward e) h
  bits : ∀ j, ∃ i i', Pf Γ (.mem i H) h ∧ Pf Γ (entry e i i') h ∧
    Pf Γ (flag i j) h ∧ Pf Γ (flag i' j) h

theorem Tags.map (b : Tags Γ e H h) (u : Force.extend f Γ Δ) : Tags Δ (f e) (f H) h := by
  obtain ⟨w,hw⟩ := b.witness
  refine ⟨b.graph.map u,b.box.map u,b.paid,u _ b.pair,⟨f w,carry u hw⟩,carry u b.down,?_⟩
  intro j
  obtain ⟨i,i',l,r,t,s⟩ := b.bits j
  refine ⟨f i,f i',carry u l,carry u r,?_,?_⟩
  · cases j <;> exact carry u t
  · cases j <;> exact carry u s

def Sends (Γ : List (HF.Formula n)) (e H : Fin n) (P : HF.Formula 4) (h k : Nat) : Prop :=
  ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ {x y z w x' y' z' w' : Fin m} {d : Nat}, h ≤ d →
      Pf Δ (.mem x (f H)) d → Pf Δ (entry (f e) x x') d →
      Pf Δ (entry (f e) y y') d → Pf Δ (entry (f e) z z') d →
      Pf Δ (entry (f e) w w') d → Pf Δ (payload P x y z w) d →
      Pf Δ (payload P x' y' z' w') (d+k)

theorem Tags.sends (b : Tags Γ e H h) (u : Clause.move P ∈ tests.clauses)
    (s : depth P ≤ 470) : Sends Γ e H P h 122 := by
  intro m Δ f i x y z w x' y' z' w' d pay _ l j k a p
  exact sendFour (b.graph.map i) u s (b.paid.trans pay) l j k a p

theorem Sends.step (t : Sends Γ e H (Source.Forcing.Realize.branch P Q) h k) (b : Tags Γ e H h)
    (s : depth P ≤ 470) (r : depth Q ≤ 470) (j : Bool) :
    Sends Γ e H (if j then Q else P) h (k+2^16) := by
  intro m Δ f scope x y z w x' y' z' w' d pay mx xx yy zz ww p
  have tag := b.map scope
  have pay' := tag.paid.trans pay
  obtain ⟨i,i',mi,ii,li,li'⟩ := tag.bits j
  obtain ⟨D,im⟩ := tag.witness
  let O := ordered i.succ x.succ 0
  let Λ := O :: Δ.map (rename Fin.succ)
  have u := added O Δ
  have oo : Pf Λ O 0 := get List.mem_cons_self
  have mo : Pf Λ (.mem 0 (f H).succ) (d+33) :=
    ((tag.box.map u).grow pay).pair (x:=i.succ) (y:=x.succ)
      (Force.pad (carry u mi) pay) (carry u mx) (Force.pad oo (by decide))
  have src : Pf Λ (payload (Source.Forcing.Realize.branch P Q) 0 y.succ z.succ w.succ) (d+88) := by
    have q := carry u p
    rw [renPayload] at q
    have l : Pf Λ (flag i.succ j) h := by cases j <;> exact carry u li
    exact pack s r j (Force.pad l pay) (Force.pad oo (by omega)) q
  have a : Pf Λ (image (f e).succ 0) (d+41) :=
    belowImage (H:=(f H).succ) (H':=D.succ) (h:=d+33) (Force.pad (carry u tag.down) (by omega))
      (Force.pad (carry u im) (by omega)) mo
  let A := entry (f e).succ.succ 1 0
  let Ξ := A :: Λ.map (rename Fin.succ)
  have v := added A Λ
  have uv := Force.comp u v
  have no : Pf Ξ A 0 := get List.mem_cons_self
  have po : Pf Ξ (ordered i'.succ.succ x'.succ.succ 0) (d+98) :=
    sendThree (tag.graph.map uv) pay' (x:=i.succ.succ) (y:=x.succ.succ) (z:=1)
      (Force.pad (carry uv ii) pay) (carry uv xx) (Force.pad no (by omega)) (Force.pad (carry v oo) (by omega))
  have dst : Pf Ξ (payload (Source.Forcing.Realize.branch P Q) 0 y'.succ.succ z'.succ.succ w'.succ.succ)
      (d+88+k) := by
    have sr := carry v src
    rw [renPayload] at sr
    exact t (Force.comp scope uv) (x:=1) (y:=y.succ.succ) (z:=z.succ.succ)
      (w:=w.succ.succ) (by omega) (Force.pad (carry v mo) (by omega)) (Force.pad no (by omega))
      (Force.pad (carry uv yy) (by omega)) (Force.pad (carry uv zz) (by omega))
      (Force.pad (carry uv ww) (by omega)) sr
  have lf : Pf Ξ (flag i'.succ.succ j) h := by cases j <;> exact carry uv li'
  let S := if j then Q else P
  have sd : depth S ≤ 470 := by unfold S; split <;> assumption
  let G := payload S x' y' z' w'
  have gd : depth G ≤ 470 := (depth_rename ..).le.trans sd
  have child : Pf Ξ (rename Fin.succ (rename Fin.succ G)) (d+98+k+8288) := by
    unfold G
    rw [renPayload,renPayload]
    exact unpack s r j (tag.box.eqs.map uv) (Force.pad lf (by omega))
      (Force.pad po (by omega)) (Force.pad dst (by omega))
  have c := a.exE (q:=rename Fin.succ G) child (of_decide_eq_true rfl)
    (by simp only [price,K,depth_rename]; omega)
  exact Force.pad ((Order.makePairs tag.pair i x).exE (q:=G) c (of_decide_eq_true rfl)
    (by unfold price K; omega)) (by omega)

end Q5Bounds.Frontend.SetProof.Measure.Pinned.Signed
end
end
-- END Q5Bounds.Q5.Lower.Frontend.ForcingSignedTags

-- BEGIN Q5Bounds.Q5.Lower.Frontend.ForcingSignedTests
section




/-! # Reading all twelve tagged tests from the actual registry -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Measure.Pinned.Signed
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open GraphKit (depth depth_rename depth_and depth_ex)
open Force (Pf K get ap pad carry T Site valid named tr edge)
open SetArithmetic (rename two three)
open Q5Bounds.Choice.Relativize (rel)
variable {n m d k h r : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {u v a b : HF.Formula n} {E : Site n} {U p X Y : Fin n}

open GraphKit (Clause NameTests)
open Source.Forcing.Realize (tests)
open Q5Bounds.DoughertyJech.Embeddings.Relations (resultF Basic subF)
open private Line.rename_comp Line.rename_and Line.rename_ex
  from Hub.ClassCost
variable {e x y z w x' y' z' w' H H' V : Fin n}

open Source.Forcing.Realize (branch operations tables op checkTest)
open private Source.Forcing.Realize.operations_depth Source.Forcing.Realize.tables_depth
  from Hub.GraphNameSet
open private LaverWA0.VonNeumannArithmetic.neg from Q5Bounds.Theory.VonNeumannArithmetic
open Q5Bounds.Choice.SetForcing (atomic)
open GraphKit (closedF)
variable {P Q : HF.Formula 4}

private def Tagged (Γ : List (HF.Formula n)) (e H : Fin n) (P : HF.Formula 4) (h k : Nat) :=
  depth P ≤ 470 ∧ Sends Γ e H P h k

private theorem splitTest (b : Tags Γ e H h) (t : Tagged Γ e H (Source.Forcing.Realize.branch P Q) h k) :
    Tagged Γ e H P h (k+2^16) ∧ Tagged Γ e H Q h (k+2^16) := by
  have d := t.1
  simp only [Source.Forcing.Realize.branch,depth_ex,depth_and,orF,
    LaverWA0.VonNeumannArithmetic.neg,depth,depth_rename] at d
  have l : depth P ≤ 470 := by omega
  have r : depth Q ≤ 470 := by omega
  exact ⟨⟨l,fun i => Sends.step (k:=k) (P:=P) (Q:=Q) (fun j => t.2 j) b l r false i⟩,
    ⟨r,fun i => Sends.step (k:=k) (P:=P) (Q:=Q) (fun j => t.2 j) b l r true i⟩⟩

theorem Tags.operation (b : Tags Γ e H h) (i : Basic) :
    Sends Γ e H (op i) h (122 + 3*2^16) := by
  have a : Clause.move operations ∈ tests.additional :=
    .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))
  have k : Tagged Γ e H operations h 122 :=
    ⟨Source.Forcing.Realize.operations_depth,fun i => b.sends (List.mem_append_right _ a)
      Source.Forcing.Realize.operations_depth i⟩
  unfold operations at k
  obtain ⟨l,r⟩ := splitTest b k
  obtain ⟨ll,lr⟩ := splitTest b l
  obtain ⟨rl,rr⟩ := splitTest b r
  cases i
  · exact fun {_ _ _} i => (splitTest b ll).1.2 i
  · exact fun {_ _ _} i => (splitTest b ll).2.2 i
  · exact fun {_ _ _} i => (splitTest b lr).1.2 i
  · exact fun {_ _ _} i => (splitTest b lr).2.2 i
  · exact fun {_ _ _} i => (splitTest b rl).1.2 i
  · exact fun {_ _ _} i => (splitTest b rl).2.2 i
  · exact fun {_ _ _} i => (splitTest b rr).1.2 i
  · exact fun {_ _ _} i => (splitTest b rr).2.2 i

theorem Tags.tableTests (b : Tags Γ e H h) :
    Sends Γ e H (GraphKit.Table.specF atomic.equal) h (122 + 2*2^16) ∧
    Sends Γ e H (GraphKit.Table.specF atomic.member) h (122 + 2*2^16) ∧
    Sends Γ e H (closedF 0) h (122 + 2*2^16) ∧
    Sends Γ e H checkTest h (122 + 2*2^16) := by
  have a : Clause.move Source.Forcing.Realize.tables ∈ tests.additional :=
    .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))
  have k : Tagged Γ e H Source.Forcing.Realize.tables h 122 :=
    ⟨Source.Forcing.Realize.tables_depth,fun i => b.sends (List.mem_append_right _ a)
      Source.Forcing.Realize.tables_depth i⟩
  unfold Source.Forcing.Realize.tables at k
  obtain ⟨l,r⟩ := splitTest b k
  obtain ⟨ll,lr⟩ := splitTest b l
  obtain ⟨rl,rr⟩ := splitTest b r
  exact ⟨fun i => ll.2 i, fun i => lr.2 i, fun i => rl.2 i, fun i => rr.2 i⟩

open private renameId from Hub.CodeSetBlock

/-- The five memberships, closure and two specifications are needed only on the
source side. Both rooms use the original linked slots, including the tables. -/
theorem Tags.rooms {F : Site n} {Z W : Fin n}
    (b : Tags Γ e H h) (pay : T+709 ≤ h)
    (uh : Pf Γ (.mem U H) h) (uv : Pf Γ (entry e U V) h)
    (cc : Pf Γ (entry e E.carrier F.carrier) h)
    (dd : Pf Γ (entry e E.order F.order) h)
    (ss : Pf Γ (entry e E.names F.names) h)
    (xz : Pf Γ (entry e X Z) h) (yw : Pf Γ (entry e Y W) h)
    (cl : Pf Γ (closedF U) h)
    (c : Pf Γ (.mem E.carrier U) h) (d : Pf Γ (.mem E.order U) h)
    (s : Pf Γ (.mem E.names U) h) (l : Pf Γ (.mem X U) h) (r : Pf Γ (.mem Y U) h)
    (eq : Pf Γ (spec atomic.equal E X) h) (mem : Pf Γ (spec atomic.member E Y) h) :
    Room Γ E U X Y (h+30+(122+2*2^16)+747) ∧ Room Γ F V Z W (h+30+(122+2*2^16)+747) := by
  have box : Absolute.Box Γ U h := ⟨b.box.eqs,cl,b.box.paid⟩
  have widen : h ≤ h+30+(122+2*2^16) := by omega
  refine ⟨fun i => Absolute.roomOfBox (box.grow widen) (pay.trans widen)
    (Force.pad c widen) (Force.pad d widen) (Force.pad s widen) (Force.pad l widen) (Force.pad r widen)
    (Force.pad eq widen) (Force.pad mem widen) i,?_⟩
  have i : Force.extend id Γ Γ := by intro v hv; rwa [renameId]
  obtain ⟨ae,am,ac,_⟩ := b.tableTests
  have tv : Pf Γ (closedF V) (h+30+(122+2*2^16)) :=
    ac i (d:=h+30) (x:=U) (x':=V) (y:=U) (y':=V) (z:=U) (z':=V) (w:=U) (w':=V)
      (by omega) (Force.pad uh (by omega)) (Force.pad uv (by omega)) (Force.pad uv (by omega))
      (Force.pad uv (by omega)) (Force.pad uv (by omega)) (Force.pad cl (by omega))
  have vb : Absolute.Box Γ V (h+30+(122+2*2^16)) := ⟨b.box.eqs,tv,by have := b.paid; omega⟩
  have pass {x x' : Fin n} (j : Pf Γ (entry e x x') h) (m : Pf Γ (.mem x U) h) :
      Pf Γ (.mem x' V) (h+30+(122+2*2^16)) := Force.pad (b.graph.member j uv m) (by omega)
  have xe : Pf Γ (spec atomic.equal F Z) (h+30+(122+2*2^16)) :=
    ae i (d:=h+30) (x:=X) (x':=Z) (y:=E.carrier) (y':=F.carrier)
      (z:=E.order) (z':=F.order) (w:=E.names) (w':=F.names) (by omega)
      (b.box.below uh l) (Force.pad xz (by omega)) (Force.pad cc (by omega))
      (Force.pad dd (by omega)) (Force.pad ss (by omega)) (Force.pad eq (by omega))
  have ym : Pf Γ (spec atomic.member F W) (h+30+(122+2*2^16)) :=
    am i (d:=h+30) (x:=Y) (x':=W) (y:=E.carrier) (y':=F.carrier)
      (z:=E.order) (z':=F.order) (w:=E.names) (w':=F.names) (by omega)
      (b.box.below uh r) (Force.pad yw (by omega)) (Force.pad cc (by omega))
      (Force.pad dd (by omega)) (Force.pad ss (by omega)) (Force.pad mem (by omega))
  exact fun {_ _ _} i => Absolute.roomOfBox vb (by omega) (pass cc c) (pass dd d) (pass ss s)
    (pass xz l) (pass yw r) xe ym i

end Q5Bounds.Frontend.SetProof.Measure.Pinned.Signed
end
end
-- END Q5Bounds.Q5.Lower.Frontend.ForcingSignedTests

-- BEGIN Q5Bounds.Q5.Lower.Frontend.ForcingCrossLower
section


/-! # The cut of a valid final condition preserves inclusion of literal names -/

noncomputable section
namespace Q5Bounds.Frontend.SetProof.Order.Compose.Joint.Ordinals
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open GraphKit (depth depth_rename depth_and depth_ex)
open Force (Pf K get ap pad carry comp T)
open SetArithmetic (rename two three)
open private Line.rename_and Line.rename_ex Line.rename_comp from Hub.ClassCost
open GraphKit.Orders (stepF regularF coordinateF inLevelF cutF dep_step
  dep_coord dep_cut dep_raw dep_in dep_triple dep_con dep_fire relationF dep_relation
  edgeF carrierF dep_edge dep_set)
open Prepared.Bearing.HeadSite
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {x y z u v w g s t r a b c i j : Fin n} {f : Fin n → Fin m}
variable {α : Fin 19 → Fin n} {Ω : List (HF.Formula 1)} {R S : Fin n}
open private shortCut from Hub.ForcingJointSetup
open Atoms.EqLogic (eqAt memAt carryEq carryActive)
open Atoms.Mem (found link moveFound)
open Force (N Site)
open Measure.Pinned (sourceSite targetSite)
open GraphKit.NameTests (nameSet)
variable {A E : Site n} {p q : Fin n}

namespace Literal

open Foundation.Chain (eval box)
open Atoms.EqLogic (renEq active Side)
open Line.Ground (beforeF)
open Foundation.Chain (viaActive carryEval)
attribute [local irreducible] Force.tr

open Atoms.EqLogic (included liftLower liftChild lower selectChild carryIncl atLower atChild
  introLower introChild)
attribute [local irreducible] Atoms.EqLogic.active

open Atoms.EqLogic (transAt carryTwo)
open Force (tr)

private theorem deny (s : Scope Γ Ω α R S a) (t : Scope Γ Ω α R S b)
    (ih : Children Γ α R S u b) (pt : Point Γ α p c)
    (inc : Pf Γ (included (targetSite α) p a b) Atoms.EqLogic.H)
    (vc : Pf Γ (.mem c (α 3)) 0) (vd : Pf Γ (.mem w (α 3)) 0) (dc : Pf Γ (entry R w c) 0)
    (act : Pf Γ (Atoms.EqLogic.active (sourceSite α R S) w u a) 0)
    (ve : Pf Γ (.mem v (α 3)) 0) (ed : Pf Γ (entry R v w) 0)
    (no : Pf Γ (tr (sourceSite α R S) v (two u b) (N (.mem 0 1))) 0) :
    Pf Γ .bot (2*T+973) := by
  have o := earlyPreorder s.introHead s.car s.desc S
  have ec := transAt (p:=c) (q:=w) (u:=v) o (pad vc (by decide)) (pad vd (by decide))
    (pad ve (by decide)) (pad ed (by decide)) (pad dc (by decide))
  refine pad (s.withJoint (u:=v) (d:=2*T+925) pt (pad ec (by decide)) ?_) (by decide)
  intro m Δ f j r vr rp re
  refine pad ((s.map j).withCut (p:=r) (d:=2*T+877) vr ?_) (by decide)
  intro l Ξ g k z zpt
  have h := comp j k
  exact atJoint (w:=g (f w)) (u:=g (f u)) (v:=g (f v)) (p:=g (f p))
    ((s.map j).map k) ((t.map j).map k) ((ih.map j).map k) zpt
    (carryIncl h inc) (carry h vd) (carryActive h act) (carry h ve)
    (carry h ed) (carry k rp) (carry k re) (carryTwo h no)

private theorem lowerAt (s : Scope Γ Ω α R S a) (t : Scope Γ Ω α R S b)
    (ih : Children Γ α R S u b) (pt : Point Γ α p c)
    (inc : Pf Γ (included (targetSite α) p a b) Atoms.EqLogic.H)
    (vc : Pf Γ (.mem c (α 3)) 0) (vd : Pf Γ (.mem w (α 3)) 0) (dc : Pf Γ (entry R w c) 0)
    (act : Pf Γ (Atoms.EqLogic.active (sourceSite α R S) w u a) 0) :
    Pf Γ (memAt (sourceSite α R S) w u b) (2*T+984) := by
  let E := sourceSite α R S
  have reg := Atoms.memRegularAt (earlyPreorder s.introHead s.car s.desc S) w u b
  refine ap (e:=2*T+983) (ap reg vd) ?_
  refine Force.impI (Γ:=Γ) (w:=E) (p:=w) (σ:=two u b) (a:=N (.mem 0 1))
    (b:=.bot) (d:=2*T+973) (by decide) ?_
  rw [tr,Superhuge.GroundTransfer.Restricted.translate]
  have j := Force.intoBelow Γ E w (two u b) (N (.mem 0 1))
  refine deny (w:=w.succ) (u:=u.succ) (v:=0) (s.map j) (t.map j) (ih.map j) (pt.map j)
    (carryIncl j inc) (carry j vc) (carry j vd) (carry j dc) (carryActive j act)
    (get (.tail _ (.tail _ List.mem_cons_self))) (get (.tail _ List.mem_cons_self)) ?_
  rw [← SetArithmetic.two_map Fin.succ]
  exact get List.mem_cons_self

theorem inclDown (s : Scope Γ Ω α R S a) (t : Scope Γ Ω α R S b)
    (ih : Pf Γ (priorAt α R S x) 0) (side : Atoms.EqLogic.Side x y a b)
    (pt : Point Γ α p c) (vc : Pf Γ (.mem c (α 3)) 0)
    (inc : Pf Γ (included (targetSite α) p a b) Atoms.EqLogic.H) :
    Pf Γ (included (sourceSite α R S) c a b) (2*T+998) := by
  refine introduceIncl (d:=2*T+984) _ _ _ _ ?_
  intro m Δ f j r u v rp act
  have k := onSide (s.map j) (t.map j) (priorMap j ih) (side.map f) act
  exact lowerAt (w:=r) (u:=u) (s.map j) (t.map j) k (pt.map j)
    (carryIncl j inc) (carry j vc) v rp act

end Literal
end Q5Bounds.Frontend.SetProof.Order.Compose.Joint.Ordinals
end
end
-- END Q5Bounds.Q5.Lower.Frontend.ForcingCrossLower

-- BEGIN Q5Bounds.Q5.Lower.Frontend.ForcingCrossMerge
section


/-! # Both orientations of inclusion recover equality at a cut -/

noncomputable section
namespace Q5Bounds.Frontend.SetProof.Order.Compose.Joint.Ordinals.Literal

open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open GraphKit (depth depth_rename depth_and)
open GraphKit.Orders (cutF edgeF carrierF dep_edge dep_relation dep_set)
open Force (Pf K get ap pad carry comp T Site)
open SetArithmetic (rename two)
open private Line.rename_and Line.rename_comp from Hub.ClassCost
open private shortCut from Hub.ForcingJointSetup
open Atoms.EqLogic (eqAt memAt included)
open Measure.Pinned (sourceSite targetSite)
open GraphKit.NameTests (nameSet)
open Foundation.Chain (eval box)
open Line.Ground (beforeF inductionF progressiveF)
attribute [local irreducible] Force.tr

variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {x y z u p a b c : Fin n} {f : Fin n → Fin m} {A : Site n}
  {α : Fin 19 → Fin n} {Ω : List (HF.Formula 1)} {R S : Fin n}

/-- Expose both inclusions at the small height accepted by the equality equation. -/
private theorem merged (s : Scope Γ Ω α R S x) (v : Pf Γ (Force.valid A p) 0)
    (l : Pf Γ (included A p x y) (2*T+999))
    (r : Pf Γ (included A p y x) (2*T+999)) : Pf Γ (eqAt A p x y) (2*T+1005) := by
  let L := included A p x y
  let U := included A p y x
  let Ξ := U :: L :: Γ
  have i : Force.extend id Γ Ξ := comp (push Γ L) (push _ U)
  have law : Atoms.EqLogic.Expansion Ξ A := expansion (s.map i) A
  have e := Atoms.EqLogic.merge (p:=p) (x:=x) (y:=y) law
    (pad (extra U (extra L v)) (by decide)) (get (.tail _ List.mem_cons_self))
    (get List.mem_cons_self)
  have h := shortCut (extra L r) (pad e (show 2^241+30 ≤ 2*T+999 by decide))
    (small (Atoms.EqLogic.inclDepth ..)) (small (Atoms.EqLogic.eqDepth ..)) le_rfl
  exact shortCut l h (small (Atoms.EqLogic.inclDepth ..))
    (small (Atoms.EqLogic.eqDepth ..)) (by decide)

private theorem eqDown (s : Scope Γ Ω α R S x) (t : Scope Γ Ω α R S y)
    (ih : Pf Γ (priorAt α R S x) 0) (pt : Point Γ α p c)
    (vp : Pf Γ (.mem p (α 14)) 0) (vc : Pf Γ (.mem c (α 3)) 0)
    (h : Pf Γ (eqAt (targetSite α) p x y) 512) :
    Pf Γ (eqAt (sourceSite α R S) c x y) (2*T+1005) := by
  have w := Atoms.EqLogic.split (p:=p) (expansion s (targetSite α)) (pad vp (by decide)) h
  have l := inclDown (y:=y) s t ih (.inl ⟨rfl,rfl⟩) pt vc w.1
  have r := inclDown (y:=y) t s ih (.inr ⟨rfl,rfl⟩) pt vc w.2
  exact merged (A:=sourceSite α R S) (p:=c) s vc (pad l (by decide)) (pad r (by decide))

private theorem eqUp (s : Scope Γ Ω α R S x) (t : Scope Γ Ω α R S y)
    (ih : Pf Γ (priorAt α R S x) 0) (pt : Point Γ α p c)
    (vp : Pf Γ (.mem p (α 14)) 0) (vc : Pf Γ (.mem c (α 3)) 0)
    (h : Pf Γ (eqAt (sourceSite α R S) c x y) 512) :
    Pf Γ (eqAt (targetSite α) p x y) (2*T+1005) := by
  have w := Atoms.EqLogic.split (p:=c) (expansion s (sourceSite α R S)) (pad vc (by decide)) h
  have l := inclUp (y:=y) s t ih (.inl ⟨rfl,rfl⟩) pt w.1
  have r := inclUp (y:=y) t s ih (.inr ⟨rfl,rfl⟩) pt w.2
  exact merged (A:=targetSite α) (p:=p) s vp l r

theorem compareEq (s : Scope Γ Ω α R S x) (t : Scope Γ Ω α R S y)
    (ih : Pf Γ (priorAt α R S x) 0) (pt : Point Γ α p c)
    (vp : Pf Γ (.mem p (α 14)) 0) (vc : Pf Γ (.mem c (α 3)) 0) :
    Goal Γ (iffF (eqAt (targetSite α) p x y) (eqAt (sourceSite α R S) c x y)) (2*T+1031) := by
  let F := eqAt (targetSite α) p x y
  let E := eqAt (sourceSite α R S) c x y
  have i := push Γ F
  have j := push Γ E
  have l := eqDown (s.map i) (t.map i) (priorMap i ih) (pt.map i) (extra F vp) (extra F vc)
    (get List.mem_cons_self)
  have r := eqUp (s.map j) (t.map j) (priorMap j ih) (pt.map j) (extra E vp) (extra E vc)
    (get List.mem_cons_self)
  exact (done l).imp.leftRight (done r).imp

theorem proveCut (s : Scope Γ Ω α R S x) (t : Scope Γ Ω α R S y)
    (ih : Pf Γ (priorAt α R S x) 0) (vp : Pf Γ (.mem p (α 14)) 0) (c : Fin n) :
    Goal Γ (atCut (targetSite α) (sourceSite α R S) (α 9) x y p c) (2*T+1035) := by
  let C := cutF p (α 9) c
  let V := HF.Formula.mem c (α 3)
  let Ξ := V :: C :: Γ
  have i : Force.extend id Γ Ξ := comp (push Γ C) (push _ V)
  have v := extra V (extra C vp)
  have pt : Point Ξ α p c := ⟨pad v (by decide),get (.tail _ List.mem_cons_self)⟩
  have k := compareEq (s.map i) (t.map i) (priorMap i ih) pt v (get List.mem_cons_self)
  exact k.imp.imp

end Q5Bounds.Frontend.SetProof.Order.Compose.Joint.Ordinals.Literal
end
end
-- END Q5Bounds.Q5.Lower.Frontend.ForcingCrossMerge

-- BEGIN Q5Bounds.Q5.Lower.Frontend.ForcingCrossProgress
section


/-! # Closing the condition and name binders in the comparison -/

noncomputable section
namespace Q5Bounds.Frontend.SetProof.Order.Compose.Joint.Ordinals.Literal

open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open GraphKit (depth depth_rename depth_and)
open GraphKit.Orders (cutF edgeF carrierF dep_edge dep_relation dep_set)
open Force (Pf K get ap pad carry comp T Site)
open SetArithmetic (rename two)
open private Line.rename_and Line.rename_comp from Hub.ClassCost
open private shortCut from Hub.ForcingJointSetup
open Atoms.EqLogic (eqAt memAt included)
open Measure.Pinned (sourceSite targetSite)
open GraphKit.NameTests (nameSet)
open Foundation.Chain (eval box)
open Line.Ground (beforeF inductionF progressiveF)
attribute [local irreducible] Force.tr

variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {x y z u p a b c : Fin n} {f : Fin n → Fin m} {A : Site n}
  {α : Fin 19 → Fin n} {Ω : List (HF.Formula 1)} {R S : Fin n}

/-- The open table data are independent of the subject of the induction. -/
structure Tables (Γ : List (HF.Formula n)) (Ω : List (HF.Formula 1))
    (α : Fin 19 → Fin n) (R S : Fin n) : Prop where
  introHead : Force.extend α (head Ω) Γ
  col : Atoms.Equation.Instances Ω
  car : Pf Γ (Order.describes carrierF (α 3) (α 9)) 0
  desc : Pf Γ (Order.describes edgeF R (α 9)) 0
  names : Pf Γ (rename (two S (α 9)) nameSet) (T+48)

theorem Scope.tables (s : Scope Γ Ω α R S x) : Tables Γ Ω α R S :=
  ⟨s.introHead,s.col,s.car,s.desc,s.names⟩

theorem Tables.atName (t : Tables Γ Ω α R S) (h : Pf Γ (.mem x S) T) : Scope Γ Ω α R S x :=
  ⟨t.introHead,t.col,t.car,t.desc,t.names,h⟩

theorem Tables.map (t : Tables Γ Ω α R S) (i : Force.extend f Γ Δ) :
    Tables Δ Ω (f ∘ α) (f R) (f S) := by
  have c := carry i t.car
  have r := carry i t.desc
  have s := carry i t.names
  rw [Order.describes,Line.rename_comp,SetArithmetic.two_map] at c r
  rw [Line.rename_comp,SetArithmetic.two_map] at s
  exact ⟨comp t.introHead i,t.col,c,r,s⟩

private theorem provePoint (s : Scope Γ Ω α R S x) (t : Scope Γ Ω α R S y)
    (ih : Pf Γ (priorAt α R S x) 0) (p : Fin n) :
    Goal Γ (atPoint (targetSite α) (sourceSite α R S) (α 9) x y p) (2*T+1041) := by
  let V := HF.Formula.mem p (α 14)
  have i := up (V :: Γ)
  have j := comp (push Γ V) i
  have v : Pf (V :: Γ) V 0 := get List.mem_cons_self
  have k := proveCut (p:=p.succ) (s.map j) (t.map j) (priorMap j ih) (carry i v) 0
  exact k.all.imp

private theorem proveAgainst (s : Scope Γ Ω α R S x)
    (ih : Pf Γ (priorAt α R S x) 0) (y : Fin n) :
    Goal Γ (against (targetSite α) (sourceSite α R S) (α 9) x y) (2*T+1047) := by
  let V := HF.Formula.mem y S
  have i := up (V :: Γ)
  have j := comp (push Γ V) i
  have v : Pf (V :: Γ) V T := get List.mem_cons_self
  have k := provePoint (s.map j) ((s.tables.map j).atName (x:=y.succ) (carry i v))
    (priorMap j ih) 0
  exact k.all.imp

/-- The progressive step holds uniformly for all further choices of names and conditions. -/
theorem stepP (t : Tables Γ Ω α R S) (ih : Pf Γ (priorAt α R S x) 0) :
    Pf Γ (eval P (params α R S) x) (2*T+1053) := by
  let V := HF.Formula.mem x S
  have i := up (V :: Γ)
  have j := comp (push Γ V) i
  have v : Pf (V :: Γ) V T := get List.mem_cons_self
  have k := proveAgainst ((t.map j).atName (x:=x.succ) (carry i v)) (priorMap j ih) 0
  rw [evalP]
  have h : Goal Γ (claim (targetSite α) (sourceSite α R S) (α 9) x) (2*T+1053) := k.all.imp
  exact h (small (claimDepth ..))

end Q5Bounds.Frontend.SetProof.Order.Compose.Joint.Ordinals.Literal
end
end
-- END Q5Bounds.Q5.Lower.Frontend.ForcingCrossProgress

-- BEGIN Q5Bounds.Q5.Lower.Frontend.ForcingCrossInduction
section


/-! # Ordinary induction on a twice strengthened atomic comparison -/

noncomputable section
namespace Q5Bounds.Frontend.SetProof.Order.Compose.Joint.Ordinals.Literal

open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open GraphKit (depth depth_rename depth_and)
open GraphKit.Orders (cutF edgeF carrierF dep_edge dep_relation dep_set)
open Force (Pf K get ap pad carry comp T Site)
open SetArithmetic (rename two)
open private Line.rename_and Line.rename_comp from Hub.ClassCost
open private shortCut from Hub.ForcingJointSetup
open Atoms.EqLogic (eqAt memAt included)
open Measure.Pinned (sourceSite targetSite)
open GraphKit.NameTests (nameSet)
open Foundation.Chain (eval box)
open Line.Ground (beforeF inductionF progressiveF)
attribute [local irreducible] Force.tr

variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {x y z u p a b c : Fin n} {f : Fin n → Fin m} {A : Site n}
  {α : Fin 19 → Fin n} {Ω : List (HF.Formula 1)} {R S : Fin n}

open Foundation (close reopenAt)
open Foundation.Chain (boxDepth evalDepth ordinaryInput mapEval trim joinBox splitBox)
open Line.Ground (depth_induction)

def J : HF.Formula 7 := box (box P)

theorem boxBound : depth (box P) ≤ 106 := (boxDepth P).trans (Nat.add_le_add_right smallP 6)

theorem boundJ : depth J ≤ 112 := (boxDepth (box P)).trans (Nat.add_le_add_right boxBound 6)

theorem inductionDepth : depth (inductionF J) ≤ 117 := by
  rw [depth_induction]
  exact Nat.add_le_add_right boundJ 5

/-- The only extra instance used by this comparison is a closed instance
of ordinary induction, derived in the original raw theory. -/
theorem inductionBackground (b : Background Ω) : Background (ordinaryInput P :: Ω) :=
  b.consClosed (Foundation.ordinary J (by decide) (boundJ.trans (by decide))) le_rfl le_rfl

theorem openLaw (i : Force.extend α (head Ω) Γ) (ind : ordinaryInput P ∈ Ω) (R S : Fin n) :
    Pf Γ (rename (params α R S) (inductionF J)) 12 := by
  have k : closedAtInput (close (inductionF J)) ∈ setupTheory (insert Ω) :=
    setupKept (.tail _ (.tail _ ind))
  have h : Order.closed n (close (inductionF J)) ∈ Γ := ((headClosed _).map i) _ k
  exact reopenAt (params α R S) (p:=inductionF J)
    ((Nat.add_le_add_right inductionDepth 6).trans (by decide)) h

/-- An instance of P carries both predecessor boxes in the same context. -/
private theorem strengthenAt (t : Tables Γ Ω α R S)
    (ih : Pf Γ (priorAt α R S x) 0) :
    Pf Γ (eval J (params α R S) x) (2*T+1101) := by
  have v := trim (u:=box P) (boxBound.trans (by decide)) (boundJ.trans (by decide)) ih
  have r := trim (u:=P) (smallP.trans (by decide)) (boxBound.trans (by decide)) v
  have p₀ := joinBox (smallP.trans (by decide)) (stepP t ih) r
  exact joinBox (boxBound.trans (by decide)) p₀ v

private theorem advance (t : Tables Γ Ω α R S) :
    Pf Γ (rename (params α R S) (progressiveF J)) (2*T+1107) := by
  let B := priorAt (Fin.succ ∘ α) R.succ S.succ 0
  have i := Order.added B Γ
  have h := strengthenAt (x:=0) (t.map i) (get List.mem_cons_self)
  have d : depth (rename (params α R S) (progressiveF J)) ≤ 430 := by
    rw [depth_rename]
    have b := inductionDepth
    rw [inductionF,depth] at b
    omega
  have g : Goal Γ (rename (params α R S) (progressiveF J)) (2*T+1107) := by
    rw [progressiveF,rename,paramsMap,rename]
    exact (done h).imp.all
  exact g d

theorem atNameP (t : Tables Γ Ω α R S) (ind : ordinaryInput P ∈ Ω) (x : Fin n) :
    Pf Γ (eval P (params α R S) x) (2*T+1158) := by
  have z := openLaw t.introHead ind R S
  rw [inductionF,rename] at z
  have j := ap z (advance t)
  have b : depth (rename (params α R S) (.all J)) ≤ 430 := by
    rw [depth_rename,depth]
    exact (Nat.succ_le_succ boundJ).trans (by decide)
  rw [rename,paramsMap] at j b
  have h := (Hit.mk j b).atSlot x
  change Hit Γ (rename (SetProof.atSlot x)
    (eval J (params (Fin.succ ∘ α) R.succ S.succ) 0)) _ at h
  rw [mapEval,← paramsMap (α:=α) (R:=R) (S:=S) Fin.succ,
    show SetProof.atSlot x ∘ (Fin.succ ∘ params α R S) = params α R S
    from rfl] at h
  have q := (splitBox (u:=box P) (boxBound.trans (by decide)) h.pf).1
  exact (splitBox (u:=P) (smallP.trans (by decide)) q).1

end Q5Bounds.Frontend.SetProof.Order.Compose.Joint.Ordinals.Literal
end
end
-- END Q5Bounds.Q5.Lower.Frontend.ForcingCrossInduction

-- BEGIN Q5Bounds.Q5.Lower.Frontend.ForcingCrossAtoms
section


/-! # The literal membership and equality laws on either side of a cut -/

noncomputable section
namespace Q5Bounds.Frontend.SetProof.Order.Compose.Joint.Ordinals.Literal

open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open GraphKit (depth depth_rename depth_and)
open GraphKit.Orders (cutF edgeF carrierF dep_edge dep_relation dep_set)
open Force (Pf K get ap pad carry comp T Site)
open SetArithmetic (rename two)
open private Line.rename_and Line.rename_comp from Hub.ClassCost
open private shortCut from Hub.ForcingJointSetup
open Atoms.EqLogic (eqAt memAt included)
open Measure.Pinned (sourceSite targetSite)
open GraphKit.NameTests (nameSet)
open Foundation.Chain (eval box)
open Line.Ground (beforeF inductionF progressiveF)
attribute [local irreducible] Force.tr

variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {x y z u p a b c : Fin n} {f : Fin n → Fin m} {A : Site n}
  {α : Fin 19 → Fin n} {Ω : List (HF.Formula 1)} {R S : Fin n}

open Foundation.Chain (ordinaryInput evalDepth)
open Prepared Prepared.Bearing

/-- Both literal atomic comparisons at a specified cut, with the actual name slots. -/
def both (α : Fin 19 → Fin n) (R S p c x y : Fin n) :=
  andF (iffF (eqAt (targetSite α) p x y) (eqAt (sourceSite α R S) c x y))
    (iffF (memAt (targetSite α) p x y) (memAt (sourceSite α R S) c x y))

theorem bothDepth (α : Fin 19 → Fin n) (R S p c x y : Fin n) :
    depth (both α R S p c x y) ≤ 93 := by
  have u := Atoms.EqLogic.eqDepth (targetSite α) p x y
  have v := Atoms.EqLogic.eqDepth (sourceSite α R S) c x y
  have a : depth (memAt (targetSite α) p x y) ≤ 86 := Atoms.Mem.memDepth ..
  have b : depth (memAt (sourceSite α R S) c x y) ≤ 86 := Atoms.Mem.memDepth ..
  simp only [both,iffF,depth_and,depth]
  omega

private theorem compareMember (s : Scope Γ Ω α R S y) (ih : Children Γ α R S x y)
    (pt : Point Γ α p c) :
    Goal Γ (iffF (memAt (targetSite α) p x y) (memAt (sourceSite α R S) c x y)) (2*T+943) := by
  let F := memAt (targetSite α) p x y
  let E := memAt (sourceSite α R S) c x y
  have i := push Γ F
  have j := push Γ E
  have l := memberDown (s.map i) (ih.map i) (pt.map i) (get List.mem_cons_self)
  have r := memberUp (s.map j) (ih.map j) (pt.map j) (get List.mem_cons_self)
  exact (done l).imp.leftRight (done r).imp

private theorem together (s : Scope Γ Ω α R S y)
    (nx : Pf Γ (.mem x S) T) (pt : Point Γ α p c)
    (h : Pf Γ (eval P (params α R S) x) T) :
    Pf Γ (both α R S p c x y) (2*T+967) := by
  have z := specializeP (x:=x) (z:=y) s.introHead h
    (pad nx (by decide)) (pad s.ny (by decide)) pt
  have k := childrenOfP s (pad nx (by decide)) h
  have g : Goal Γ (both α R S p c x y) (2*T+967) :=
    (done z.pf).leftRight (compareMember s k pt)
  exact g (small (bothDepth ..))

theorem atomsAt (s : Scope Γ Ω α R S y) (ind : ordinaryInput P ∈ Ω)
    (nx : Pf Γ (.mem x S) T) (pt : Point Γ α p c) :
    Pf Γ (both α R S p c x y) (2*T+1161) := by
  let H := eval P (params α R S) x
  have j := push Γ H
  have z := atNameP s.tables ind x
  have h := together (x:=x) (s.map j) (extra H nx) (pt.map j) (get List.mem_cons_self)
  have q : depth H ≤ 430 := by
    unfold H
    rw [evalDepth]
    exact small smallP
  exact shortCut z (pad h (show 2*T+967 ≤ 2*T+1158 by decide)) q (small (bothDepth ..)) le_rfl

/-- The earlier carrier description comes from the head. Cut both descriptions
into the proof once around the induction and reuse the supplied early name table. -/
theorem atoms (i : Force.extend α (head Ω) Γ) (col : Atoms.Equation.Instances Ω)
    (ind : ordinaryInput P ∈ Ω) (desc : Pf Γ (Order.describes edgeF R (α 9)) (T+48))
    (names : Pf Γ (rename (two S (α 9)) nameSet) (T+48))
    (nx : Pf Γ (.mem x S) T) (ny : Pf Γ (.mem y S) T) (pt : Point Γ α p c) :
    Pf Γ (both α R S p c x y) (2*T+1167) := by
  let C := Order.describes carrierF (α 3) (α 9)
  let D := Order.describes edgeF R (α 9)
  let Ξ := D :: C :: Γ
  have j : Force.extend id Γ Ξ := comp (push Γ C) (push _ D)
  have sc : Scope Ξ Ω α R S y :=
    ⟨(fun _ m => .tail _ (.tail _ (i _ m))),col,get (.tail _ List.mem_cons_self),get List.mem_cons_self,
      extra D (extra C names),carry j ny⟩
  have h := atomsAt (x:=x) sc ind (carry j nx) (pt.map j)
  have car := carry i (HeadSite.facts (setupTheory (insert Ω))).sourceE
  rw [Line.rename_comp,SetArithmetic.two_map] at car
  have c₀ : depth C ≤ 430 := (depth_rename ..).le.trans
    (dep_set carrierF ((dep_relation 1 0 0).trans (by decide)))
  have d₀ : depth D ≤ 430 := (depth_rename ..).le.trans (dep_set _ dep_edge)
  have b := small (bothDepth α R S p c x y)
  have l := shortCut (extra C desc) h d₀ b (by decide)
  exact shortCut car l c₀ b (by decide)

end Q5Bounds.Frontend.SetProof.Order.Compose.Joint.Ordinals.Literal
end
end
-- END Q5Bounds.Q5.Lower.Frontend.ForcingCrossAtoms

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteRankCollectionRules
section






/-! # Ground instances for the old and final forcing tests -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Collection
open Q5Bounds.Q5.Lower
open LaverWA0
open GraphKit (depth)
open GraphKit.Orders (carrierF edgeF)
open GroundRules (Rule)
open Q5Bounds.Choice.SetForcing (atomic)
open Q5Bounds.DoughertyJech.Embeddings.Relations (Basic)
open private GraphKit.Table.testF from Hub.GraphNameSet

namespace Paid

open Order.Compose.Joint.Ordinals.Literal (J boundJ)

def compare : Rule := Rule.induct J (by decide) (boundJ.trans (by decide))
def power : Rule :=
  ⟨0,Hierarchy.FirstHead.powerLaw,by decide,by decide,
    32768,14147,Hierarchy.Power.ground,by decide,by decide⟩
def carrier : Rule := Rule.separate carrierF (by decide)
  ((GraphKit.Orders.dep_relation 1 0 0).trans (by decide))
def edge : Rule := Rule.separate edgeF (by decide) (GraphKit.Orders.dep_edge.trans (by decide))
def equality : Rule := Rule.separate (GraphKit.Table.testF atomic.equal) (by decide) (by decide +kernel)
def membership : Rule := Rule.separate (GraphKit.Table.testF atomic.member) (by decide) (by decide +kernel)

theorem opSmall (op : Basic) :
    depth (Q5Bounds.DoughertyJech.Embeddings.Relations.formula op) ≤ 1000 := by
  cases op <;> decide +kernel

def operation (op : Basic) : Rule :=
  Rule.separate (Q5Bounds.DoughertyJech.Embeddings.Relations.formula op) (by decide) (opSmall op)

end Paid

def rules : List Rule := [
  Paid.compare, Paid.power, Paid.carrier, Paid.edge, Paid.equality, Paid.membership,
  Paid.operation .bot, Paid.operation .imp, Paid.operation .eq, Paid.operation .mem,
  Paid.operation .all, Paid.operation .first, Paid.operation .lift, Paid.operation .const]

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Collection
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteRankCollectionRules

-- BEGIN Q5Bounds.Q5.Lower.Frontend.ForcingSignedScope
section




/-! The eight Separation instances needed to compute formula truth sets. Only source subsets need a place in the enclosing box. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Measure.Pinned.Signed
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open GraphKit (depth depth_rename depth_and depth_ex)
open Force (Pf K get ap pad carry T Site valid named tr edge)
open SetArithmetic (rename two three)
open Q5Bounds.Choice.Relativize (rel)
open Q5Bounds.DoughertyJech.Embeddings.Relations (formula resultF Basic subF)
open private Line.rename_comp Line.rename_and Line.rename_ex
  from Hub.ClassCost
open Order.Compose (Hit Goal done)
open GroundRules (Rule Ready)
open Search.Reflection.Operation.Forward.Joint.Lookup.Listing
variable {n m d k h r : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {P Q : HF.Formula n} {e H U V A B R A' B' R' x y z : Fin n}
    {i : Basic}

theorem formulaSize (i : Basic) : depth (formula i) ≤ 100 := by
  cases i <;> decide +kernel

theorem ruleIn (i : Basic) : Collection.Paid.operation i ∈ Collection.rules := by
  cases i <;> simp only [Collection.rules,List.mem_cons,List.not_mem_nil,or_false,
    or_true,true_or]

structure Scope (Γ : List (HF.Formula n)) (e H U V : Fin n) (h : Nat) : Prop where
  tags : Tags Γ e H h
  left : Absolute.Box Γ U h
  right : Absolute.Box Γ V h
  linked : Pf Γ (entry e U V) h
  small : Pf Γ (.mem U H) h
  paid : T ≤ h
  sep : GroundRules.Ready Γ Collection.rules
  subs : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ R, Pf Δ (subF (f U) R) 96 → Pf Δ (.mem R (f H)) h

theorem Scope.map (a : Scope Γ e H U V h) (j : Force.extend f Γ Δ) :
    Scope Δ (f e) (f H) (f U) (f V) h :=
  ⟨a.tags.map j,a.left.map j,a.right.map j,carry j a.linked,carry j a.small,
    a.paid,a.sep.map j,fun l => a.subs (Force.comp j l)⟩

end Q5Bounds.Frontend.SetProof.Measure.Pinned.Signed
end
end
-- END Q5Bounds.Q5.Lower.Frontend.ForcingSignedScope

-- BEGIN Q5Bounds.Q5.Lower.Frontend.ForcingSignedPoint
section


/-! The common interface between transport of an ordinary formula and transport of the compiled forcing table. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Measure.Pinned.Signed
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open GraphKit (depth depth_rename depth_and depth_ex)
open Force (Pf K get ap pad carry T Site valid named tr edge)
open SetArithmetic (rename two three)
open Q5Bounds.Choice.Relativize (rel)
open Q5Bounds.DoughertyJech.Embeddings.Relations (formula resultF Basic subF)
open private Line.rename_comp Line.rename_and Line.rename_ex
  from Hub.ClassCost
open Order.Compose (Hit Goal done)
open GroundRules (Rule Ready)
open Search.Reflection.Operation.Forward.Joint.Lookup.Listing
variable {n m d k h r : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {P Q : HF.Formula n} {e H U V A B R A' B' R' x y z : Fin n}
    {i : Basic}

namespace Calc

open GraphKit.Table (compile hasF)

/-- A pair of construction continuations is entered sequentially. The cost
is therefore proportional to formula size before compiling the table. -/
def mass : {r : Nat} → HF.Formula r → Nat
  | _, .bot | _, .mem .. | _, .eq .. => 1
  | _, .imp a b => mass a + mass b + 1
  | _, .all a => mass a + 1

private theorem boundMass (a : HF.Formula r) : mass a + 1 ≤ 2^(depth a+1) := by
  induction a with
  | bot | eq | mem => exact le_rfl
  | imp a b l t =>
    have x : 2^(depth a+1) ≤ 2^(max (depth a) (depth b)+1) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    have y : 2^(depth b+1) ≤ 2^(max (depth a) (depth b)+1) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    rw [mass,depth,pow_succ]
    omega
  | all a l =>
    rw [mass,depth,pow_succ]
    omega

private theorem compileMass (a : HF.Formula r) (p c d s e b : Fin n) (σ : Fin r → Fin n) :
    mass (compile a p c d s e b σ) ≤ mass a * 2^14 := by
  induction a generalizing n with
  | bot | eq | mem => exact of_decide_eq_true rfl
  | imp a b l v =>
    have a₁ := l 0 c.succ d.succ s.succ e.succ b.succ (Fin.succ ∘ σ)
    have b₁ := v 0 c.succ d.succ s.succ e.succ b.succ (Fin.succ ∘ σ)
    have sm : mass (entry d.succ 0 p.succ) ≤ 512 := of_decide_eq_true rfl
    simp only [compile,mass]
    omega
  | all a l =>
    have a₁ := l p.succ c.succ d.succ s.succ e.succ b.succ (Fin.cases 0 (Fin.succ ∘ σ))
    simp only [compile,mass]
    omega

private theorem smallMass (a : HF.Formula r) (small : depth a ≤ 100) : mass a ≤ 2^101 :=
  (Nat.le_succ _).trans ((boundMass a).trans (Nat.pow_le_pow_right (by decide) (by omega)))

theorem massOrdinary (a : HF.Formula r) (small : depth a ≤ 100) : mass a ≤ 2^130 :=
  (smallMass a small).trans (by decide)

theorem massRun (a : HF.Formula r) (small : depth a ≤ 100) :
    mass (GraphKit.Table.run a) ≤ 2^130 := by
  unfold GraphKit.Table.run
  exact (compileMass ..).trans (by have := smallMass a small; omega)

end Calc

def Calc.PointTransfer : Prop :=
  ∀ {n r d h} {Γ : List (HF.Formula n)} {e H U V},
    Scope Γ e H U V h → ∀ (A : HF.Formula r) (pt : Fin r),
    depth A ≤ 1024 → r ≤ 1024 → Calc.mass A ≤ 2^130 → ∀ {σ τ : Fin r → Fin n},
    (∀ i, Pf Γ (.mem (σ i) U) h) → (∀ i, Pf Γ (entry e (σ i) (τ i)) h) →
    (∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ R R', Pf Δ (entry (f e) R R') h →
        Reading Δ (rename f (rel A U σ)) (.mem (f (σ pt)) R) 2200 (h+2^80) →
        Reading Δ (rename f (rel A V τ)) (.mem (f (τ pt)) R') 2200 (h+2^80) →
        Pf Δ .bot d) →
    Pf Γ .bot (max d h + 2^180)

end Q5Bounds.Frontend.SetProof.Measure.Pinned.Signed
end
end
-- END Q5Bounds.Q5.Lower.Frontend.ForcingSignedPoint

-- BEGIN Q5Bounds.Q5.Lower.Frontend.ForcingSignedOperation
section


/-! Separation, the enclosing graph, and a tagged elementary operation introduce one linked pair of sets with their exact defining equations. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Measure.Pinned.Signed
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open GraphKit (depth depth_rename depth_and depth_ex)
open Force (Pf K get ap pad carry T Site valid named tr edge)
open SetArithmetic (rename two three)
open Q5Bounds.Choice.Relativize (rel)
open Q5Bounds.DoughertyJech.Embeddings.Relations (formula resultF Basic subF)
open private Line.rename_comp Line.rename_and Line.rename_ex
  from Hub.ClassCost
open Order.Compose (Hit Goal done)
open GroundRules (Rule Ready)
open Search.Reflection.Operation.Forward.Joint.Lookup.Listing
variable {n m d k h r : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {P Q : HF.Formula n} {e H U V A B R A' B' R' x y z : Fin n}
    {i : Basic}

namespace Calc

open Source.Forcing.Realize (op)
open Q5Bounds.Frontend.SetProof.Order (added)
open GraphKit (NameTests)
open private renameId from Hub.CodeSetBlock

def output (i : Basic) (U A B R : Fin n) : HF.Formula n :=
  .all (value (.mem 0 R.succ) (andF (.mem 0 U.succ)
    (payload (formula i) 0 U.succ A.succ B.succ)))

theorem outputMap (f : Fin n → Fin m) : rename f (output i U A B R) =
    output i (f U) (f A) (f B) (f R) := by
  simp only [output,value,Line.rename_and,rename,renPayload]
  rfl

theorem payloadOp : payload (op i) U A B R = output i U A B R :=
  outputMap (i:=i) (U:=0) (A:=1) (B:=2) (R:=3) (NameTests.four U A B R)

theorem outputSize (i : Basic) (U A B R : Fin n) : depth (output i U A B R) ≤ 128 := by
  have a := formulaSize i
  simp only [output,value,payload,depth_and,depth,depth_rename]
  omega

theorem outputAt (law : Pf Γ (output i U A B R) 0) (x : Fin n) :
    Hit Γ (value (.mem x R) (andF (.mem x U) (payload (formula i) x U A B))) 2 := by
  have h := Hit.mk law ((outputSize ..).trans (by decide))
  unfold output at h
  have t := h.atSlot x
  simp only [value,Line.rename_and,rename,renPayload] at t
  exact t

theorem lower (law : Pf Γ (output i U A B R) 0) : Pf Γ (subF U R) 96 := by
  let P := HF.Formula.mem 0 R.succ
  let j := added P Γ
  have l := carry j law
  rw [outputMap] at l
  have h := (outputAt l 0).left.ap (get (d:=0) List.mem_cons_self)
  exact Force.pad ((done h.left.pf).imp.all (of_decide_eq_true rfl)) (by decide)

theorem separate (a : GroundRules.Ready Γ Collection.rules) (i : Basic) (U A B : Fin n) :
    Pf Γ (ex (output i U.succ A.succ B.succ 0)) 8 := by
  have h := a.separate (P:=formula i) (a:=by decide) (s:=Collection.Paid.opSmall i)
    (ruleIn i) U (three U A B)
  simp only [PathSeparate.schema,Line.rename_ex,Line.rename_and,rename,Line.rename_comp] at h
  have eq : Fin.cases (0:Fin (n+2)) (Fin.succ ∘
      Fin.cases 0 (Fin.succ ∘ Fin.cases U (three U A B))) ∘ PathSeparate.indices 3 =
      NameTests.four 0 U.succ.succ A.succ.succ B.succ.succ :=
    funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl fun i => i.elim0))))
  rw [eq] at h
  exact h

theorem copy (a : Scope Γ e H U V h) (aa : Pf Γ (entry e A A') h)
    (bb : Pf Γ (entry e B B') h) (ref : Pf Γ (entry e R R') 0)
    (law : Pf Γ (output i U A B R) 0) :
    Pf Γ (output i V A' B' R') (h+(122+3*2^16)) := by
  have keep : Force.extend id Γ Γ := fun p u => by rwa [renameId]
  rw [←payloadOp]
  rw [←payloadOp] at law
  exact a.tags.operation i keep (x:=U) (x':=V) (y:=A) (y':=A') (z:=B) (z':=B')
    (w:=R) (w':=R') le_rfl a.small a.linked aa bb (Force.pad ref (Nat.zero_le _))
      (Force.pad law (Nat.zero_le _))

theorem withSet (a : Scope Γ e H U V h)
    (i : Basic) (aa : Pf Γ (entry e A A') h) (bb : Pf Γ (entry e B B') h)
    (body : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ R R', Pf Δ (entry (f e) R R') h →
        Pf Δ (output i (f U) (f A) (f B) R) 0 →
        Pf Δ (output i (f V) (f A') (f B') R') 0 → Pf Δ .bot d) :
    Pf Γ .bot (max h d+2^20) := by
  let P := output i U.succ A.succ B.succ 0
  let Θ := P :: Γ.map (rename Fin.succ)
  have j := added P Γ
  have l : Pf Θ P 0 := get List.mem_cons_self
  have r := a.subs j 0 (lower l)
  obtain ⟨D,x⟩ := a.tags.witness
  have src := belowImage (H:=H.succ) (H':=D.succ) (x:=0) (e:=e.succ)
    (carry j a.tags.down) (carry j x) r
  let S := entry e.succ.succ 1 0
  let Ξ := S :: Θ.map (rename Fin.succ)
  have k := added S Θ
  have jk := Force.comp j k
  have edge : Pf Ξ S 0 := get List.mem_cons_self
  have ll := carry k l
  unfold P at ll
  rw [outputMap] at ll
  have rr := copy (a.map jk) (A:=A.succ.succ) (A':=A'.succ.succ)
    (B:=B.succ.succ) (B':=B'.succ.succ) (R:=1) (R':=0) (carry jk aa) (carry jk bb) edge ll
  let D' := output i V.succ.succ A'.succ.succ B'.succ.succ 0
  let lift := Force.addContext Ξ D'
  have out := body (Force.comp jk lift) 1 0 (get (.tail _ List.mem_cons_self))
    (Order.extra D' ll) (get List.mem_cons_self)
  have rr' : Pf Ξ D' (h+(122+3*2^16)) := rr
  have rev := (rr'.cut out).enlarge (r:=K) (by
    have c : depth D' ≤ 128 := outputSize ..
    simp only [price,depth,K]; omega) le_rfl
  have done := src.exE (q:=.bot) rev (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  have b : depth (ex P) ≤ 256 := by
    have c : depth P ≤ 128 := outputSize ..
    rw [depth_ex]; omega
  exact Force.pad ((separate a.sep i U A B).exE (q:=.bot) done (Order.room (b.trans (by decide)))
    (of_decide_eq_true rfl)) (by omega)

end Calc

end Q5Bounds.Frontend.SetProof.Measure.Pinned.Signed
end
end
-- END Q5Bounds.Q5.Lower.Frontend.ForcingSignedOperation

-- BEGIN Q5Bounds.Q5.Lower.Frontend.ForcingSignedAt
section


/-! Using the defining membership law at an actual point. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Measure.Pinned.Signed
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open GraphKit (depth depth_rename depth_and depth_ex)
open Force (Pf K get ap pad carry T Site valid named tr edge)
open SetArithmetic (rename two three)
open Q5Bounds.Choice.Relativize (rel)
open Q5Bounds.DoughertyJech.Embeddings.Relations (formula resultF Basic subF)
open private Line.rename_comp Line.rename_and Line.rename_ex
  from Hub.ClassCost
open Order.Compose (Hit Goal done)
open GroundRules (Rule Ready)
open Search.Reflection.Operation.Forward.Joint.Lookup.Listing
variable {n m d k h r : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {P Q : HF.Formula n} {e H U V A B R A' B' R' x y z : Fin n}
    {i : Basic}

namespace Calc
open Q5Bounds.Frontend.SetProof.Order (added extra)
open private compose from Hub.ForcingJointCut

structure Reads (Γ : List (HF.Formula n)) (A x y : Fin n) (k : Nat) : Prop where
  hit : Pf Γ (entry A x y) k
  unique : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ t, Pf Δ (entry (f A) (f x) t) 144 → Pf Δ (.eq t (f y)) k

theorem Reads.map (a : Reads Γ A x y k) (j : Force.extend f Γ Δ) :
    Reads Δ (f A) (f x) (f y) k :=
  ⟨carry j a.hit,fun i => a.unique (Force.comp j i)⟩

theorem chain {Z : HF.Formula n} {a b : Nat}
    (l : Reading Γ P Q a k) (r : Reading Γ Q Z b d) (s : a ≤ 2^240) (t : b ≤ 2^240) :
    Reading Γ P Z (max a b) (max k d+4) :=
  ⟨l.left.trans (Nat.le_max_left _ _), r.right.trans (Nat.le_max_right _ _),
    compose (l.left.trans s) (r.right.trans t) l.read r.read,
    Force.pad (compose (r.right.trans t) (l.left.trans s) r.write l.write) (by omega)⟩

theorem atValue (law : Pf Γ (output i U A B R) 0) (lo : Pf Γ (.mem x U) k) :
    Reading Γ (payload (formula i) x U A B) (.mem x R) 128 (k+120) := by
  let F := payload (formula i) x U A B
  have sm : depth F ≤ 128 := (depth_rename ..).le.trans ((formulaSize i).trans (by decide))
  have b := outputAt law x
  have low := ((b.left.under (.mem x R)).ap (get (d:=0) List.mem_cons_self)).right
  have z := (b.right.under F).ap
    (((done (extra F lo)).leftRight (done (get (d:=0) List.mem_cons_self))) b.right.assume.size)
  refine ⟨sm,of_decide_eq_true rfl,?_,?_⟩
  · exact Force.pad ((done z.pf).imp (by simp only [depth]; omega)) (by omega)
  · have q : depth ((HF.Formula.mem x R).imp F) ≤ 430 := by simp only [depth]; omega
    exact Force.pad ((done low.pf).imp q) (by omega)

end Calc

theorem Scope.grow (s : Scope Γ e H U V h) (hd : h ≤ d) : Scope Γ e H U V d := by
  obtain ⟨a,b⟩ := s.tags.witness
  refine ⟨⟨s.tags.graph,s.tags.box.grow hd,s.tags.paid.trans hd,s.tags.pair,
    ⟨a,Force.pad b hd⟩,Force.pad s.tags.down hd,?_⟩,s.left.grow hd,s.right.grow hd,
    Force.pad s.linked hd,Force.pad s.small hd,s.paid.trans hd,s.sep,fun j x sub => Force.pad (s.subs j x sub) hd⟩
  intro i
  obtain ⟨x,y,z,t,u,v⟩ := s.tags.bits i
  exact ⟨x,y,Force.pad z hd,Force.pad t hd,Force.pad u hd,Force.pad v hd⟩

end Q5Bounds.Frontend.SetProof.Measure.Pinned.Signed
end
end
-- END Q5Bounds.Q5.Lower.Frontend.ForcingSignedAt
