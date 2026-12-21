import Hub.CodeJointSymmetryLiftGraph
import Hub.CodeJointReverseRows
import Hub.CodeJointLocalRow
import Hub.CodeJointLowCut
import Hub.CodeUnionQuotient
import Hub.CodePermutationStep
import Hub.CodeChainActive
import Hub.ForcingJointSetup
import Hub.CodePermutationIndex
import Hub.CodeForceCongruence

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeJointGraphCheck
section






/-! # Giving uniqueness and reversal for both graphs to the open tests -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Symmetry.Image
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Force Decide
open GraphKit (depth depth_rename depth_and depth_ex)
open SetArithmetic (rename)
open Order.Compose (Hit Goal done)
open private renameId from Hub.CodeSetBlock
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {w : Site n} {p q t z b c L M F H S : Fin n}

open Greatest.Permutation (graph Swaps Ext uniqueAx functionalBoth cite carryGraph)
open Greatest.Permutation.Table (defines noSelf Agreement swaps equalAx)
variable {W κ U : Fin n} {Ω : List (HF.Formula 1)}

open Greatest.Permutation.Reverse (conditionCase nameCase symmetric symmetricIf reverseAx)

def reversed (Γ : List (HF.Formula n)) (F H : Fin n) :=
  symmetric H :: symmetric F :: Γ

theorem witnessDepth (w : Site n) (M L p t : Fin n) :
    depth (witnesses w M L p t) ≤ 1000 := by
  let l := Prepared.shiftSlots n 4
  have z := factsSize (w.map l) (l M) (l L) (l p) (l t) 3 2 1 0
  unfold l at z
  simp only [witnesses,Prepared.telescopeDepth]
  omega

/-- An auxiliary deduction may be cut into the scope once, before all
five laws are used. Its conclusion may only use the old slots. -/
def WithChecks (Γ : List (HF.Formula n)) (w : Site n) (p t F H : Fin n) : Prop :=
  ∀ {Q : HF.Formula n}, depth Q ≤ 1000 →
    (∀ {Δ : List (HF.Formula n)}, Force.extend id Γ Δ →
      GraphChecks Δ w p t F H → Pf Δ Q (35*T+307)) → Pf Γ Q (35*T+310)

private theorem useReversals (sw : Swaps Γ S)
    (v : WithChecks (reversed Γ F H) w p t F H)
    (levels : Pf Γ (Greatest.Permutation.Total.conclusion F H b) (2^234+102))
    (data : FamilySite.Data Γ w W κ U b M) (ord : Order.Frame Γ b w.carrier w.order)
    (law : Order.closed n reverseAx ∈ Γ)
    (pair : Order.pairLaw n ∈ Γ) (e : Pf Γ (ex (empty 0)) 512)
    (a : Pf Γ (graph .condition F M S) 0) (h : Pf Γ (graph .name H M F) 0)
    (fixed : Pf Γ (fixes H L) (35*T)) (vp : Pf Γ (Force.valid w p) 512) : Pf Γ (witnesses w M L p t) (35*T+316) := by
  have u := data.high
  have rf := symmetricIf u.ground.equality a (conditionCase sw) law u pair e
  let i := addContext Γ (symmetric F)
  have rh := symmetricIf (u.ground.equality.map i) (Order.extra _ h)
    (nameCase (u.ground.equality.map i) (get List.mem_cons_self)) (.tail _ law) (u.map i) (.tail _ pair) (Order.extra _ e)
  have j := comp i (addContext _ (symmetric H))
  have cap := witnessDepth w M L p t
  have result : Pf (reversed Γ F H) (witnesses w M L p t) (35*T+310) := by
    refine v cap ?_
    intro Δ k checks
    have l := comp j k
    have rf' : Pf Δ (symmetric F) 0 := carry k
      (get (Γ:=reversed Γ F H) (u:=symmetric F) (.tail _ List.mem_cons_self))
    have rh' : Pf Δ (symmetric H) 0 := carry k
      (get (Γ:=reversed Γ F H) (u:=symmetric H) List.mem_cons_self)
    have fact := checks.facts (data.map l) (ord.map l) (carryGraph l a) (carryGraph l h)
      (Greatest.Permutation.Total.carryConclusion l levels) rf' rh' (L:=L) (carry l fixed)
    exact fact.finish (carryValid l vp)
  exact pad (cite rf (of_decide_eq_true rfl) cap
    (cite rh (of_decide_eq_true rfl) cap result)) (by decide)

def withInduction (Ω : List (HF.Formula 1)) :=
  closedAtInput reverseAx :: closedAtInput uniqueAx :: closedAtInput noSelf :: closedAtInput equalAx :: Ω

theorem funded (h : Background Ω) : Background (withInduction Ω) :=
  Greatest.Permutation.Reverse.register
    (Greatest.Permutation.register (Greatest.Permutation.Table.noSelfInput (Greatest.Permutation.Table.insertEqual h)))

theorem registeredAt {P : HF.Formula 0} (i : closedAtInput P ∈ Ω) :
    Order.closed 12 P ∈ atSite (Lookup.target Ω) := by
  have a : closedAtInput P ∈ Joint.augment (Lookup.baseList Ω) :=
    .tail _ (.tail _ (.tail _ (.tail _ (List.mem_append_right _ i))))
  exact extraAt (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (List.mem_append_right _ (.tail _ a)))))))

def checked (Γ : List (HF.Formula n)) (F H : Fin n) :=
  functional H :: functional F :: Γ

def VerifyAt (Γ : List (HF.Formula n)) (w : Site n)
    (p t S F H : Fin n) : Prop :=
  Swaps Γ S → WithChecks (reversed (checked Γ F H) F H) w p t F H

theorem VerifyAt.finish (v : VerifyAt Γ w p t S F H)
    (paid : GroundRules.Ready Γ Greatest.Permutation.Total.rules)
    (data : FamilySite.Data Γ w W κ U b M) (ord : Order.Frame Γ b w.carrier w.order)
    (ext : Ext Γ) (law : Order.closed n uniqueAx ∈ Γ) (ns : Order.closed n noSelf ∈ Γ)
    (agreement : Agreement Γ p t)
    (rev : Order.closed n reverseAx ∈ Γ) (pair : Order.pairLaw n ∈ Γ)
    (e : Pf Γ (ex (empty 0)) 512)
    (s : Pf Γ (defines S M b c p t) 0)
    (a : Pf Γ (graph .condition F M S) 0) (h : Pf Γ (graph .name H M F) 0)
    (fixed : Pf Γ (fixes H L) (35*T)) (vp : Pf Γ (Force.valid w p) 512) :
    Pf Γ (witnesses w M L p t) (35*T+322) := by
  have u := swaps data.high.ground.equality ns s agreement
  have levels := Greatest.Permutation.Total.both data.high pair e u a h paid
  obtain ⟨ff,fh⟩ := functionalBoth u ext law a h
  have i := comp (addContext Γ (functional F)) (addContext _ (functional H))
  have result := useReversals (u.map i) (v u) (Greatest.Permutation.Total.carryConclusion i levels)
    (data.map i) (ord.map i) (.tail _ (.tail _ rev))
    (.tail _ (.tail _ pair)) (Order.extra _ (Order.extra _ e))
    (Order.extra _ (Order.extra _ a)) (Order.extra _ (Order.extra _ h))
    (Order.extra _ (Order.extra _ fixed)) (Order.extra _ (Order.extra _ vp))
  have cap := witnessDepth w M L p t
  exact pad (cite ff (of_decide_eq_true rfl) cap
    (cite (Order.extra _ fh) (of_decide_eq_true rfl) cap result)) (by decide)

theorem lawsAt (rs : List GroundRules.Rule) (ps : List (HF.Formula 5))
    (Ω : List (HF.Formula 1)) :
    let Λ := Lookup.register rs ps (withInduction Ω)
    let Δ := atSite (Lookup.target Λ)
    Ext Δ ∧ Order.closed 12 reverseAx ∈ Δ ∧ Order.closed 12 uniqueAx ∈ Δ ∧
      Order.closed 12 noSelf ∈ Δ ∧ Order.closed 12 equalAx ∈ Δ := by
  let Λ := Lookup.register rs ps (withInduction Ω)
  have ext := setupExt (withCollection (base (full (inputs (Lookup.inserted Λ)))))
  exact ⟨.tail _ (Order.Compose.source (k:=11) ext),
    registeredAt (Ω:=Λ) (List.mem_append_right _ (List.mem_append_right _ List.mem_cons_self)),
    registeredAt (Ω:=Λ) (List.mem_append_right _ (List.mem_append_right _
      (.tail _ List.mem_cons_self))),
    registeredAt (Ω:=Λ) (List.mem_append_right _ (List.mem_append_right _
      (.tail _ (.tail _ List.mem_cons_self)))),
    registeredAt (Ω:=Λ) (List.mem_append_right _ (List.mem_append_right _
      (.tail _ (.tail _ (.tail _ List.mem_cons_self)))))⟩

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Symmetry.Image
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeJointGraphCheck

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeJointGraphLevels
section


/-! # All lower levels in the verification of a refinement

The bounded induction that proves totality also gives totality on each
earlier level. Introduce that one universal statement before using
uniqueness and reversal to follow the actual image of a graph entry.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Symmetry.Image
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Force Decide
open GraphKit (depth depth_rename depth_and depth_ex)
open SetArithmetic (rename)
open Order.Compose (Hit Goal done)
open Greatest.Permutation (Target graph Swaps Ext cite carryGraph)
open Greatest.Permutation.Reverse (symmetric)
open Greatest.Permutation.Table (defines noSelf Agreement swaps)
open Greatest.Permutation.Total (allLevels allSize)
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {w : Site n} {p q t z b c L M F H S r W κ U : Fin n}

open Greatest.Permutation (uniqueAx)
open Greatest.Permutation.Reverse (reverseAx)

private theorem everyLevel (a : CheckRank.Frame Γ b M)
    (pair : Order.pairLaw n ∈ Γ) (e : Pf Γ (ex (empty 0)) 512)
    (sw : Swaps Γ S) (c : Pf Γ (graph .condition F M S) 0)
    (paid : GroundRules.Ready Γ Greatest.Permutation.Total.rules) :
    Pf Γ (allLevels F b) (2^234+69) := by
  let P := Greatest.Permutation.Reverse.pairClosure M
  let j := Force.addContext Γ P
  have k : Greatest.Permutation.Total.Inputs (P :: Γ) .condition b M F S := by
    refine ⟨a.map j, Order.extra _ c, get List.mem_cons_self, .tail _ pair,
      (paid.map j) (Greatest.Permutation.Total.rule .condition) (.tail _ (.head _)),?_⟩
    intro m Δ f i ν nb r v l
    have y := comp j i
    exact Greatest.Permutation.Total.condition (a.map y) nb (Graph.carryPair y pair) (sw.map y) r l
  exact cite (Greatest.Permutation.Reverse.pairClosureOf a pair e) (of_decide_eq_true rfl)
    ((allSize ..).trans (by decide)) (k.induction ((paid.map j) Greatest.Permutation.Total.inductRule (.head _)))

def scope (Γ : List (HF.Formula n)) (b F H : Fin n) :=
  reversed (checked (allLevels F b :: Γ) F H) F H

theorem enterScope (Γ : List (HF.Formula n)) (b F H : Fin n) :
    Force.extend id Γ (scope Γ b F H) :=
  Atoms.EqLogic.keep fun _ h => .tail _ (.tail _ (.tail _ (.tail _ (.tail _ h))))

theorem finishLevels (v : VerifyAt (allLevels F b :: Γ) w p t S F H)
    (paid : GroundRules.Ready Γ Greatest.Permutation.Total.rules)
    (data : FamilySite.Data Γ w W κ U b M) (ord : Order.Frame Γ b w.carrier w.order)
    (ext : Ext Γ) (law : Order.closed n uniqueAx ∈ Γ) (ns : Order.closed n noSelf ∈ Γ)
    (agreement : Agreement Γ p t)
    (rev : Order.closed n reverseAx ∈ Γ) (pair : Order.pairLaw n ∈ Γ)
    (e : Pf Γ (ex (empty 0)) 512)
    (s : Pf Γ (defines S M b c p t) 0)
    (a : Pf Γ (graph .condition F M S) 0) (h : Pf Γ (graph .name H M F) 0)
    (fixed : Pf Γ (fixes H L) (35*T)) (vp : Pf Γ (Force.valid w p) 512) :
    Pf Γ (witnesses w M L p t) (35*T+325) := by
  have u := swaps data.high.ground.equality ns s agreement
  have k := everyLevel data.high pair e u a paid
  let j := Force.addContext Γ (allLevels F b)
  exact cite k ((allSize ..).trans (by decide)) (witnessDepth w M L p t)
    (v.finish (paid.map j) (data.map j) (ord.map j) (ext.map j)
      (.tail _ law) (.tail _ ns) (agreement.map j) (.tail _ rev) (.tail _ pair)
      (Order.extra _ e) (c:=c) (Order.extra _ s) (Order.extra _ a) (Order.extra _ h)
      (Order.extra _ fixed) (Order.extra _ vp))

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Symmetry.Image
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeJointGraphLevels

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodePermutationOrderRead
section



/-! # Right endpoint of the edge in the stored order

The graph encodes an edge x ≤ y by a pair witnessing the two
comparisons x ≤ y and y ≤ y. The endpoint in its description may
have another name. Decode it by pair injectivity and substitute in
both arguments of the diagonal comparison. Each comparison can
subsequently be mapped in its own history, then reassembled with
Pairing. There is no requirement to compare the histories.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Symmetry.Image
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Force Decide
open GraphKit (depth depth_rename depth_and depth_ex)
open GraphKit.Orders (relationF dep_relation)
open SetArithmetic (rename)
open Order.Compose (Hit Goal done small)
open Greatest.Permutation (pairInj changeTwo graph carryGraph)
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {w : Site n} {x y z u v b M F S : Fin n}

private theorem moveDiagonal (E : Order.EqEnv Γ) (h : Pf Γ (VonNeumannArithmetic.ordered x y z) 24)
    (k : Pf Γ (VonNeumannArithmetic.ordered u v z) 24) (a : Pf Γ (relationF b v v) 48) :
    Pf Γ (relationF b y y) 12736 := by
  have e := (pairInj E k h).2
  have r : depth (relationF (2 : Fin 3) 0 1) ≤ 1000 := (dep_relation ..).trans (by decide)
  have c := changeTwo (e:=48) E (relationF (2 : Fin 3) 0 1) r (fun _ => b) e e
  rw [Order.renameRelation,Order.renameRelation] at c
  exact c a

theorem rightRelation (E : Order.EqEnv Γ) (o : Order.Frame Γ b w.carrier w.order)
    (h : Pf Γ (edge w x y) 512) : Pf Γ (relationF b y y) 12880 := by
  let P := andF (VonNeumannArithmetic.ordered x.succ y.succ 0) (.mem 0 w.order.succ)
  let Q := Order.body b.succ 0
  have hit : Hit Γ (ex P) 512 := ⟨h,of_decide_eq_true rfl⟩
  have r : Hit (P :: Γ.map (rename Fin.succ)) (ex (ex Q)) 155 :=
    ⟨ap ((o.openedAt P).fromEdges 0) hit.opened.right.pf,(Order.bodyDepth ..).trans (by decide)⟩
  have i := comp (Order.added (ex Q) (P :: Γ.map (rename Fin.succ))) (Order.added Q _)
  have ord := carry i hit.opened.left.pf
  rw [Order.renameOrdered] at ord
  have k := r.opened.opened
  have t := moveDiagonal ((E.next P).map i) (b:=b.succ.succ.succ)
    ord k.left.pf k.right.right.pf
  refine hit.elim (e:=12832) ?_ (small (dep_relation ..))
  rw [Order.renameRelation]
  refine r.elim (e:=12784) ?_
  rw [Order.renameRelation]
  refine r.opened.elim (e:=12736) ?_
  rw [Order.renameRelation]
  exact done t

open private LowTag.Cut.readEdge from Hub.CodeJointLowCut

theorem leftRelation (E : Order.EqEnv Γ) (o : Order.Frame Γ b w.carrier w.order)
    (h : Pf Γ (edge w x y) 512) : Pf Γ (relationF b x y) 5318 :=
  LowTag.Cut.readEdge E o h

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Symmetry.Image
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodePermutationOrderRead

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodePermutationCarrier
section



/-! # Transporting the diagonal and the comparison in a common history

The carrier is defined by the diagonal of the recursive relation. Keep
the original history and rebuild one step for the mapped endpoints.
Their ranks follow from the endpoint reports of the two graph entries.
Only rawness of the left endpoint and the consistency test at a single
coordinate remain. In particular the diagonal proof has no premise
asserting validity of the image.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Greatest.Permutation.Carrier
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Force (Pf K get pad ap carry comp)
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_ex depth_rename)
open GraphKit.Orders (inLevelF dep_in relationF dep_relation stepF coordinateF)
open Q5Bounds.Frontend.SetProof.Order (EqEnv extra)
open Order.Compose (Hit Goal done raw renRaw depthRaw)
open Q5Bounds.Choice.SetForcing.Term (consistentF rowF)
open Decide
open private Line.rename_and Line.rename_comp Line.rename_ex
  from Hub.ClassCost
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {b C D F G M S g x x' y y' : Fin n}

open Search.Reflection.Operation.Forward.Joint.Symmetry.Image (Keeps)
open private Order.spec from Hub.CodeSetOrderPairs

private theorem spec (ord : Order.Frame Γ b C D) (x : Fin n) :
    Pf Γ ((HF.Formula.mem x C).imp (relationF b x x)) 154 ∧
    Pf Γ ((relationF b x x).imp (.mem x C)) 154 := by
  have s : depth GraphKit.Orders.carrierF ≤ 420 := (dep_relation 1 0 0).trans (by decide)
  have a := Order.spec ord.carrier x s
  rw [Order.renameCarrier] at a
  exact a

theorem rawOfValid (ord : Order.Frame Γ b C D) (h : Pf Γ (.mem x C) 0) :
    Pf Γ (raw x) 256 := by
  have u : Hit Γ (ex (Order.witness b x x)) 155 :=
    ⟨ap (spec ord x).1 h,(dep_relation ..).trans (by decide)⟩
  refine pad (u.elim (p:=raw x) (e:=96) ?_ ((depthRaw ..).trans (by decide))) (by decide)
  rw [renRaw]
  exact done u.opened.right.right.right.left.pf

structure Action (Γ : List (HF.Formula n)) (b F : Fin n) : Prop where
  raw : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ x x', Pf Δ (entry (f F) x x') 0 → Pf Δ (Order.Compose.raw x) 72 →
      Pf Δ (Order.Compose.raw x') (30*Force.T)
  consistent : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ g x x' y y' t r, Pf Δ (Order.record g (f b) x y) 0 →
      Pf Δ (entry (f F) x x') 0 → Pf Δ (entry (f F) y y') 0 →
      Pf Δ (.mem t (f b)) 0 → Pf Δ (coordinateF t) 0 →
      Pf Δ (Order.Compose.test g x' t r) 0 → Pf Δ (consistentF g x' y' t r) (30*Force.T)

theorem Action.map (a : Action Γ b F) (i : Force.extend f Γ Δ) : Action Δ (f b) (f F) :=
  ⟨fun j => a.raw (comp i j),fun j => a.consistent (comp i j)⟩

private theorem rank (h : CheckRank.Frame Γ b M) (a : Pf Γ (graph .condition F M S) 0)
    (l : Pf Γ (entry F x x') 0) : Pf Γ (inLevelF x' b) (30*Force.T+3) := by
  have t := Hit.mk (readEntry h.ground.equality a (pad l (by decide)))
    ((reportSmall ..).trans (by decide))
  exact pad (Order.Compose.inOfMem h.lev t.right.left.pf) (by decide)

theorem step (k : Action Γ b F) (h : CheckRank.Frame Γ b M)
    (a : Pf Γ (graph .condition F M S) 0) (l : Pf Γ (entry F x x') 0)
    (r : Pf Γ (entry F y y') 0) (u : Pf Γ (Order.record g b x y) 0) :
    Pf Γ (stepF g b x' y') (30*Force.T+89) := by
  have t := u.right (show price (Order.record g b x y) ≤ K from by
    have v := dep_relation b x y
    change depth (ex (Order.witness b x y)) ≤ 380 at v
    rw [depth_ex] at v
    have e : rename (atSlot g) (Order.witness b x y) = Order.record g b x y :=
      Order.renameRecord (atSlot g) 0 b.succ x.succ y.succ
    apply Order.fits
    rw [← e,depth_rename]
    omega)
  have w := (Order.Compose.unpack t).right.right.left
  have z := k.raw (Force.addContext Γ (raw x)) x x' (extra _ l) (get List.mem_cons_self)
  have q := cite w.pf ((depthRaw ..).trans (by decide)) ((depthRaw ..).trans (by decide)) z
  refine Order.Compose.build (rank h a l) (rank h a r) q ?_
  intro m Δ f i τ s e c v
  have o := carry i u
  rw [Order.renameRecord] at o
  exact pad (k.consistent i (f g) (f x) (f x') (f y) (f y') τ s o
    (carry i l) (carry i r) e c v) (by decide)

theorem relation (k : Action Γ b F) (h : CheckRank.Frame Γ b M)
    (a : Pf Γ (graph .condition F M S) 0) (l : Pf Γ (entry F x x') 0)
    (r : Pf Γ (entry F y y') 0) (u : Pf Γ (relationF b x y) d) :
    Pf Γ (relationF b x' y') (max d (30*Force.T)+500) := by
  have z : Hit Γ (ex (Order.witness b x y)) d := ⟨u,(dep_relation ..).trans (by decide)⟩
  have i := Order.added (Order.witness b x y) Γ
  have v := step (x:=x.succ) (y:=y.succ) (x':=x'.succ) (y':=y'.succ) (g:=0)
    (k.map i) (h.map i) (carryGraph i a) (carry i l) (carry i r) z.opened.pf
  have sm := dep_relation b x' y'
  change depth (ex (Order.witness b x' y')) ≤ 380 at sm
  rw [depth_ex] at sm
  have j := Order.introduce (g:=0) (s:=b.succ) (x:=x'.succ) (y:=y'.succ)
    (z.opened.left.pf.andI v (Order.fits (by
      change depth (Order.witness b x' y') ≤ 430
      omega)))
  refine pad (z.elim (p:=relationF b x' y') (e:=30*Force.T+125) ?_
    ((dep_relation ..).trans (by decide))) (by omega)
  rw [Order.renameRelation]
  exact done j

theorem conditions (k : Action Γ b F) (h : CheckRank.Frame Γ b M)
    (a : Pf Γ (graph .condition F M S) 0) (ord : Order.Frame Γ b C D) :
    Keeps Γ F C := by
  intro m Δ f i x y entry mem
  have w := ord.map i
  have t := relation (k.map i) (h.map i) (carryGraph i a) entry entry (ap (spec w x).1 mem)
  exact pad (ap (spec w y).2 t) (by decide)

end Q5Bounds.Frontend.SetProof.Greatest.Permutation.Carrier
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodePermutationCarrier

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodePermutationOrder
section



/-! # Order preservation for the condition graph -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Symmetry.Image
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Force Decide
open GraphKit (depth depth_rename depth_and depth_ex)
open GraphKit.Orders (relationF dep_relation)
open SetArithmetic (rename)
open Order.Compose (Hit Goal done small)
open Greatest.Permutation (pairInj changeTwo graph carryGraph)
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {w : Site n} {x y z u v b M F S : Fin n}

open Greatest.Permutation.Carrier (relation)

theorem edgeAt (h : CheckRank.Frame Γ b M) (ord : Order.Frame Γ b w.carrier w.order)
    (pairs : Order.pairLaw n ∈ Γ) (a : Pf Γ (graph .condition F M S) 0) (k : Greatest.Permutation.Carrier.Action Γ b F)
    (l : Pf Γ (entry F x u) 0) (r : Pf Γ (entry F y v) 0)
    (xy : Pf Γ (edge w x y) 0) : Pf Γ (edge w u v) (30*T+756) := by
  have e := h.ground.equality
  have p := leftRelation (w:=w) e ord (pad xy (by decide))
  have q := rightRelation (w:=w) e ord (pad xy (by decide))
  exact ord.write (d:=30*T+500) pairs (relation k h a l r p) (relation k h a r r q)

/-- The edge carries both comparisons, so the two explicit validity
assumptions in the order formula are unused. -/
theorem edges (h : CheckRank.Frame Γ b M) (ord : Order.Frame Γ b w.carrier w.order)
    (pairs : Order.pairLaw n ∈ Γ) (a : Pf Γ (graph .condition F M S) 0) (k : Greatest.Permutation.Carrier.Action Γ b F) :
    Pf Γ (preservesOrder w F) (34*T) := by
  have s : depth (preservesOrder w F) ≤ 430 := by
    simp only [preservesOrder,edge,Force.valid,Greatest.Permutation.entryDepth,depth]
    decide
  suffices t : Goal Γ (preservesOrder w F) (30*T+782) from pad (t s) (by decide)
  unfold preservesOrder
  apply Goal.all
  apply Goal.all
  apply Goal.all
  apply Goal.all
  apply Goal.imp
  apply Goal.imp
  apply Goal.imp
  apply Goal.imp
  apply Goal.imp

  let f := Prepared.shiftSlots n 4
  let W := w.map f
  have i := comp (comp (Order.Compose.up Γ) (Order.Compose.up _)) (comp (Order.Compose.up _) (Order.Compose.up _))
  have j := comp i (addContext _ (entry (f F) 3 2))
  have l := comp j (addContext _ (entry (f F) 1 0))
  have z := comp l (addContext _ (Force.valid W 3))
  have t := comp z (addContext _ (Force.valid W 2))
  have c := comp t (addContext _ (edge W 3 1))
  exact done (edgeAt (w:=W) (h.map c) (ord.map c) (c _ pairs)
    (carryGraph c a) (k.map c) (x:=3) (u:=2) (y:=1) (v:=0)
    (get (.tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self)))))
    (get (.tail _ (.tail _ (.tail _ List.mem_cons_self)))) (get List.mem_cons_self))

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Symmetry.Image
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodePermutationOrder

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeMappedPair
section


/-! # Transporting a literal entry of a forcing name along its graph -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Greatest.Permutation.Mapped
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Force (Pf K get ap pad carry comp N)
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_ex depth_rename)
open Order.Compose (Hit Goal done)
open private Line.rename_and Line.rename_ex Line.rename_comp
  from Hub.ClassCost
open Q5Bounds.Frontend.SetProof.Order (EqEnv extra)
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {G F M x y z v w u a b p q t c : Fin n}
    {P Q R : HF.Formula n}

/-- A decoded pair or singleton cannot satisfy the fallback clause. -/
theorem mustMatch (h : Pf Γ (orF P (andF Q (N R))) d) (a : Pf Γ R e)
    (sp : depth P ≤ 1000) (sq : depth Q ≤ 1000) (sr : depth R ≤ 1000) :
    Pf Γ P (max d e + 40) := by
  have neg : Pf (N P :: Γ) (N P) 0 := get List.mem_cons_self
  have r : Pf (N P :: Γ) (andF Q (N R)) (max d 0+1) := ap (extra _ h) neg
  have k := r.right (by simp only [N,price,depth_and,depth,K]; omega)
  apply (ap k (extra _ a)).impI.classical.enlarge _ (by omega)
  simp only [price,depth,K]; omega

def links (G F y x c a b : Fin n) :=
  andF (entry y a b) (andF (entry G x a) (label F c b))

def outputs (G F y x c : Fin n) :=
  ex (ex (links G.succ.succ F.succ.succ y.succ.succ x.succ.succ c.succ.succ 1 0))

theorem linksDepth (G F y x c a b : Fin n) : depth (links G F y x c a b) ≤ 128 := by
  simp only [links,depth_and,entryDepth,labelDepth]; decide

theorem outDepth (G F y x c : Fin n) : depth (outputs G F y x c) ≤ 140 := by
  have t := linksDepth G.succ.succ F.succ.succ y.succ.succ x.succ.succ c.succ.succ 1 0
  rw [outputs,depth_ex,depth_ex]; omega

theorem fromMatch {i j : Fin n} (E : EqEnv Γ)
    (k : Pf Γ (nameMatch G F v w i j a b) 0) (o : Pf Γ (ordered x c v) 24)
    (r : Pf Γ (.mem w y) 24) : Pf Γ (outputs G F y x c) 13000 := by
  have h := Hit.mk k ((depNameMatch ..).le.trans (by decide))
  obtain ⟨u,l⟩ := pairInj E h.left.pf o
  have g := entryChange E u (T:=G) (y:=a) (pad h.right.right.left.pf (by decide))
  have t : Pf Γ (label F c b) (max (max 24 24+512) 72+12200) :=
    changeFirst E (label (1 : Fin 3) 0 2) (by rw [labelDepth]; decide) (two F b)
      l h.right.right.right.pf
  have m : Pf Γ (entry y a b) 84 := by
    apply Deriv.exI w _ (of_decide_eq_true rfl)
    exact h.right.left.pf.andI r (of_decide_eq_true rfl)
  have h' : Goal Γ (outputs G F y x c) 13000 := by
    unfold outputs
    refine Goal.raise (d:=12800+12+12) ?_ (by decide)
    apply Goal.witness a
    rw [Line.rename_ex]
    apply Goal.witness b
    exact ((done m).leftRight ((done g).leftRight (done t))).raise (by decide)
  exact h' ((outDepth ..).trans (by decide))

private theorem fromMember (E : EqEnv Γ)
    (k : Pf Γ (member .name G F v w) 24) (o : Pf Γ (ordered x c v) 24)
    (r : Pf Γ (.mem w y) 24) : Pf Γ (outputs G F y x c) 13192 := by
  have j : Goal Γ (ex (ex (ordered 1 0 v.succ.succ))) 48 := by
    apply Goal.witness x
    rw [Line.rename_ex]
    apply Goal.witness c
    exact done o
  let A := nameMatch (up4 G) (up4 F) (up4 v) (up4 w) 3 2 1 0
  have l := mustMatch (P:=ex (ex (ex (ex A)))) (Q:=.eq v w) k
    (j (of_decide_eq_true rfl)) (by unfold A; simp only [depth_ex,depNameMatch]; decide)
    (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  refine openFour l (by unfold A; rw [depNameMatch]; decide) ((outDepth ..).trans (by decide))
    (e:=13000) ?_
  intro Θ i h
  exact fromMatch (G:=up4 G) (F:=up4 F) (x:=up4 x) (c:=up4 c) (v:=up4 v)
    (w:=up4 w) (i:=3) (j:=2) (a:=1) (b:=0) (y:=up4 y)
    (E.map i) h (carry i o) (carry i r)

/-- One opening gives the transported child and its own label together. -/
theorem atRow (E : EqEnv Γ) (h : Pf Γ (graph .name G M F) 0)
    (g : Pf Γ (entry G y z) 512) (r : Pf Γ (entry y x c) 512) :
    Pf Γ (outputs G F z x c) 14000 := by
  have cv := readCovers E h g
  refine pad (openAt (Q:=outputs G F z x c) r (of_decide_eq_true rfl)
    ((outDepth ..).trans (by decide)) (e:=13323) ?_) (by decide)
  intro Θ i k
  have l := Hit.mk k (of_decide_eq_true rfl)
  have z' := carry i cv
  rw [renCovers] at z'
  have v := forward (v:=0) z' (pad l.right.pf (by decide))
  refine openAt v ?_ (by rw [depth_rename]; exact (outDepth ..).trans (by decide)) (e:=13192) ?_
  · have := depMember Target.name G.succ.succ F.succ.succ (Fin.succ 0) 0
    rw [depth_and,depth]; omega
  intro Λ j u
  have s := depMember Target.name G.succ.succ F.succ.succ (Fin.succ 0) 0
  have t := Hit.mk u (by rw [depth_and,depth]; omega)
  exact fromMember (G:=G.succ.succ) (F:=F.succ.succ) (v:=1) (w:=0)
    (x:=x.succ.succ) (c:=c.succ.succ) (y:=z.succ.succ)
    (E.map (comp i j)) t.right.pf (carry j l.left.pf) t.left.pf

end Q5Bounds.Frontend.SetProof.Greatest.Permutation.Mapped
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeMappedPair

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeMappedTag
section




/-! # Empty and singleton labels of an active entry -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Greatest.Permutation.Mapped
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Force (Pf K get ap pad carry comp N)
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_ex depth_rename)
open Order.Compose (Hit Goal done)
open private Line.rename_and Line.rename_ex Line.rename_comp
  from Hub.ClassCost
open Q5Bounds.Frontend.SetProof.Order (EqEnv extra)
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {G F M x y z v w u a b p q t c : Fin n}
    {P Q R : HF.Formula n}

open Search.Reflection.Operation.Forward.Joint.Symmetry.Image
open private Search.Reflection.Operation.Forward.Joint.Symmetry.Image.fourAt
  from Hub.CodeJointReverseRows
open Q5Bounds.Choice.SetForcing.Certificate (belowF)
variable {A : Force.Site n} {s : Fin n}

def witness (A : Force.Site n) (p c u : Fin n) :=
  andF (doubleton u u c) (andF (Force.valid A u) (belowF p u A.carrier A.order))

def tag (A : Force.Site n) (p c : Fin n) :=
  orF (empty c) (ex (witness (A.map Fin.succ) p.succ c.succ 0))

private theorem emptyLabel (E : EqEnv Γ) (l : Pf Γ (label F c b) 72)
    (emp : Pf Γ (empty c) 0) : Pf Γ (empty b) 14000 := by
  have a : Pf Γ (N (taggedAt F c b)) 1200 := by
    let P := taggedAt F c b
    have k := seenTag (T:=F) (x:=c) (y:=b) (Γ:=P :: Γ) (get List.mem_cons_self)
    have no : Pf (P :: Γ) .bot 1072 := by
      refine openAt k (of_decide_eq_true rfl) (of_decide_eq_true rfl) (e:=81) ?_
      intro Θ i j
      have g : Pf Θ (empty c.succ) 0 := carry i (extra P emp)
      have z := (Hit.mk g (of_decide_eq_true rfl)).atSlot 0
      exact (z.ap ((E.map (comp (plusHyp Γ P) i)).leftMem (pad j (by decide)))).pf
    exact no.impI.enlarge (of_decide_eq_true rfl) (by decide)
  have eq := (ap l a).left (of_decide_eq_true rfl)
  exact pad (changeFirst E (empty (0:Fin 1)) (by decide) Fin.elim0 eq emp) (by decide)

structure Step (Γ : List (HF.Formula n)) (A : Force.Site n) (F p q : Fin n) : Prop where
  eq : EqEnv Γ
  valid : Keeps Γ F A.carrier
  ord : Pf Γ (preservesOrder A F) (34*Force.T)
  pair : Pf Γ (entry F p q) 0
  left : Pf Γ (Force.valid A p) 0
  right : Pf Γ (Force.valid A q) 0

theorem Step.map (a : Step Γ A F p q) (i : Force.extend f Γ Δ) :
    Step Δ (A.map f) (f F) (f p) (f q) :=
  ⟨a.eq.map i,fun j => a.valid (comp i j),carry i a.ord,carry i a.pair,
    Force.carryValid i a.left,Force.carryValid i a.right⟩

private theorem Step.live (a : Step Γ A F p q)
    (m : Pf Γ (entry F u t) 14000) (v : Pf Γ (Force.valid A u) 48) :
    Pf Γ (Force.valid A t) (34*Force.T+6) := by
  let B := entry F u t
  let C := Force.valid A u
  have i := comp (plusHyp Γ B) (plusHyp (B::Γ) C)
  have l := a.valid i u t (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
  exact cite m (of_decide_eq_true rfl) (of_decide_eq_true rfl)
    (cite (extra _ v) (of_decide_eq_true rfl) (of_decide_eq_true rfl) l)

private theorem Step.singleton {j : Fin n} (a : Step Γ A F p q)
    (h : Pf Γ (witness A p c u) 0) (k : Pf Γ (tagged F c b j t) 0) :
    Pf Γ (ex (witness (A.map Fin.succ) q.succ b.succ 0)) (34*Force.T+120) := by
  have l := Hit.mk h (of_decide_eq_true rfl)
  have r := Hit.mk k (of_decide_eq_true rfl)
  have eq := Order.singletonOut (pad l.left.pf (by decide)) (a.eq.leftMem (pad r.left.pf (by decide)))
  have m := entryChange a.eq (T:=F) (y:=t) eq (pad r.right.right.pf (by decide))
  have v := a.live (pad m (by decide)) l.right.left.pf
  have o := Search.Reflection.Operation.Forward.Joint.Symmetry.Image.fourAt (Hit.mk a.ord (of_decide_eq_true rfl)) p q u t
  have e : Pf Γ (Force.edge A q t) (34*Force.T+13) :=
    (((((o.ap a.pair).ap m).ap a.left).ap a.right).ap l.right.right.right.pf).pf
  have goal : Goal Γ (ex (witness (A.map Fin.succ) q.succ b.succ 0)) (34*Force.T+120) := by
    refine Goal.raise (d:=34*Force.T+85+12) ?_ (by decide)
    apply Goal.witness t
    exact (done r.right.left.pf).leftRight ((done v).leftRight
      ((done a.right).leftRight (done e)))
  exact goal (of_decide_eq_true rfl)

private theorem Step.fromWitness (a : Step Γ A F p q)
    (l : Pf Γ (label F c b) 72) (r : Pf Γ (witness A p c u) 0) :
    Pf Γ (ex (witness (A.map Fin.succ) q.succ b.succ 0)) (34*Force.T+216) := by
  have s : Pf Γ (ex (doubleton 0 0 c.succ)) 36 :=
    Deriv.exI u (r.left (of_decide_eq_true rfl)) (of_decide_eq_true rfl)
  have pos := mustMatch (P:=taggedAt F c b) (Q:=.eq c b) l s
    (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  refine openPair pos (of_decide_eq_true rfl) (of_decide_eq_true rfl)
    (e:=34*Force.T+120) ?_
  intro Θ i h
  exact (a.map i).singleton (c:=c.succ.succ) (b:=b.succ.succ) (u:=u.succ.succ) (j:=1) (t:=0)
    (carry i r) h

theorem Step.transport (a : Step Γ A F p q)
    (l : Pf Γ (label F c b) 72) (r : Pf Γ (tag A p c) 24) :
    Pf Γ (tag A q b) (34*Force.T+266) := by
  let Y := N (empty b)
  let Δ := Y :: Γ
  have i := plusHyp Γ Y
  have ne : Pf Δ (N (empty c)) 14003 := by
    have em := emptyLabel (F:=F) (c:=c) (b:=b) (a.eq.map (comp i (plusHyp Δ (empty c))))
      (extra _ (extra Y l)) (get List.mem_cons_self)
    exact (ap (get (d:=0) (.tail _ List.mem_cons_self)) em).impI.enlarge
      (of_decide_eq_true rfl) le_rfl
  have u := ap (extra Y r) ne
  have goal : Goal Γ (tag A q b) (34*Force.T+266) := by
    apply Goal.imp
    apply done
    -- introduce the concrete condition stored at the source label
    refine openAt u (of_decide_eq_true rfl) (of_decide_eq_true rfl) (e:=34*Force.T+216) ?_
    intro Θ j k
    exact (a.map (comp i j)).fromWitness (b:=b.succ) (c:=c.succ) (u:=0)
      (carry (comp i j) l) k
  exact goal (of_decide_eq_true rfl)
end Q5Bounds.Frontend.SetProof.Greatest.Permutation.Mapped
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeMappedTag

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeMappedActive
section


/-! # Activity is a consequence of condition preservation and the name equation -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Greatest.Permutation.Mapped
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Force (Pf K get ap pad carry comp N)
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_ex depth_rename)
open Order.Compose (Hit Goal done)
open private Line.rename_and Line.rename_ex Line.rename_comp
  from Hub.ClassCost
open Q5Bounds.Frontend.SetProof.Order (EqEnv extra)
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {G F M x y z v w u a b p q t c : Fin n}
    {P Q R : HF.Formula n}

open Search.Reflection.Operation.Forward.Joint.Symmetry.Image
open Force (Site T)
variable {A : Site n} {s : Fin n}

private theorem Step.finishRow (a : Step Γ A F p q) (h : Determines Γ .name G)
    (g : Pf Γ (entry G x u) 0) (old : Pf Γ (tag A p c) 24)
    (l : Pf Γ (links G F z x c v b) 0) : Pf Γ (Atoms.EqLogic.active A q u z) (34*T+302) := by
  have k := Hit.mk l ((linksDepth ..).trans (by decide))
  have eq := h (selfExtension Γ) (p:=x) (j:=v) (k:=u)
    (pad k.right.left.pf (by decide)) (pad g (by decide))
  have j := entryChange a.eq (T:=z) (y:=b) eq (pad k.left.pf (by decide))
  have t := a.transport (c:=c) (b:=b) (pad k.right.right.pf (by decide)) old
  have d : Goal Γ (Atoms.EqLogic.active A q u z) (34*T+302) := by
    apply Goal.witness (P:=andF (entry z.succ u.succ 0) (tag (A.map Fin.succ) q.succ 0)) b
    exact (done j).leftRight (done t)
  exact d (of_decide_eq_true rfl)

theorem Step.atActive (a : Step Γ A F p q) (h : Determines Γ .name G)
    (graphH : Pf Γ (graph .name G M F) 0)
    (g : Pf Γ (entry G x u) 0) (m : Pf Γ (entry G y z) 0)
    (r : Pf Γ (Atoms.EqLogic.active A p x y) 0) : Pf Γ (Atoms.EqLogic.active A q u z) (34*T+446) := by
  refine openAt (A:=andF (entry y.succ x.succ 0) (tag (A.map Fin.succ) p.succ 0)) (Q:=Atoms.EqLogic.active A q u z) r (of_decide_eq_true rfl) (of_decide_eq_true rfl)
    (e:=34*T+398) ?_
  intro Θ i k
  have l := Hit.mk k (of_decide_eq_true rfl)
  have d := atRow (G:=G.succ) (F:=F.succ) (M:=M.succ) (x:=x.succ) (c:=0) (y:=y.succ) (z:=z.succ) (a.eq.map i)
    (carryGraph i graphH) (pad (carry i m) (by decide)) (pad l.left.pf (by decide))
  refine openPair (Q:=Atoms.EqLogic.active (A.map Fin.succ) q.succ u.succ z.succ) d ((linksDepth ..).trans (by decide)) (of_decide_eq_true rfl)
    (e:=34*T+302) ?_
  intro Ξ j u'
  have km := comp i j
  exact (a.map km).finishRow (z:=z.succ.succ.succ) (x:=x.succ.succ.succ)
    (u:=u.succ.succ.succ) (c:=2) (v:=1) (b:=0)
    (h.map km) (carry km g) (carry j l.right.pf) u'

theorem preserves (E : EqEnv Γ) (a : Keeps Γ F A.carrier)
    (o : Pf Γ (preservesOrder A F) (34*T)) (h : Pf Γ (functional G) 0)
    (g : Pf Γ (graph .name G M F) 0) : Pf Γ (preservesActive A F G) (34*T+482) := by
  have s : depth (preservesActive A F G) ≤ 430 := by
    let U := A.map (Prepared.shiftSlots n 6)
    have j := Atoms.EqLogic.activeDepth U 5 3 1
    have k := Atoms.EqLogic.activeDepth U 4 2 0
    unfold U at j k
    simp only [preservesActive,Force.valid,entryDepth,depth]
    omega
  suffices t : Goal Γ (preservesActive A F G) (34*T+482) from t s
  unfold preservesActive
  apply Goal.all
  apply Goal.all
  apply Goal.all
  apply Goal.all
  apply Goal.all
  apply Goal.all
  apply Goal.imp
  apply Goal.imp
  apply Goal.imp
  apply Goal.imp
  apply Goal.imp
  apply Goal.imp
  let f := Prepared.shiftSlots n 6
  let W := A.map f
  have i := comp (comp (comp (Order.Compose.up Γ) (Order.Compose.up _))
    (comp (Order.Compose.up _) (Order.Compose.up _))) (comp (Order.Compose.up _) (Order.Compose.up _))
  have j := comp i (plusHyp _ (entry (f F) 5 4))
  have k := comp j (plusHyp _ (entry (f G) 3 2))
  have l := comp k (plusHyp _ (entry (f G) 1 0))
  have u := comp l (plusHyp _ (Force.valid W 5))
  have v := comp u (plusHyp _ (Force.valid W 4))
  have m := comp v (plusHyp _ (Atoms.EqLogic.active W 5 3 1))
  have step := Step.mk (A:=W) (F:=f F) (p:=5) (q:=4) (E.map m)
    (fun z => a (comp m z)) (carry m o)
    (get (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self))))))
    (get (.tail _ (.tail _ List.mem_cons_self))) (get (.tail _ List.mem_cons_self))
  exact done (step.atActive (G:=f G) (M:=f M) (x:=3) (u:=2) (y:=1) (z:=0)
    (Determines.ofFunctional (T:=f G) (carry m h)) (carryGraph m g)
    (get (.tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self)))))
    (get (.tail _ (.tail _ (.tail _ List.mem_cons_self))))
    (get List.mem_cons_self))

end Q5Bounds.Frontend.SetProof.Greatest.Permutation.Mapped
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeMappedActive

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeMappedCleanStart
section




/-! # Carrier preservation at the cost needed for clean rows

First prove one universal implication for the condition graph. Later
we cut it into the induction so that each label uses it at height zero.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Greatest.Permutation.Mapped
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Force (Pf K T get pad ap carry comp Site named)
open SetArithmetic (rename two)
open GraphKit (depth depth_rename)
open Q5Bounds.Frontend.SetProof.Order (EqEnv extra)
open Order.Compose (Hit Goal done)
open Search.Reflection.Operation.Forward.Joint
open Search.Reflection.Operation.Forward.Joint.Symmetry.Image (Keeps)
open Reverse (symmetric reverseAt reverseUse)
open Decide
open Foundation.Chain (box eval evalDepth carryEval)
open Line.Ground (inductionF beforeF progressiveF)
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {w : Site n} {F G M N C D x y z c a b p q S W κ L : Fin n}


open private Foundation.Chain.fromEntry from Hub.CodeChainActive

def back (F C : Fin n) : HF.Formula n :=
  .all (.all ((entry F.succ.succ 1 0).imp
    ((HF.Formula.mem 0 C.succ.succ).imp (.mem 1 C.succ.succ))))

private theorem conditionBack (h : CheckRank.Frame Γ b M) (a : Carrier.Action Γ b F)
    (g : Pf Γ (graph .condition F M S) 0) (o : Order.Frame Γ b C D)
    (s : Pf Γ (symmetric F) 0) (r : Pf Γ (entry F x y) 0) (v : Pf Γ (.mem y C) 0) :
    Pf Γ (.mem x C) (30*T+504) := by
  have u : Pf Γ (reverseAt F x) 2 := (s.allE x).enlarge (of_decide_eq_true rfl) le_rfl
  have t := reverseUse u r
  let i := plusHyp Γ (entry F y x)
  have w : Pf (entry F y x :: Γ) (entry F y x) 0 := get List.mem_cons_self
  have l := Carrier.relation (a.map i) (h.map i) (carryGraph i g) w w
    (ap (Carrier.spec (o.map i) y).1 (extra _ v))
  have j := ap (Carrier.spec (o.map i) x).2 l
  exact cite t (of_decide_eq_true rfl) (of_decide_eq_true rfl) j

theorem backLaw (h : CheckRank.Frame Γ b M) (a : Carrier.Action Γ b F)
    (g : Pf Γ (graph .condition F M S) 0) (o : Order.Frame Γ b C D)
    (s : Pf Γ (symmetric F) 0) : Pf Γ (back F C) (30*T+516) := by
  suffices q : Goal Γ (back F C) (30*T+516) from q (of_decide_eq_true rfl)
  unfold back
  apply Goal.all
  apply Goal.all
  apply Goal.imp
  apply Goal.imp
  let r := entry F.succ.succ 1 0
  let i := comp (Order.Compose.up Γ) (Order.added r _)
  let j := comp i (plusHyp _ (.mem 0 C.succ.succ))
  exact done (conditionBack (x:=1) (y:=0) (h.map j) (a.map j)
    (carryGraph j g) (o.map j) (carry j s)
    (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self))

/-- The induction variable is the endpoint whose entries are being checked.
The two parameters are the name graph and the domain of names. -/
def cleanAt (G N z : Fin n) : HF.Formula n :=
  .all ((entry G.succ z.succ 0).imp ((HF.Formula.mem 0 N.succ).imp (.mem z.succ N.succ)))

def cleanTest : HF.Formula 3 := cleanAt 1 2 0
def cleanInd : HF.Formula 3 := box (box cleanTest)
def cleanAx : HF.Formula 0 := Foundation.close (inductionF cleanInd)
def previous (G N z : Fin n) := eval (beforeF cleanInd) (two G N) z

theorem registerClean {Ω : List (HF.Formula 1)} (h : Background Ω) :
    Background (closedAtInput cleanAx :: Ω) :=
  h.consClosed (Foundation.ordinary cleanInd (by decide) (of_decide_eq_true rfl)) le_rfl le_rfl

theorem lowerClean (E : EqEnv Γ) (ih : Pf Γ (previous G N z) 0) (r : Pf Γ (entry z x c) 0) :
    Pf Γ (cleanAt G N x) 307 := by
  change Pf Γ (eval cleanTest (two G N) x) 307
  refine Foundation.Chain.fromEntry (e:=160) E (of_decide_eq_true rfl) ?_ (pad r (by decide))
  intro m Δ f i l t ml lt tz
  rw [Foundation.Chain.mapEval]
  exact Foundation.Chain.atThree (of_decide_eq_true rfl) (carryEval i ih) ml lt tz

end Q5Bounds.Frontend.SetProof.Greatest.Permutation.Mapped
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeMappedCleanStart

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeMappedCleanBase
section


/-! # The singleton labels and children of a mapped name -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Greatest.Permutation.Mapped
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Force (Pf K T get pad ap carry comp Site named)
open SetArithmetic (rename two)
open GraphKit (depth depth_rename)
open Q5Bounds.Frontend.SetProof.Order (EqEnv extra)
open Order.Compose (Hit Goal done)
open Search.Reflection.Operation.Forward.Joint
open Search.Reflection.Operation.Forward.Joint.Symmetry.Image (Keeps)
open Reverse (symmetric reverseAt reverseUse)
open Decide
open Foundation.Chain (box eval evalDepth carryEval)
open Line.Ground (inductionF beforeF progressiveF)
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {w : Site n} {F G M N C D x y z c a b p q S W κ L : Fin n}

private theorem fromTagged (E : EqEnv Γ) (k : Pf Γ (back F C) 0)
    (old : Pf Γ (Live.label C b) (2^101)) (single : Pf Γ (doubleton z z c) 0)
    (tag : Pf Γ (tagged F c b p q) 0) : Pf Γ (.mem z C) (2^101+16) := by
  have t := Hit.mk tag ((tagDepth ..).le.trans (by decide))
  have m := Hit.mk k (of_decide_eq_true rfl)
  have l := Hit.mk old (of_decide_eq_true rfl)
  have v : Pf Γ (.mem q C) (2^101+3) := ((l.atSlot q).ap t.right.left.pf).pf
  have i : Pf Γ (.mem p C) (2^101+4) :=
    ((((m.atSlot p).atSlot q).ap t.right.right.pf).ap v).pf
  have eq := Order.singletonOut (pad single (by decide)) (E.leftMem (pad t.left.pf (by decide)))
  exact pad (ap (E.mem eq (E.refl C)) i) (by decide)

private theorem singleton (E : EqEnv Γ) (k : Pf Γ (back F C) 0)
    (old : Pf Γ (Live.label C b) (2^101)) (l : Pf Γ (label F c b) 48)
    (single : Pf Γ (doubleton z z c) 0) : Pf Γ (.mem z C) (2^101+112) := by
  have test : Pf Γ (ex (doubleton 0 0 c.succ)) 12 :=
    Deriv.exI z single (of_decide_eq_true rfl)
  have t : Pf Γ (taggedAt F c b) 88 :=
    mustMatch (P:=taggedAt F c b) (Q:=.eq c b) l test
      (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  refine openPair (Q:=.mem z C) t (of_decide_eq_true rfl) (of_decide_eq_true rfl) (e:=2^101+16) ?_
  intro Δ i h
  exact fromTagged (z:=z.succ.succ) (C:=C.succ.succ) (b:=b.succ.succ) (F:=F.succ.succ)
    (p:=1) (q:=0) (c:=c.succ.succ) (E.map i)
    (carry i k) (carry i old) (carry i single) h

theorem labelBack (E : EqEnv Γ) (k : Pf Γ (back F C) 0)
    (old : Pf Γ (Live.label C b) (2^101)) (l : Pf Γ (label F c b) 48) :
    Pf Γ (Live.label C c) (2^101+118) := by
  let i := Order.added (doubleton 0 0 c.succ) Γ
  have a := singleton (z:=0) (C:=C.succ) (b:=b.succ) (F:=F.succ) (c:=c.succ)
    (E.map i) (carry i k) (carry i old) (carry i l) (get List.mem_cons_self)
  exact a.impI.allI.enlarge (of_decide_eq_true rfl) le_rfl

private theorem closeLinks (data : FamilySite.Data Γ w W κ L p M)
    (k : Pf Γ (back F w.carrier) 0) (old : Pf Γ (named w y) 512)
    (step : Pf Γ (cleanAt G w.names x) 307)
    (h : Pf Γ (links G F y x c a b) 0) :
    Pf Γ (Family.entryClauses w.carrier w.names x c) (2^102) := by
  have t := Hit.mk h ((linksDepth ..).trans (by decide))
  have i := plusHyp Γ (entry y a b)
  have oldRow := Live.oldRow (x:=y) (y:=a) (c:=b) (data.map i)
    (extra _ old) (get List.mem_cons_self)
  have u : Pf Γ (Family.entryClauses w.carrier w.names a b) (2^100+4148) :=
    oldRow.inlineProof t.left.pf
  have name : Pf Γ (.mem a w.names) (2^100+4172) := u.left (of_decide_eq_true rfl)
  have tag : Pf Γ (Live.label w.carrier b) (2^101) :=
    pad (u.right (of_decide_eq_true rfl)) (by decide)
  have v := Hit.mk step (of_decide_eq_true rfl)
  have result : Pf Γ (.mem x w.names) (2^100+4173) :=
    (((v.atSlot a).ap t.right.left.pf).ap name).pf
  have label := labelBack data.high.ground.equality k tag t.right.right.pf
  exact pad (result.andI label (of_decide_eq_true rfl)) (by decide)

theorem carryPrevious (i : Force.extend f Γ Δ) (ih : Pf Γ (previous G N z) 0) :
    Pf Δ (previous (f G) (f N) (f z)) 0 := by
  have t := carry i ih
  rw [previous,Foundation.Chain.mapEval,SetArithmetic.two_map] at t
  exact t

private theorem readOutputs (data : FamilySite.Data Γ w W κ L p M)
    (k : Pf Γ (back F w.carrier) 0) (old : Pf Γ (named w y) 0)
    (step : Pf Γ (cleanAt G w.names x) 307)
    (out : Pf Γ (outputs G F y x c) 14000) :
    Pf Γ (Family.entryClauses w.carrier w.names x c) (2^140) := by
  unfold outputs at out
  refine pad (openPair (Q:=Family.entryClauses w.carrier w.names x c) out
    (e:=2^102) ((linksDepth ..).trans (by decide)) (of_decide_eq_true rfl) ?_) (by decide)
  intro Θ j h
  have u : Pf Θ (named (w.map (Fin.succ ∘ Fin.succ)) y.succ.succ) 512 :=
    pad (carry j old) (by decide)
  have l : Pf Θ (cleanAt G.succ.succ w.names.succ.succ x.succ.succ) 307 := carry j step
  exact closeLinks (y:=y.succ.succ) (x:=x.succ.succ) (c:=c.succ.succ)
    (G:=G.succ.succ) (F:=F.succ.succ) (a:=1) (b:=0)
    (data.map j) (carry j k) u l h

theorem rows (data : FamilySite.Data Γ w W κ L p M)
    (k : Pf Γ (back F w.carrier) 0) (g : Pf Γ (graph .name G M F) 0)
    (m : Pf Γ (entry G z y) 0) (old : Pf Γ (named w y) 0)
    (ih : Pf Γ (previous G w.names z) 0) : Live.Rows Γ w z := by
  intro t Δ f i u v e
  have A := data.map i
  have m' := carry i m
  rw [Order.renameEntry] at m'
  have b : Pf Δ (outputs (f G) (f F) (f y) u v) 14000 :=
    atRow A.high.ground.equality (carryGraph i g)
      (y:=f z) (z:=f y) (x:=u) (c:=v) (pad m' (by decide)) (pad e (by decide))
  have step := lowerClean (x:=u) (c:=v) A.high.ground.equality (carryPrevious i ih) e
  exact readOutputs (y:=f y) (F:=f F) A (carry i k) (carry i old) step b

open Atoms.Equation (Unions)
open Foundation.Chain (trim joinBox splitBox)

private theorem mappedName (data : FamilySite.Data Γ w W κ L b M)
    (pair : Order.pairLaw n ∈ Γ) (unions : Unions Γ)
    (g : Pf Γ (graph .name G M F) 0) (k : Pf Γ (back F w.carrier) 0)
    (ih : Pf Γ (previous G w.names z) 0)
    (m : Pf Γ (entry G z y) 0) (old : Pf Γ (named w y) 0) :
    Pf Γ (named w z) (2^142) := by
  have r := readEntry data.high.ground.equality g (pad m (by decide))
  have p := Hit.mk r ((reportSmall ..).trans (by decide))
  exact Live.ofRows data pair unions (rows data k g m old ih) (pad p.left.pf (by decide))

attribute [local irreducible] graph

set_option maxHeartbeats 210000 in
private theorem atEndpoint (data : FamilySite.Data Γ w W κ L b M)
    (pair : Order.pairLaw n ∈ Γ) (unions : Unions Γ)
    (g : Pf Γ (graph .name G M F) 0) (k : Pf Γ (back F w.carrier) 0)
    (ih : Pf Γ (previous G w.names z) 0) :
    Pf Γ (cleanAt G w.names z) (2^142+8) := by
  let P := entry G.succ z.succ 0
  let Q := HF.Formula.mem 0 w.names.succ
  let Δ := Q :: P :: Γ.map (rename Fin.succ)
  have i : Force.extend Fin.succ Γ Δ := fun _ m => .tail _ (.tail _ (List.mem_map_of_mem m))
  have ih' : Pf Δ (previous G.succ w.names.succ z.succ) 0 := carryPrevious i ih
  have g' : Pf Δ (graph .name G.succ M.succ F.succ) 0 := carryGraph i g
  have k' : Pf Δ (back F.succ w.carrier.succ) 0 := carry i k
  have e : Pf Δ (entry G.succ z.succ 0) 0 := get (.tail _ List.mem_cons_self)
  have live : Pf Δ (named (w.map Fin.succ) 0) 0 := get List.mem_cons_self
  have t : Pf Δ (.mem z.succ w.names.succ) (2^142) :=
    mappedName (Γ:=Δ) (G:=G.succ) (F:=F.succ) (y:=0) (z:=z.succ) (data.map i)
      (Graph.carryPair i pair) (unions.map i) g' k' ih' e live
  exact t.impI.impI.allI.enlarge (of_decide_eq_true rfl) le_rfl

private theorem strengthen (ih : Pf Γ (previous G N z) 0)
    (q : Pf Γ (cleanAt G N z) (2^142+8)) :
    Pf Γ (eval cleanInd (two G N) z) (2^142+122) := by
  have j : Pf Γ (eval (beforeF (box (box cleanTest))) (two G N) z) 0 := ih
  have a := trim (u:=box cleanTest) (of_decide_eq_true rfl) (of_decide_eq_true rfl) j
  have b := trim (u:=cleanTest) (of_decide_eq_true rfl) (of_decide_eq_true rfl) a
  have p : Pf Γ (eval cleanTest (two G N) z) (2^142+8) := q
  exact pad (joinBox (u:=box cleanTest) (of_decide_eq_true rfl)
    (joinBox (u:=cleanTest) (of_decide_eq_true rfl) p b) a)
    (by decide)

private theorem atGround (u : HF.Formula 3) (r : depth u ≤ 80)
    (law : Order.closed n (Foundation.close (inductionF u)) ∈ Γ)
    (step : Pf (eval (beforeF u) (two G.succ N.succ) 0 :: Γ.map (rename Fin.succ))
      (eval u (two G.succ N.succ) 0) (2^142+122)) (z : Fin n) :
    Pf Γ (eval u (two G N) z) (2^142+131) := by
  have p : Pf Γ (rename (two G N) (progressiveF u)) (2^142+128) := by
    rw [progressiveF,rename,rename,SetArithmetic.two_map]
    apply step.impI.allI.enlarge _ le_rfl
    simp only [price,depth,evalDepth,beforeF,depth_rename,K]
    omega
  have h := Foundation.reopenAt (p:=inductionF u) (two G N)
    (by rw [Line.Ground.depth_induction]; omega) law
  rw [inductionF,rename] at h
  exact (ap h p).specialise z (by rw [price,depth]; unfold K; omega)

set_option maxHeartbeats 220000 in
theorem allClean (data : FamilySite.Data Γ w W κ L b M)
    (pair : Order.pairLaw n ∈ Γ) (unions : Unions Γ)
    (g : Pf Γ (graph .name G M F) 0) (k : Pf Γ (back F w.carrier) 0)
    (ind : Order.closed n cleanAx ∈ Γ) (z : Fin n) :
    Pf Γ (cleanAt G w.names z) (2^142+179) := by
  let P := previous G.succ w.names.succ 0
  let Δ := P :: Γ.map (rename Fin.succ)
  have i := Order.added P Γ
  have s : Pf Δ P 0 := get List.mem_cons_self
  have g' : Pf Δ (graph .name G.succ M.succ F.succ) 0 := carryGraph i g
  have k' : Pf Δ (back F.succ w.carrier.succ) 0 := carry i k
  have t := atEndpoint (G:=G.succ) (F:=F.succ) (z:=0) (data.map i)
    (Graph.carryPair i pair) (unions.map i) g' k' s
  have u := strengthen (G:=G.succ) (N:=w.names.succ) (z:=0) s t
  have lo : depth cleanTest ≤ 40 := by decide
  have md := Foundation.Chain.boxDepth cleanTest
  have hi := Foundation.Chain.boxDepth (box cleanTest)
  have a : Pf Γ (eval cleanInd (two G w.names) z) (2^142+131) :=
    atGround (G:=G) (N:=w.names) cleanInd (by unfold cleanInd; omega) ind u z
  have b := (splitBox (u:=box cleanTest) (by omega) a).1
  exact (splitBox (u:=cleanTest) (by omega) b).1

private theorem useClean (h : Pf Γ (cleanAt G N z) (2^142+179))
    (s : Pf Γ (symmetric G) 0) (m : Pf Γ (entry G y z) 0) (v : Pf Γ (.mem y N) 0) :
    Pf Γ (.mem z N) (2^142+183) := by
  have a : Pf Γ (reverseAt G y) 2 := (s.allE y).enlarge (of_decide_eq_true rfl) le_rfl
  have b := reverseUse a m
  have t := Hit.mk h (of_decide_eq_true rfl)
  exact (((t.atSlot y).ap b).ap v).pf

open private Line.rename_comp from Hub.ClassCost

/-- The single carrier cut leaves the name induction below the budget
for preservation of the domain of names. -/
theorem keepsNames (data : FamilySite.Data Γ w W κ L b M)
    (pair : Order.pairLaw n ∈ Γ) (unions : Unions Γ)
    (g : Pf Γ (graph .name G M F) 0) (sg : Pf Γ (symmetric G) 0)
    (sf : Pf Γ (symmetric F) 0)
    (a : Carrier.Action Γ b F) (o : Order.Frame Γ b w.carrier w.order)
    (c : Pf Γ (graph .condition F M S) 0) (ind : Order.closed n cleanAx ∈ Γ) :
    Keeps Γ G w.names := by
  have law := backLaw data.high a c o sf
  intro m Δ f i y z r v
  let P := back (f F) (f w.carrier)
  have l : Pf Δ P (30*T+516) := carry i law
  have j := comp i (plusHyp Δ P)
  have ax := i _ ind
  rw [Order.closed, Line.rename_comp, show f ∘ (Fin.elim0 : Fin 0 → Fin n) = Fin.elim0 from
    funext (fun l => l.elim0)] at ax
  have q := allClean (data.map j) (Graph.carryPair j pair) (unions.map j)
    (carryGraph j g) (get List.mem_cons_self) (.tail _ ax) z
  have t := useClean q (carry j sg) (extra P r) (extra P v)
  exact pad (cite l (of_decide_eq_true rfl) (of_decide_eq_true rfl) t) (by decide)

end Q5Bounds.Frontend.SetProof.Greatest.Permutation.Mapped
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeMappedCleanBase

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeJointGraphAction
section





/-! # Deriving the condition and name laws from the condition action

The same pair of graph witnesses is used for all the laws. Functionality,
reversal and totality at all smaller levels are available after the cuts.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Symmetry.Image
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Force Decide
open GraphKit (depth depth_rename depth_and depth_ex)
open SetArithmetic (rename)
open Order.Compose (Hit Goal done)
open Greatest.Permutation (Target graph Swaps Ext cite carryGraph)
open Greatest.Permutation.Reverse (symmetric)
open Greatest.Permutation.Table (defines noSelf Agreement swaps)
open Greatest.Permutation.Total (allLevels allSize)
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {w : Site n} {p q t z b c L M F H S r W κ U : Fin n}

open Greatest.Permutation.Mapped (cleanAx keepsNames)

def RunAction (Γ : List (HF.Formula n)) (b F : Fin n) : Prop :=
  ∀ {Q : HF.Formula n}, depth Q ≤ 1000 →
    (∀ {Δ : List (HF.Formula n)}, Force.extend id Γ Δ →
      Greatest.Permutation.Carrier.Action Δ b F → Pf Δ Q (35*T+307)) → Pf Γ Q (35*T+310)

theorem verifyAction (data : FamilySite.Data Γ w W κ U b M)
    (ord : Order.Frame Γ b w.carrier w.order) (pair : Order.pairLaw n ∈ Γ)
    (un : Atoms.Equation.Unions Γ) (ind : Order.closed n cleanAx ∈ Γ)
    (a : Pf Γ (graph .condition F M S) 0) (h : Pf Γ (graph .name H M F) 0)
    (localProof : Swaps (scope Γ b F H) S →
      RunAction (scope Γ b F H) b F ∧ MeetImage (scope Γ b F H) w F p t) :
    VerifyAt (allLevels F b :: Γ) w p t S F H := by
  intro sw Q size body
  let Θ := scope Γ b F H
  have fromΓ := enterScope Γ b F H
  have j : Force.extend id (allLevels F b :: Γ) Θ :=
    Atoms.EqLogic.keep fun _ k => .tail _ (.tail _ (.tail _ (.tail _ k)))
  obtain ⟨run, m⟩ := localProof (sw.map j)
  refine run size ?_
  intro Δ f k
  let i := comp fromΓ f
  have d := data.map i
  have o := ord.map i
  have pairs := Graph.carryPair i pair
  have u := carryGraph i a
  have v := carryGraph i h
  have r : Pf Θ (symmetric F) 0 := get (.tail _ List.mem_cons_self)
  have s : Pf Θ (symmetric H) 0 := get List.mem_cons_self
  have z : Pf Θ (functional H) 0 := get (.tail _ (.tail _ List.mem_cons_self))
  have r' : Pf Δ (symmetric F) 0 := carry f r
  have s' : Pf Δ (symmetric H) 0 := carry f s
  have z' : Pf Δ (functional H) 0 := carry f z
  have c : Keeps Δ F w.carrier := Greatest.Permutation.Carrier.conditions k d.high u o
  have l : Keeps Δ H w.names := keepsNames (w:=w) d pairs (un.map i) v s' r' k o u (DecoderArithmetic.Values.closedMap i ind)
  have e := edges (w:=w) d.high o pairs u k
  exact body f ⟨c,l,e,Greatest.Permutation.Mapped.preserves (A:=w) d.high.ground.equality c e z' v,fun j => m (comp f j)⟩

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Symmetry.Image
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeJointGraphAction

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeMixedBase
section




/-! # At a fixed index the two firings have a common destination

At a used index every image row belongs to the cut. A firing of this
row can be sent on to the refinement with its original antecedent.
At the other indices the refinement has no row at all. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Greatest.Permutation.Mixed
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic CodeInduction
open Force (Pf K get ap pad carry comp)
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_ex depth_rename)
open GraphKit.Orders (coordinateF inLevelF regularF stepF dep_in dep_fire dep_con dep_step)
open Q5Bounds.Frontend.SetProof.Order (EqEnv extra added)
open Order.Compose (Hit Ground Goal done small renCoord renCons renRow renHas)
open Q5Bounds.Choice.SetForcing.Term (rowF hasF consistentF)
open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open private Q5Bounds.Choice.SetForcing.Term.fireF from Q5Bounds.Choice.TermTest
local notation "fires" => Q5Bounds.Choice.SetForcing.Term.fireF
open private Line.rename_and Line.rename_ex Line.rename_comp
  from Hub.ClassCost
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {F S L M τ i j g x y z v w u a b p q c r t s : Fin n}
    {P Q R : HF.Formula n}
open Order.Compose.Joint (cover makeFire retain)
open Order.Compose.Joint.Ordinals (coverAt)
open Table (used renUsed)

theorem usedDepth (p t τ i : Fin n) : depth (used p t τ i) = 45 := by
  simp only [used,depth_ex,Switch.orDepth,Table.depHas]; rfl

theorem seen (a : Pf Γ (orF (hasF p τ i y x) (hasF t τ i y x)) d) :
    Pf Γ (used p t τ i) (d+24) := by
  unfold used
  apply Deriv.exI y (d:=d+12) _ (by simp only [price,depth_ex,Switch.orDepth,Table.depHas];decide)
  rw [Line.rename_ex]
  exact Deriv.exI x a (by simp only [price,depth_ex,depth_rename,Switch.orDepth,Table.depHas];decide)

theorem has (h : Pf Γ (.mem w p) 24) (r : Pf Γ (rowF w τ i y a) 24) :
    Pf Γ (hasF p τ i y a) 60 := by
  refine Goal.witness (P:=andF (.mem 0 p.succ) (rowF 0 τ.succ i.succ y.succ a.succ))
    w ?_ (of_decide_eq_true rfl)
  rw [Line.rename_and,renRow]
  exact (done h).leftRight (done r)

/-- The source and the refinement determine the used indices. -/
def Stays (Γ : List (HF.Formula n)) (b p t q r : Fin n) : Prop :=
  ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ τ i w y a, Pf Δ (.mem τ (f b)) 0 → Pf Δ (coordinateF τ) 0 →
      Pf Δ (used (f p) (f t) τ i) 0 → Pf Δ (.mem w (f q)) 24 →
      Pf Δ (rowF w τ i y a) 24 → Pf Δ (.mem w (f r)) (2^230)

theorem Stays.map (a : Stays Γ b p t q r) (j : Force.extend f Γ Δ) :
    Stays Δ (f b) (f p) (f t) (f q) (f r) := fun k => a (comp j k)

theorem onFire (h : Pf Γ (fires g z τ s i y) 0)
    (body : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ w a, Pf Δ (.mem w (f z)) 24 → Pf Δ (rowF w (f τ) (f i) (f y) a) 24 →
        Pf Δ (tripleF (f g) (f τ) (f s) a) 24 →
        Pf Δ (fires (f g) (f x) (f τ) (f s) (f i) (f y)) d) :
    Pf Γ (fires g x τ s i y) (max d 24+96) := by
  let P := andF (hasF z.succ τ.succ i.succ y.succ 0) (tripleF g.succ τ.succ s.succ 0)
  let Q := andF (.mem 0 z.succ.succ) (rowF 0 τ.succ.succ i.succ.succ y.succ.succ 1)
  have k := added Q (P :: Γ.map (rename Fin.succ))
  have u := Hit.mk h (Order.Compose.small (dep_fire ..))
  have v := u.opened.left.opened
  have w := body (comp (added P Γ) k) 0 1 v.left.pf v.right.pf (carry k u.opened.right.pf)
  apply pad (d:=max 0 (max 24 d+48)+48) _ (by omega)
  refine u.elim (e:=max 24 d+48) ?_ (Order.Compose.small (dep_fire ..))
  exact u.opened.left.elim (p:=rename Fin.succ (fires g x τ s i y)) (e:=d) (done w)

end Q5Bounds.Frontend.SetProof.Greatest.Permutation.Mixed
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeMixedBase

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeMixedHistory
section



/-! # Opening both comparisons in a single history. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Greatest.Permutation.Mixed
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic CodeInduction
open Force (Pf K get ap pad carry comp)
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_ex depth_rename)
open GraphKit.Orders (coordinateF inLevelF regularF stepF dep_in dep_fire dep_con dep_step)
open Q5Bounds.Frontend.SetProof.Order (EqEnv extra added)
open Order.Compose (Hit Ground Goal done small renCoord renCons renRow renHas)
open Q5Bounds.Choice.SetForcing.Term (rowF hasF consistentF)
open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open private Q5Bounds.Choice.SetForcing.Term.fireF from Q5Bounds.Choice.TermTest
local notation "fires" => Q5Bounds.Choice.SetForcing.Term.fireF
open private Line.rename_and Line.rename_ex Line.rename_comp
  from Hub.ClassCost
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {F S L M τ i j g x y z v w u a b p q c r t s : Fin n}
    {P Q R : HF.Formula n}
open Order.Compose.Joint (cover makeFire retain)
open Order.Compose.Joint.Ordinals (coverAt)
open Table (used renUsed)

open GraphKit.Orders (relationF dep_relation)
open Q5Bounds.Frontend.SetProof.Order (history renameRecord renameStep renameHistory renameRelation)
open Order.Compose (renReg)
open private renameId from Hub.CodeSetBlock

theorem carryLaw (i : Force.extend f Γ Δ) (a : Order.closed n Order.Change.law ∈ Γ) :
    Order.closed m Order.Change.law ∈ Δ := by
  have h := i _ a
  rw [Order.closed,Line.rename_comp,show f ∘ (Fin.elim0 : Fin 0 → Fin n) = Fin.elim0
    from funext (fun t => t.elim0)] at h
  exact h

private theorem transfer (a : Order.closed n Order.Change.law ∈ Γ)
    (reg : Pf Γ (regularF b) 24) (hist : Pf Γ (history g b) 24)
    (other : Hit Γ (Order.record j b t r) 0) :
    Pf Γ (stepF g b t r) (2^225+4) := by
  let Ω := [closedAtInput Order.Change.law]
  have h : Order.Inputs Ω Γ b := by
    intro u hu
    obtain rfl := List.mem_singleton.mp hu
    rw [closedAtInput,Line.rename_comp,
      show (fun _ : Fin 1 => b) ∘ (Fin.elim0 : Fin 0 → Fin 1) = Fin.elim0
        from funext (fun t => t.elim0)]
    exact a
  let σ : Fin 6 → Fin n := Fin.cases b (Fin.cases g (Fin.cases j
    (Fin.cases t (Fin.cases r (fun _ => b)))))
  have ij : closedAtInput Order.Change.law ∈ Ω := List.mem_cons_self
  have u := carry (h.fill σ rfl) (Order.Change.changeHistory (Order.Change.ofOrdinary ij))
  simp only [rename,regularF,Line.rename_comp,renameHistory,renameStep] at u
  exact ap (ap (ap (ap u reg) hist) other.left.pf) other.right.pf

def Run (Γ : List (HF.Formula n)) (b q t r : Fin n) (P : HF.Formula n) :=
  ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ g, Pf Δ (history g (f b)) 0 → Pf Δ (stepF g (f b) (f q) (f q)) 0 →
    Pf Δ (stepF g (f b) (f t) (f r)) 0 → Pf Δ (rename f P) (2^233)

private theorem under (law : Order.closed n Order.Change.law ∈ Γ) (reg : Pf Γ (regularF b) 24)
    (high : Hit Γ (Order.record g b q q) 0) (low : Hit Γ (Order.record j b t r) 0)
    (s : depth P ≤ 430) (body : Run Γ b q t r P) : Pf Γ P (2^233+9) := by
  let A := history g b
  let B := stepF g b q q
  let C := stepF g b t r
  let Ξ := C :: B :: A :: Γ
  have i : Force.extend id Γ Ξ :=
    comp (plusHyp Γ A) (comp (plusHyp _ B) (plusHyp _ C))
  have tr := transfer law reg high.left.pf low
  have p : Pf Ξ A 0 := get (.tail _ (.tail _ List.mem_cons_self))
  have k : Pf Ξ B 0 := get (.tail _ List.mem_cons_self)
  have l : Pf Ξ C 0 := get List.mem_cons_self
  have z := body i g p k l
  rw [renameId] at z
  have h := cite (extra B (extra A tr)) ((dep_step ..).trans (by decide)) (s.trans (by decide)) z
  have m := cite (extra A high.right.pf) (high.right.size.trans (by decide)) (s.trans (by decide)) h
  exact cite high.left.pf (high.left.size.trans (by decide)) (s.trans (by decide)) m

theorem atComparisons (law : Order.closed n Order.Change.law ∈ Γ) (reg : Pf Γ (regularF b) 24)
    (high : Pf Γ (relationF b q q) 5318) (low : Pf Γ (relationF b t r) 5318)
    (s : depth P ≤ 430) (body : Run Γ b q t r P) : Pf Γ P (2^233+105) := by
  let A := Order.witness b q q
  let B := Order.witness b.succ t.succ r.succ
  have h : Hit Γ (ex A) 5318 := ⟨high,Order.Compose.small (dep_relation ..)⟩
  have i := added A Γ
  have j := added B (A :: Γ.map (rename Fin.succ))
  have l := carry i low
  rw [renameRelation] at l
  have u : Hit (A :: Γ.map (rename Fin.succ)) (ex B) 5318 :=
    ⟨l,Order.Compose.small (dep_relation ..)⟩
  have k := comp i j
  have rg := carry k reg
  rw [renReg] at rg
  have y := h.opened.map j
  rw [show A = Order.record 0 b.succ q.succ q.succ from rfl,renameRecord] at y
  refine h.elim (e:=2^233+57) ?_ s
  refine u.elim (e:=2^233+9) ?_
  intro cap
  refine under (j:=0) (t:=t.succ.succ) (r:=r.succ.succ) (carryLaw k law) rg y u.opened cap ?_
  intro m Δ f v g o a b
  rw [Line.rename_comp,Line.rename_comp]
  exact body (comp i (comp j v)) g o a b

end Q5Bounds.Frontend.SetProof.Greatest.Permutation.Mixed
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeMixedHistory

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeMixedFire
section


/-! # Dispatch at a fixed index -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Greatest.Permutation.Mixed
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic CodeInduction
open Force (Pf K get ap pad carry comp)
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_ex depth_rename)
open GraphKit.Orders (coordinateF inLevelF regularF stepF dep_in dep_fire dep_con dep_step)
open Q5Bounds.Frontend.SetProof.Order (EqEnv extra added)
open Order.Compose (Hit Ground Goal done small renCoord renCons renRow renHas)
open Q5Bounds.Choice.SetForcing.Term (rowF hasF consistentF)
open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open private Q5Bounds.Choice.SetForcing.Term.fireF from Q5Bounds.Choice.TermTest
local notation "fires" => Q5Bounds.Choice.SetForcing.Term.fireF
open private Line.rename_and Line.rename_ex Line.rename_comp
  from Hub.ClassCost
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {F S L M τ i j g x y z v w u a b p q c r t s : Fin n}
    {P Q R : HF.Formula n}
open Order.Compose.Joint (cover makeFire retain)
open Order.Compose.Joint.Ordinals (coverAt)
open Table (used renUsed)

theorem toRefinement (st : Stays Γ b p t q r) (lt : Pf Γ (.mem τ b) 0)
    (co : Pf Γ (coordinateF τ) 0) (act : Pf Γ (used p t τ i) 0)
    (cv : Pf Γ (cover q t z) 256) (c : Pf Γ (consistentF g t r τ s) (2^145))
    (h : Pf Γ (fires g z τ s i y) 0) : Pf Γ (fires g t τ s i y) (2^231) := by
  refine pad (onFire (x:=t) (d:=2^230+140) h ?_) (by decide)
  intro m Δ f j w a mw row tr
  have k : Pf Δ (cover (f q) (f t) (f z)) 256 := carry j cv
  let A := HF.Formula.mem w (f q)
  let B := HF.Formula.mem w (f t)
  have cc := carry j c
  have test := carry j act
  have ct := carry j co
  rw [renCons] at cc
  rw [renUsed] at test
  rw [renCoord] at ct
  have u := st (comp j (plusHyp Δ A)) (f τ) (f i) w (f y) a
    (extra A (carry j lt)) (extra A ct) (extra A test) (get List.mem_cons_self) (extra A row)
  have l := retain (extra A cc) (makeFire u (extra A row) (extra A tr))
  have z := makeFire (w:=w) (x:=f t) (get (d:=0) List.mem_cons_self)
    (extra B row) (extra B tr)
  exact pad (Decide.Graph.casesOr (coverAt k mw) (Order.Compose.small (dep_fire ..)) l z) (by decide)

theorem toImage (off : Pf Γ (Force.N (used p t τ i)) 0)
    (cv : Pf Γ (cover q t z) 256) (h : Pf Γ (fires g z τ s i y) 0) :
    Pf Γ (fires g q τ s i y) (2^231) := by
  refine pad (onFire (x:=q) (d:=350) h ?_) (by decide)
  intro m Δ f j w a mw row tr
  have k : Pf Δ (cover (f q) (f t) (f z)) 256 := carry j cv
  let A := HF.Formula.mem w (f q)
  let B := HF.Formula.mem w (f t)
  have no := carry j off
  rw [Force.N,rename,renUsed] at no
  have l := makeFire (w:=w) (x:=f q) (get (d:=0) List.mem_cons_self)
    (extra A row) (extra A tr)
  have pos := has (Γ:=B :: Δ) (w:=w) (p:=f t) (get List.mem_cons_self) (extra B row)
  have a' := seen (p:=f p) (t:=f t) (τ:=f τ) (i:=f i) (y:=f y) (x:=a)
    (Switch.right pos (by simp only [Switch.orDepth, Table.depHas]; decide))
  have bad := ap (extra B no) a'
  exact pad (Decide.Graph.casesOr (coverAt k mw) (Order.Compose.small (dep_fire (f g) (f q) (f τ) (f s) (f i) (f y))) l
    (Switch.fromFalse bad (Order.Compose.small (dep_fire (f g) (f q) (f τ) (f s) (f i) (f y))))) (by decide)

end Q5Bounds.Frontend.SetProof.Greatest.Permutation.Mixed
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeMixedFire

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeMixedCons
section


/-! # Consistency of the two full conditions at one common test -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Greatest.Permutation.Mixed
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic CodeInduction
open Force (Pf K get ap pad carry comp)
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_ex depth_rename)
open GraphKit.Orders (coordinateF inLevelF regularF stepF dep_in dep_fire dep_con dep_step)
open Q5Bounds.Frontend.SetProof.Order (EqEnv extra added)
open Order.Compose (Hit Ground Goal done small renCoord renCons renRow renHas)
open Q5Bounds.Choice.SetForcing.Term (rowF hasF consistentF)
open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open private Q5Bounds.Choice.SetForcing.Term.fireF from Q5Bounds.Choice.TermTest
local notation "fires" => Q5Bounds.Choice.SetForcing.Term.fireF
open private Line.rename_and Line.rename_ex Line.rename_comp
  from Hub.ClassCost
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {F S L M τ i j g x y z v w u a b p q c r t s : Fin n}
    {P Q R : HF.Formula n}
open Order.Compose.Joint (cover makeFire retain)
open Order.Compose.Joint.Ordinals (coverAt)
open Table (used renUsed)

open Order.Compose (up unpack evalAt stepCarry build)
open Order.Compose.Joint (trigger)
open Q5Bounds.Frontend.SetProof.Order (history renameHistory)

private theorem agrees (h : Pf Γ (consistentF g x z τ s) (2^145))
    (l : Pf Γ (fires g x τ s i u) (2^231)) (r : Pf Γ (fires g x τ s i v) (2^231)) :
    Pf Γ (.eq u v) (2^231+6) := by
  have p := ((Hit.mk h (Order.Compose.small (dep_con g x z τ s))).atSlot i).atSlot u
  exact pad (((p.left.ap l).atSlot v).ap r).pf (by decide)

/-- The branch is selected once for both outputs, at their common index. -/
theorem compare (st : Stays Γ b p t q r) (lt : Pf Γ (.mem τ b) 0)
    (co : Pf Γ (coordinateF τ) 0) (cv : Pf Γ (cover q t z) 256)
    (h : Pf Γ (consistentF g q q τ s) (2^145)) (k : Pf Γ (consistentF g t r τ s) (2^145))
    (l : Pf Γ (fires g z τ s i u) 0) (j : Pf Γ (fires g z τ s i v) 0) :
    Pf Γ (.eq u v) (2^231+26) := by
  let A := used p t τ i
  let B := Force.N A
  have em : Hit Γ (orF A B) 2 := by
    have w : depth (orF A B) ≤ 430 := by
      simp only [A,B,Force.N,Switch.orDepth,depth,usedDepth]; decide
    exact ⟨(done (get (d:=0) (u:=B) (Γ:=B :: Γ) List.mem_cons_self)).imp w,w⟩
  refine Decide.Graph.casesOr (R:=.eq u v) (e:=2^231+6) (j:=2^231+6) em (of_decide_eq_true rfl) ?_ ?_
  · have a : Pf (A :: Γ) A 0 := get List.mem_cons_self
    have f : Stays (A :: Γ) b p t q r := Stays.map st (plusHyp Γ A)
    exact agrees (extra A k)
      (toRefinement f (extra A lt) (extra A co) a (extra A cv) (extra A k) (extra A l))
      (toRefinement f (extra A lt) (extra A co) a (extra A cv) (extra A k) (extra A j))
  · have no : Pf (B :: Γ) B 0 := get List.mem_cons_self
    exact agrees (extra B h) (toImage no (extra B cv) (extra B l))
      (toImage no (extra B cv) (extra B j))

theorem consistent (st : Stays Γ b p t q r) (lt : Pf Γ (.mem τ b) 0)
    (co : Pf Γ (coordinateF τ) 0) (cv : Pf Γ (cover q t z) 256)
    (h : Pf Γ (consistentF g q q τ s) (2^145)) (k : Pf Γ (consistentF g t r τ s) (2^145)) :
    Pf Γ (consistentF g z z τ s) (2^232) := by
  let A := fires g.succ.succ z.succ.succ τ.succ.succ s.succ.succ 1 0
  let B := fires g.succ.succ.succ z.succ.succ.succ τ.succ.succ.succ s.succ.succ.succ 2 0
  let Ω := (Γ.map (rename Fin.succ)).map (rename Fin.succ)
  have e := comp (up Γ) (added A (Γ.map (rename Fin.succ)))
  have f := added B (A :: Ω)
  have j := comp e f
  have cc := carry j co
  have l := carry j h
  have u := carry j k
  rw [renCoord] at cc
  rw [renCons] at l u
  have z' := compare (s:=s.succ.succ.succ) (i:=2) (u:=1) (v:=0) (z:=z.succ.succ.succ)
    (Stays.map st j) (carry j lt) cc (carry j cv) l u
    (carry f (get (d:=0) (u:=A) List.mem_cons_self)) (get List.mem_cons_self)
  have idA : Goal Ω (A.imp A) 2 := (done (get (d:=0) List.mem_cons_self)).imp
  exact pad (((done z').imp.all.imp.leftRight idA).all.all
    (Order.Compose.small (dep_con g z z τ s))) (by decide)

theorem diagonal (st : Stays Γ b p t q r) (ground : Ground Γ)
    (hist : Pf Γ (history g b) 0) (qq : Pf Γ (stepF g b q q) 0)
    (tr : Pf Γ (stepF g b t r) 0)
    (l : Pf Γ (Order.Compose.sub q z) 256) (u : Pf Γ (Order.Compose.sub t z) 256)
    (cv : Pf Γ (cover q t z) 256) (raw : Pf Γ (Order.Compose.raw z) (2^180))
    (rank : Pf Γ (inLevelF z b) (2^180)) : Pf Γ (stepF g b z z) (2^232+86) := by
  refine Order.Compose.build (g:=g) (s:=b) (x:=z) (y:=z) (d:=2^232) (pad rank (by decide)) (pad rank (by decide)) (pad raw (by decide)) ?_
  intro m Δ f j τ s lt co act
  have hi := carry j hist
  rw [renameHistory] at hi
  have q' := stepCarry j qq
  have t' := stepCarry j tr
  have a := Order.Compose.unpack q'
  have y := trigger (ground.map j) hi a.left.pf lt co a.right.right.left (carry j l) act
  have v := trigger (ground.map j) hi a.left.pf lt co (Order.Compose.unpack t').right.right.left (carry j u) act
  exact consistent (Stays.map st j) lt co (carry j cv)
    (pad (evalAt q' lt co y) (by decide)) (pad (evalAt t' lt co v) (by decide))

end Q5Bounds.Frontend.SetProof.Greatest.Permutation.Mixed
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeMixedCons

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeMixedSupport
section


/-! # Supporting two full-height conditions on a common union. -/

noncomputable section
namespace Q5Bounds.Frontend.SetProof.Order.Compose.Joint.Ordinals
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open GraphKit (depth depth_rename depth_and depth_ex)
open Force (Pf K get ap pad carry)
open SetArithmetic (rename two three)
open private Line.rename_and Line.rename_ex Line.rename_comp from Hub.ClassCost
open GraphKit.Orders (inLevelF dep_in regularF coordinateF stepF cutF)
open Q5Bounds.Theory (ordinalFormula)
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {x y z t a b c w s u v r g : Fin n} {f : Fin n → Fin m} {Ω : List (HF.Formula 1)}

open private Decide.NameChild.existsLevel from Hub.CodeFamilyCheckFirst
open Atoms.Equation (join Unions makeSet openOne)
open Measure.Pinned (joint)
variable {p : Fin n} {α : Fin 19 → Fin n}

open private allRows from Hub.ForcingJointSetup

private theorem bothInside (k : Ground Γ) (reg : Pf Γ (regularF b) 24)
    (ix : Pf Γ (inLevelF x b) 24)
    (iy : Pf Γ (inLevelF y b) 24) (cv : Pf Γ (cover x y z) 256)
    (rawZ : Pf Γ (raw z) (2^110+224)) : Pf Γ (inLevelF z b) (2^110+579) := by
  have o := ordOfReg reg
  have lev := Decide.NameChild.existsLevel ix
  have hy := pad iy (show 24 ≤ 2^100+1024 by decide)
  have ranks₀ := (Hit.mk rawZ (small (depthRaw z))).ranksAt reg
  let P := andF (.mem 0 b.succ) (rank z.succ b.succ 0)
  have i := added P Γ
  have ord := carry i o
  rw [renOrd] at ord
  have u := allRows (u:=0) (z:=z.succ) (k.map i) ord (Rank.carryIn i ix)
    (Rank.carryIn i hy) (carry i cv) ranks₀.opened.right
  have l := lowerOfBound ranks₀.opened.left.pf u
  have low : Pf Γ (lowerBound z b) (2^110+323) := by
    refine ranks₀.elim (e:=2^100+2287) ?_ (small (lowerDepth ..))
    rw [renLower]
    exact done l
  exact fromLower k o lev low

theorem fullSupport (k : Inputs Γ) (reg : Pf Γ (regularF b) 24)
    (hi : Pf Γ (stepF g b x x) 0)
    (lo : Pf Γ (stepF g b y c) 0) (both : Pf Γ (doubleton x y p) 0)
    (un : Pf Γ (join p z) 0) : Support Γ b x y z := by
  have E := k.ground.equality
  have cv := pad (coverJoin E both un) (show 175 ≤ 256 by decide)
  have h := unpack hi
  have l := unpack lo
  have uz := rawJoin k cv h.right.right.left l.right.right.left
  have j := bothInside k.ground reg h.left.pf l.left.pf cv uz
  exact ⟨pad (subJoin (E.leftMem (pad both (by decide))) un) (by decide),
    pad (subJoin (E.rightMem (pad both (by decide))) un) (by decide),cv,
    pad uz (by decide),pad j (by decide)⟩

end Q5Bounds.Frontend.SetProof.Order.Compose.Joint.Ordinals
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeMixedSupport

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeMixedUnion
section







/-! # The union of the image condition and the refinement, in one history. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Greatest.Permutation.Mixed
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic CodeInduction
open Force (Pf K get ap pad carry comp)
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_ex depth_rename)
open GraphKit.Orders (coordinateF inLevelF regularF stepF dep_in dep_fire dep_con dep_step)
open Q5Bounds.Frontend.SetProof.Order (EqEnv extra added)
open Order.Compose (Hit Ground Goal done small renCoord renCons renRow renHas)
open Q5Bounds.Choice.SetForcing.Term (rowF hasF consistentF)
open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open private Q5Bounds.Choice.SetForcing.Term.fireF from Q5Bounds.Choice.TermTest
local notation "fires" => Q5Bounds.Choice.SetForcing.Term.fireF
open private Line.rename_and Line.rename_ex Line.rename_comp
  from Hub.ClassCost
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {F S L M τ i j g x y z v w u a b p q c r t s : Fin n}
    {P Q R : HF.Formula n}
open Order.Compose.Joint (cover makeFire retain)
open Order.Compose.Joint.Ordinals (coverAt)
open Table (used renUsed)

open Q5Bounds.Frontend.SetProof.Order (history renameHistory pairLaw)
open Order.Compose (stepSelf unpack stepCarry renReg)
open Order.Compose.Joint (shrink Support)
open Order.Compose.Joint.Ordinals (Inputs fullSupport)
open Atoms.Equation (join Unions makeSet openOne)
open Measure.Pinned (joint jointOfSteps)
variable {W : Force.Site n}

private theorem atUnion (st : Stays Γ b p t q r) (ground : Ground Γ)
    (o : Order.Frame Γ b W.carrier W.order) (pairs : Order.pairLaw n ∈ Γ)
    (hist : Pf Γ (history g b) 0) (qq : Pf Γ (stepF g b q q) 0)
    (tr : Pf Γ (stepF g b t r) 0) (a : Support Γ b q t z) :
    Pf Γ (joint W q t) (2^232+89) := by
  have d := diagonal st ground hist qq tr a.left a.right a.split a.rawZ a.rankZ
  let A := stepF g b z z
  have zz : Pf (A :: Γ) (stepF g b z z) 64 := get List.mem_cons_self
  have h := Order.Compose.Joint.shrink zz (pad (extra A a.left) (by decide))
    (pad (extra A (Order.Compose.unpack qq).left.pf) (by decide))
  have k := Order.Compose.Joint.shrink zz (pad (extra A a.right) (by decide))
    (pad (extra A (Order.Compose.unpack tr).left.pf) (by decide))
  have u := jointOfSteps W (o.push A) (.tail _ pairs) (extra A hist)
    (pad h (by decide)) (pad k (by decide)) (pad (extra A (stepSelf tr)) (by decide)) (extra A qq)
  exact cite (P:=stepF g b z z) (Q:=joint W q t) d ((dep_step ..).trans (by decide)) (of_decide_eq_true rfl) u

theorem byUnion (st : Stays Γ b p t q r) (data : Order.Compose.Joint.Ordinals.Inputs Γ)
    (o : Order.Frame Γ b W.carrier W.order) (pairs : Order.pairLaw n ∈ Γ)
    (un : Unions Γ) (reg : Pf Γ (regularF b) 24)
    (hist : Pf Γ (history g b) 0) (qq : Pf Γ (stepF g b q q) 0)
    (tr : Pf Γ (stepF g b t r) 0) : Pf Γ (joint W q t) (2^232+185) := by
  refine openOne (q:=joint W q t) (e:=2^232+137) (makeSet pairs q t)
    (of_decide_eq_true rfl) (of_decide_eq_true rfl) ?_
  intro Ξ j h
  change Pf Ξ (joint (W.map Fin.succ) q.succ t.succ) _
  refine openOne (q:=joint (W.map Fin.succ) q.succ t.succ)
    (e:=2^232+89) ((un.map j).give 0)
    (of_decide_eq_true rfl) (of_decide_eq_true rfl) ?_
  intro Θ l a
  have f := Force.comp j l
  have rg := carry f reg
  have hs := carry f hist
  rw [renReg] at rg
  rw [renameHistory] at hs
  have v := stepCarry f qq
  have w := stepCarry f tr
  have k := data.map f
  have su := fullSupport (p:=1) (z:=0) k rg v w (carry l h) a
  exact atUnion (W:=W.map (Fin.succ ∘ Fin.succ)) (Stays.map st f) k.ground
    (o.map f) (f _ pairs) hs v w su

open Search.Reflection.Operation.Forward.Joint.Symmetry.Image (MeetImage leftRelation)

theorem atImage (law : Order.closed n Order.Change.law ∈ Γ) (reg : Pf Γ (regularF b) 24)
    (data : Order.Compose.Joint.Ordinals.Inputs Γ) (o : Order.Frame Γ b W.carrier W.order)
    (pairs : Order.pairLaw n ∈ Γ) (un : Unions Γ)
    (tr : Pf Γ (Force.edge W t r) 512)
    (vq : Pf Γ (Force.valid W q) 0) (st : Stays Γ b p t q r) :
    Pf Γ (joint W q t) (2^233+105) := by
  have a := leftRelation (w:=W) data.ground.equality o tr
  let A := HF.Formula.mem q W.carrier
  have k := (o.push A).diagonal q List.mem_cons_self
  have h : Pf Γ (GraphKit.Orders.relationF b q q) 5318 :=
    pad (k.inlineProof vq) (by decide)
  refine atComparisons (P:=joint W q t) law reg h a (of_decide_eq_true rfl) ?_
  intro m Δ f i g hg hq ht
  have z := carry i reg
  rw [renReg] at z
  change Pf Δ (joint (W.map f) (f q) (f t)) _
  exact pad (byUnion (W:=W.map f) (Stays.map st i) (data.map i) (o.map i)
    (i _ pairs) (un.map i) z hg hq ht) (by decide)

theorem meet (law : Order.closed n Order.Change.law ∈ Γ) (reg : Pf Γ (regularF b) 24)
    (data : Order.Compose.Joint.Ordinals.Inputs Γ) (o : Order.Frame Γ b W.carrier W.order)
    (pairs : Order.pairLaw n ∈ Γ) (un : Unions Γ)
    (tr : Pf Γ (Force.edge W t r) 512)
    (st : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ q, Pf Δ (entry (f F) (f p) q) 0 → Pf Δ (Force.valid (W.map f) q) 0 →
        Stays Δ (f b) (f p) (f t) q (f r)) : MeetImage Γ W F p t := by
  intro m Δ f i q l v
  have z := carry i reg
  rw [renReg] at z
  exact pad (atImage (W:=W.map f) (carryLaw i law) z (data.map i) (o.map i)
    (i _ pairs) (un.map i) (Force.carryEdge i tr) v (st i q l v)) (by decide)

end Q5Bounds.Frontend.SetProof.Greatest.Permutation.Mixed
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeMixedUnion
