import Hub.CodeSetFacts
import Hub.CodeSiteRankPairLive
import Hub.CodeSiteRankCollection
import Hub.ForcingJointCut
import Hub.CodeSiteRankUnionProjectionRow
import Hub.CodeSiteMeasureGraphBounds
import Hub.CodeInitialExclusionTablesScope
import Hub.ForcingSignedForward
import Hub.CodeSiteMeasureMovesRead
import Hub.ForcingMeasureSimplify
import Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureFirstEdge
import Hub.CodeSiteMeasureGraphTwice
import Hub.CodeSiteBuildRows
import Hub.CodeSiteRankChoiceSpec
import Hub.CodeSiteRankPowerEntry
import Hub.CodeSiteRankPairReverse
import Hub.CodeSiteRankPowerComparison
import Hub.CodeSitePureInduction
import Hub.CodeSitePositiveNumeric

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteRankCollectionListedNames
section




/-! # Names at a smaller regular stage

An old label is its own cut. Lift the diagonal on that label using
the final condition to witness the high history. The entire old
name set then witnesses cleanliness for the final carrier. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Collection
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename two)
open GraphKit (depth)
open Order.Compose (done Hit Goal ordOfReg memOfIn inOfMem)
open Force (Pf T named get pad ap carry comp)
open Decide
open Measure.Pinned (targetSite validAt)
open Prepared.Bearing.HeadSite (expanded)
open private Line.rename_and from Hub.ClassCost
open private NameChild.clean NameChild.family NameChild.carrier NameChild.certified
    NameChild.renFamily NameChild.renCarrier NameChild.atName NameChild.eligible
  from Hub.CodeFamilyCleanValue

variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {Ω : List (HF.Formula 1)} {α : Fin 19 → Fin n}
  {W L M S x y z : Fin n}

namespace Cross.Listed
open GraphKit.Orders (carrierF relationF cutF dep_cut dep_relation)
open Prepared.Bearing.HeadSite.PinBuild (readCarrier)
open Prepared.Bearing.HeadSite.Five (names namesMap)
open Greatest.Permutation.Mixed (carryLaw)
open private Line.rename_comp from Hub.ClassCost
open private Order.Compose.Joint.Ordinals.inCarrier
  from Hub.CodeSiteRankListing
open private Power.Recode.Common.diagonal
  from Hub.CodeSiteRankPairLive
open private Prepared.Bearing.HeadSite.Five.fixedLow
  from Hub.CodeSiteChooseFire
open private Union.opening from Hub.CodeSiteRankUnionProjectionRow
variable {θ C : Fin n}

structure Slice (Γ : List (HF.Formula n)) (α : Fin 19 → Fin n) (W M θ L C S : Fin n) : Prop where
  data : FamilySite.Data Γ (targetSite α) W θ L (α 11) M
  carrier : Pf Γ (Order.describes carrierF C θ) 0
  namesAt : Pf Γ (names S θ) 0
  zone : Power.Recode.Common.Region Γ (targetSite α) θ L (α 11) M
  law : Order.closed n Order.Change.law ∈ Γ

theorem Slice.map (h : Slice Γ α W M θ L C S) (i : Force.extend f Γ Δ) :
    Slice Δ (f ∘ α) (f W) (f M) (f θ) (f L) (f C) (f S) := by
  have a := carry i h.carrier
  have b := carry i h.namesAt
  rw [Order.describes,Line.rename_comp,SetArithmetic.two_map] at a
  rw [namesMap] at b
  exact ⟨h.data.map i,a,b,h.zone.map i,carryLaw i h.law⟩

private theorem fixedCut (a : Slice Γ α W M θ L C S) (lo : Pf Γ (.mem y C) 0) :
    Pf Γ (cutF y θ y) (2^104) := by
  have r := ap (readCarrier (s:=θ) (B:=C) (pad a.carrier (by decide)) y).1 lo
  exact pad (Prepared.Bearing.HeadSite.Five.fixedLow a.data.low.ground
    (pad (ordOfReg a.data.low.reg) (by decide))
    (pad (Hierarchy.FirstHead.inFirst (s:=θ) (x:=y) (y:=y) r) (by decide))) (by decide)

private theorem liftCarrier (a : Slice Γ α W M θ L C S) (lo : Pf Γ (.mem y C) 0)
    (vp : Pf Γ (.mem (α 13) (α 14)) 0) : Pf Γ (.mem y (α 14)) T := by
  have st := Power.Recode.Common.diagonal (r:=α 13) a.zone (pad vp (by decide))
  have i := Union.opening st
  have k := a.map i
  have r := pad (ap (readCarrier (s:=θ.succ) (B:=C.succ)
    (pad k.carrier (by decide)) y.succ).1 (carry i lo)) (show 155 ≤ 5318 by decide)
  have z := Power.Recode.Common.raiseAt (g:=0) (t:=(α 13).succ)
    k.zone.lo k.zone.hi k.zone.env k.zone.lt k.law st.opened r r r (fixedCut k (carry i lo))
  have q := ap (readCarrier (s:=(α 11).succ) (B:=(α 14).succ)
    (pad k.data.carrier (by decide)) y.succ).2 z
  exact pad (st.elim (p:=.mem y (α 14)) (done q) (of_decide_eq_true rfl)) (by decide)

private theorem labelUp (e : Force.extend α (expanded (target (site Ω))) Γ)
    (a : Slice Γ α W M θ L C S)
    (nx : Pf Γ (.mem x S) 0) (r : Pf Γ (entry x y z) 0) :
    Pf Γ (Live.label (α 14) z) (3*T+200) := by
  let P := doubleton 0 0 z.succ
  have i := Order.added P Γ
  have a' := a.map i
  have y₀ := Order.Compose.Joint.Ordinals.inCarrier
    (x:=x.succ) (u:=y.succ) (z:=z.succ) (y:=0) (a:=θ.succ) (S:=S.succ) (w:=C.succ)
    (pad a'.namesAt (by decide)) (pad a'.carrier (by decide)) (pad (carry i nx) (by decide))
    (pad (carry i r) (by decide)) (get List.mem_cons_self)
  let Q := HF.Formula.mem 0 C.succ
  let R := HF.Formula.mem (α 13).succ (α 14).succ
  have j := Force.addContext (P :: Γ.map (rename Fin.succ)) Q
  have k := Force.addContext (Q :: P :: Γ.map (rename Fin.succ)) R
  have t := liftCarrier (y:=0) (a'.map (comp j k))
    (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
  have v := (t.inlineProof (validAt (comp e (comp i j)))).inlineProof y₀
  exact v.impI.allI.enlarge (of_decide_eq_true rfl) (by unfold T; omega)

private theorem cleanUp (e : Force.extend α (expanded (target (site Ω))) Γ)
    (a : Slice Γ α W M θ L C S) :
    Pf Γ (NameChild.clean (α 14) S) (4*T) := by
  let P := HF.Formula.mem 0 S.succ
  let Δ := P :: Γ.map (rename Fin.succ)
  let Θ := Δ.map (rename Fin.succ)
  let Ξ := entry (2 : Fin (n+3)) 1 0 :: Θ.map (rename Fin.succ)
  have i := Order.added P Γ
  have j : Force.extend Fin.succ Δ Θ := fun _ h => List.mem_map_of_mem h
  have k : Force.extend Fin.succ Θ Ξ := fun _ h => .tail _ (List.mem_map_of_mem h)
  have f := comp i (comp j k)
  have m : Pf Ξ (.mem 2 S.succ.succ.succ) 0 :=
    carry (comp j k) (get (u:=P) List.mem_cons_self)
  have a' := a.map f
  have r : Pf Ξ (entry 2 1 0) 0 := get List.mem_cons_self
  have ch := NameChild.ofEntry (x:=2) (y:=1) (c:=0) a'.data.low.ground
    (ordOfReg a'.data.low.reg) a'.namesAt (pad m (by decide)) (pad r (by decide))
  have ok := labelUp (x:=2) (y:=1) (z:=0) (comp e f) a' m r
  have goal : Goal Γ (NameChild.clean (α 14) S) (3*T+240) :=
    ((done ch).leftRight (done ok)).imp.all.all.imp.all
  exact pad (goal (of_decide_eq_true rfl)) (by decide)

theorem inside (a : Slice Γ α W M θ L C S) (nx : Pf Γ (.mem x S) d) :
    Pf Γ (.mem x L) (max d T + 300) := by
  have h := (NameChild.atName a.namesAt x).left.ap nx
  exact pad (memOfIn a.data.low.layer.unif a.data.low.lev h.left.pf) (by unfold T; omega)

theorem live (e : Force.extend α (expanded (target (site Ω))) Γ)
    (a : Slice Γ α W M θ L C S) (nx : Pf Γ (.mem x S) T) :
    Pf Γ (named (targetSite α) x) (5*T) := by
  have h := (NameChild.atName a.data.names x).right
  have lo := CheckRank.memberIn a.data.low a.data.high a.data.rise (inside a nx)
  have cl := cleanUp e a
  have fam : Goal Γ (NameChild.family x (α 14)) (4*T+36) := by
    refine Goal.witness (P:=andF (.mem x.succ 0) (NameChild.clean (α 14).succ 0)) S ?_
    rw [Line.rename_and]
    exact (done nx).leftRight (done cl)
  have witness : Goal Γ (NameChild.certified x (α 11)) (4*T+72) := by
    refine Goal.witness (P:=andF (NameChild.carrier 0 (α 11).succ) (NameChild.family x.succ 0))
      (α 14) ?_
    rw [Line.rename_and,NameChild.renCarrier,NameChild.renFamily]
    exact (done a.data.carrier).leftRight fam
  have yes := ((done (inOfMem a.data.high.lev lo)).leftRight witness) h.assume.size
  exact pad (ap h.pf yes) (by decide)

end Cross.Listed

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Collection
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteRankCollectionListedNames

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteRankCollectionListedFormula
section



/-! # A definition of the listing absolute between closed boxes

The third variable is the empty condition. The forward implication
bounds any listed pair by the listing. The converse bounds the pair
by the two coordinates and closure under ordered pairing. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Collection
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename two)
open GraphKit (depth)
open Order.Compose (done Hit Goal ordOfReg memOfIn inOfMem)
open Force (Pf T named get pad ap carry comp)
open Decide
open Measure.Pinned (targetSite validAt)
open Prepared.Bearing.HeadSite (expanded)
open private Line.rename_and from Hub.ClassCost
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {Ω : List (HF.Formula 1)} {α : Fin 19 → Fin n}
  {W L M S x y z : Fin n}

namespace Cross.Listed
open SetArithmetic (three)
open Q5Bounds.Choice.Relativize (rel)
open Measure.Pinned.Signed (Reading)
open Measure.Pinned.Signed.Absolute (Box ordRead)
open private Measure.Pinned.Signed.Absolute.convertAt Measure.Pinned.Signed.Absolute.relBody
  from Hub.ForcingJointCut
open Order.Compose (iffF)
open private Union.opening from Hub.CodeSiteRankUnionProjectionRow

variable {B N U t : Fin n}

def labels (N z t : Fin n) :=
  ex (andF (.mem 0 N.succ) (VonNeumannArithmetic.ordered 0 z.succ t.succ))
def describes (U N z : Fin n) :=
  HF.Formula.all (iffF (.mem 0 U.succ) (labels N.succ z.succ 0))
def clause : HF.Formula 3 := describes 0 1 2

private theorem labelsRead (b : Box Γ B (14*T)) (mn : Pf Γ (.mem N B) (14*T))
    (mz : Pf Γ (.mem z B) (14*T)) (mt : Pf Γ (.mem t B) (14*T)) :
    Reading Γ (labels N z t) (rel (labels N z t) B id) 96 (15*T) := by
  let M := HF.Formula.mem 0 N.succ
  let P := VonNeumannArithmetic.ordered 0 z.succ t.succ
  let Q := rel P B.succ id
  unfold labels
  rw [Measure.Pinned.Signed.Absolute.relBody]
  refine (Measure.Pinned.Signed.Absolute.convertAt (Γ:=Γ) (A:=andF M P) (B:=andF M Q)
    (h:=14*T+500) B (of_decide_eq_true rfl) (of_decide_eq_true rfl) ?_ ?_).grow
    le_rfl (by decide)
  · intro Δ i a
    have k := b.map i
    have m : Pf Δ M 24 := a.left (of_decide_eq_true rfl)
    have o : Pf Δ P 24 := a.right (of_decide_eq_true rfl)
    have v := k.below (x:=N.succ) (y:=0) (carry i mn) (pad m (by decide))
    have r := ordRead (x:=0) (y:=z.succ) (z:=t.succ) (h:=14*T+30) (k.grow (by decide))
      v (pad (carry i mz) (by decide)) (pad (carry i mt) (by decide))
    exact ⟨pad v (by decide),pad (m.andI (ap r.read o) (of_decide_eq_true rfl)) (by decide)⟩
  · intro Δ i v a
    have m : Pf Δ M 24 := a.left (of_decide_eq_true rfl)
    have o : Pf Δ Q 24 := a.right (of_decide_eq_true rfl)
    have r := ordRead (x:=0) (y:=z.succ) (z:=t.succ) (b.map i)
      (pad v (by decide)) (carry i mz) (carry i mt)
    exact pad (m.andI (ap r.write o) (of_decide_eq_true rfl)) (by decide)

private theorem pairHere (b : Box Γ B (13*T)) (mn : Pf Γ (.mem N B) (13*T))
    (mz : Pf Γ (.mem z B) (13*T)) (u : Pf Γ (labels N z t) 0) :
    Pf Γ (.mem t B) (14*T) := by
  have h : Hit Γ (labels N z t) 0 := ⟨u,of_decide_eq_true rfl⟩
  have i := Union.opening h
  have k := b.map i
  have l := k.below (x:=N.succ) (y:=0) (carry i mn) (pad h.opened.left.pf (by decide))
  have p := (k.grow (d:=13*T+30) (by decide)).pair (x:=0) (y:=z.succ) (z:=t.succ)
    l (pad (carry i mz) (by decide)) h.opened.right.pf
  exact pad (h.elim (p:=.mem t B) (done p) (of_decide_eq_true rfl)) (by decide)

private def viewed (B U N z : Fin n) :=
  HF.Formula.all (.imp (.mem 0 B.succ) (iffF (.mem 0 U.succ)
    (rel (labels N.succ z.succ 0) B.succ id)))

private theorem writeAt (b : Box Γ B (13*T)) (mu : Pf Γ (.mem U B) (13*T))
    (mn : Pf Γ (.mem N B) (13*T)) (mz : Pf Γ (.mem z B) (13*T))
    (h : Hit Γ ((HF.Formula.mem t B).imp
      (iffF (.mem t U) (rel (labels N z t) B id))) 2) :
    Goal Γ (iffF (.mem t U) (labels N z t)) (16*T) := by
  let P := HF.Formula.mem t U
  let Q := labels N z t
  have w := b.grow (d:=14*T) (by decide)
  have r (v : HF.Formula n) (m : Pf (v :: Γ) (.mem t B) (14*T)) :=
    labelsRead (N:=N) (z:=z) (t:=t) (w.push v)
      (pad (Order.extra v mn) (by decide)) (pad (Order.extra v mz) (by decide)) m
  have l : Pf (P :: Γ) P 0 := get List.mem_cons_self
  have k := (b.push P).below (x:=U) (y:=t) (Order.extra P mu) (pad l (by decide))
  have p := ap (r P (pad k (by decide))).write (((h.under P).ap k).left.ap l).pf
  have g : Pf (Q :: Γ) Q 0 := get List.mem_cons_self
  have v := pairHere (N:=N) (z:=z) (t:=t) (b.push Q)
    (Order.extra Q mn) (Order.extra Q mz) g
  have q := ((h.under Q).ap v).right.ap (ap (r Q v).read g)
  exact ((done p).imp.leftRight (done q.pf).imp).raise (by decide)

set_option maxHeartbeats 800000 in
theorem absolute (b : Box Γ B (13*T)) (mu : Pf Γ (.mem U B) (13*T))
    (mn : Pf Γ (.mem N B) (13*T)) (mz : Pf Γ (.mem z B) (13*T)) :
    Reading Γ (describes U N z) (rel clause B (three U N z)) 120 (17*T) := by
  let P := describes U N z
  let Q := viewed B U N z
  change Reading Γ P Q 120 (17*T)
  have p0 : depth P ≤ 120 := of_decide_eq_true rfl
  have q0 : depth Q ≤ 120 := (Measure.relDepth clause B (three U N z)).trans (by decide)
  refine ⟨p0,q0,?_,?_⟩
  · let G := HF.Formula.mem 0 B.succ
    have i : Force.extend Fin.succ Γ (G :: (P :: Γ).map (rename Fin.succ)) :=
      fun _ m => .tail _ (.tail _ (List.mem_map_of_mem m))
    have k : Hit (P :: Γ) P 0 := ⟨get List.mem_cons_self,p0.trans (by decide)⟩
    have h := k.fresh.under G
    have r := labelsRead (N:=N.succ) (z:=z.succ) (t:=0)
      ((b.map i).grow (by decide)) (pad (carry i mn) (by decide)) (pad (carry i mz) (by decide))
      (get List.mem_cons_self)
    have l := ap (Order.extra _ r.read) h.left.start.pf
    let R := rel (labels N.succ z.succ 0) B.succ id
    have v := ap (Order.extra R h.right.pf)
      (ap (Order.extra R r.write) (get (d:=0) List.mem_cons_self))
    have out : Goal Γ (P.imp Q) (17*T) :=
      (((done l).imp.leftRight (done v).imp).imp.all.imp).raise (by decide)
    exact out (by rw [depth]; omega)
  · have i : Force.extend Fin.succ Γ ((Q :: Γ).map (rename Fin.succ)) :=
      fun _ m => .tail _ (List.mem_map_of_mem m)
    have k : Hit (Q :: Γ) Q 0 := ⟨get List.mem_cons_self,q0.trans (by decide)⟩
    have r := writeAt (U:=U.succ) (N:=N.succ) (z:=z.succ) (t:=0) (b.map i)
      (carry i mu) (carry i mn) (carry i mz) k.fresh
    have out : Goal Γ (Q.imp P) (17*T) := r.all.imp.raise (by decide)
    exact out (by rw [depth]; omega)

end Cross.Listed
end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Collection
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteRankCollectionListedFormula

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteRankCollectionListedSlices
section



/-! Obtain the early name sets and apply the binary registry to them. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Collection
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename two)
open GraphKit (depth)
open Order.Compose (done Hit Goal ordOfReg memOfIn inOfMem)
open Force (Pf T named get pad ap carry comp)
open Decide
open Measure.Pinned (targetSite validAt)
open Prepared.Bearing.HeadSite (expanded)
open private Line.rename_and from Hub.ClassCost
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {Ω : List (HF.Formula 1)} {α : Fin 19 → Fin n}
  {W L M S x y z : Fin n}

namespace Cross.Listed
open GraphKit.Orders (carrierF)
open GraphKit (depth_rename)
open Hierarchy.FirstHead (hierarchyLaw table carrierExists)
open Order.Compose.Joint.Ordinals (headClosed)
open Prepared.Bearing.HeadSite (graphSlots)
open Prepared.Bearing.HeadSite.Five (names namesSize namesMap domainLaw nameDomain keptInitial)
open private Line.rename_comp Line.rename_ex from Hub.ClassCost
open private Prepared.Bearing.HeadSite.Five.Arrows Prepared.Bearing.HeadSite.Five.arrows
    Prepared.Bearing.HeadSite.Five.fixes
    Prepared.Bearing.HeadSite.Five.Arrows.fixed
  from Hub.CodeSiteChooseFire
variable {θ C D N A U : Fin n}

private theorem withCarrier (e : Force.extend α (expanded (target (site Ω))) Γ)
    (h : Payment Ω) (a : CheckRank.Frame Γ θ L)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ C, Pf Δ (Order.describes carrierF C (f θ)) 0 → Pf Δ .bot d) :
    Pf Γ .bot (d+2^114) := by
  let P := Q5Bounds.Theory.ordinalFormula θ
  let Q := Order.Compose.level θ L
  let Ξ := Q :: P :: Γ
  have j : Force.extend id Γ Ξ :=
    Atoms.EqLogic.keep fun _ m => .tail _ (.tail _ m)
  have g := comp e j
  have k := (headClosed (setupTheory (earlyTheory Ω))).map g
  have ind : Order.closed n hierarchyLaw ∈ Ξ := k _ (orderInputs _).levels
  have pay : Order.closed n (PathSeparate.sepF carrierF) ∈ Ξ :=
    paidAt g h Paid.carrier (.tail _ (.tail _ List.mem_cons_self))
  have c := carrierExists (s:=θ) (L:=L) ind pay (get (.tail _ List.mem_cons_self))
    (get List.mem_cons_self)
  have t := (c.inlineProof (Order.extra P a.lev)).inlineProof (ordOfReg a.reg)
  have ids : Fin.cases (0 : Fin (n+1)) (Fin.succ ∘ (fun _ : Fin 1 => θ)) = two 0 θ.succ :=
    funext (Fin.cases rfl (Fin.cases rfl fun i => i.elim0))
  rw [table,Line.rename_ex,ids] at t
  let E := Order.describes carrierF 0 θ.succ
  have r := go (Order.added E Γ) 0 (get List.mem_cons_self)
  have b : depth E ≤ 430 := (depth_rename ..).le.trans
    (GraphKit.Orders.dep_set _ ((GraphKit.Orders.dep_relation 1 0 0).trans (by decide)))
  have z : price (ex E) + 64 ≤ Force.K := by
    rw [price,GraphKit.depth_ex]
    unfold Force.K
    omega
  exact pad (t.exE (q:=.bot) r z (of_decide_eq_true rfl)) (by omega)

theorem withSlice (e : Force.extend α (expanded (target (site Ω))) Γ)
    (h : Payment Ω) (a : FamilySite.Data Γ (targetSite α) W θ L (α 11) M)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ C N, Slice Δ (f ∘ α) (f W) (f M) (f θ) (f L) C N → Pf Δ .bot d) :
    Pf Γ .bot (d+T) := by
  let Λ := earlyTheory Ω
  have k := (headClosed (setupTheory Λ)).map e
  have paid : closedAtInput domainLaw ∈ site Ω := retained List.mem_cons_self
  have law : Order.closed n domainLaw ∈ Γ := k _ (setupKept (keptInitial paid))
  have l : Hit Γ (ex (Order.Compose.level θ.succ 0)) 1024 :=
    ⟨pad a.low.layer.existsLevel.pf (by decide),a.low.layer.existsLevel.size⟩
  have s := nameDomain a.low.ground (pad (ordOfReg a.low.reg) (by decide)) l law
  let P := names 0 θ.succ
  let Ξ := P :: Γ.map (rename Fin.succ)
  have i := Order.added P Γ
  have t : Pf Ξ .bot (d+2^114+2048) := by
    refine Union.withOrder (d:=d+2^114) (comp e i) (a.low.ground.equality.map i) ?_
    intro Δ j _ O
    have w := comp i j
    refine withCarrier (d:=d) (comp e w) h (a.low.map w) ?_
    intro m Θ f r C c
    have p := comp w r
    have u := a.map p
    obtain ⟨Z,q⟩ := Power.Recode.Common.registered (comp e p) u.low u.high (O.map r) u.rise
    have old : Pf Ξ P 0 := get List.mem_cons_self
    have v := carry (comp j r) old
    rw [show P = names 0 θ.succ by rfl,namesMap] at v
    exact go p C (f 0) ⟨u,c,v,Z,q⟩
  have b : price (ex P)+64 ≤ Force.K := by
    have small : depth P ≤ 460 := namesSize ..
    rw [price,GraphKit.depth_ex]
    unfold Force.K
    omega
  exact pad (s.exE (q:=.bot) t b (of_decide_eq_true rfl)) (by unfold T;omega)

theorem namesMove {θ : Fin n} (e : Force.extend α (expanded (target (site Ω))) Γ)
    (r : Pf Γ (entry (α 5) (α 6) θ) 192)
    (a : Pf Γ (names N (α 6)) 0) (b : Pf Γ (names S θ) 0) :
    Pf Γ (entry (α 5) N S) (T+587) := by
  exact ((Measure.Pinned.registryAt _).map e).maps ((Measure.Pinned.equalityAt (earlyTheory Ω)).map e)
    Measure.Pinned.namesDef (h:=T) (by decide) (pad r (by decide))
    (pad a (by decide)) (pad b (by decide))

theorem zeroMove (e : Force.extend α (expanded (target (site Ω))) Γ)
    (k : CheckRank.Frame Γ (α 6) (α 12)) (emptyZ : Pf Γ (empty z) 0) :
    Pf Γ (entry (α 5) z z) T := by
  have h := carry e (Prepared.Bearing.HeadSite.full _)
  rw [Line.rename_comp] at h
  let P := rename (α ∘ graphSlots) Prepared.Bearing.matrix
  have a := Prepared.Bearing.HeadSite.Five.arrows (j:=α ∘ graphSlots)
    (get (Γ:=P :: Γ) List.mem_cons_self)
  have r : Pf Γ (Prepared.Bearing.HeadSite.Five.fixes (α 5) (α 12)) (24+512) :=
    (Prepared.Bearing.HeadSite.Five.Arrows.fixed a).inlineProof h
  have t := Hit.mk r (show depth (Prepared.Bearing.HeadSite.Five.fixes (α 5) (α 12)) ≤ 430
    from of_decide_eq_true rfl)
  exact pad ((t.atSlot z).ap (k.emptyMember (pad emptyZ (by decide)))).pf (by decide)

end Cross.Listed
end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Collection
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteRankCollectionListedSlices

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteRankCollectionListedActual
section



/-! # Exact description of each critical listing by its stage name set -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Collection
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename)
open GraphKit (depth)
open Order.Compose (done Hit Goal)
open Force (Pf T named get pad ap carry comp)
open Decide
open Measure.Pinned (targetSite)
open Prepared.Bearing.HeadSite (expanded)
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {Ω : List (HF.Formula 1)} {α : Fin 19 → Fin n}
  {W L M S x y z : Fin n}

namespace Cross.Listed
open SetArithmetic (three)
open Order.Compose (iffF)
open CheckSeparation (takeTest takeBound tagged carryDescription)
open Greatest.Permutation.Diagonal (components)
open private Union.opening from Hub.CodeSiteRankUnionProjectionRow
variable {C θ N U t J : Fin n}
local notation "opair" => VonNeumannArithmetic.ordered

theorem numbersAt (e : Force.extend α (expanded (target (site Ω))) Γ) : GroundNaturals Γ :=
  (setupGround (earlyTheory Ω)).map (comp (Select.headExtension (setupTheory (earlyTheory Ω))) e)

private theorem normalize (k : GroundNaturals Γ) (hz : Pf Γ (empty z) 0)
    (h : Pf Γ (Graph.tag x t) 24) : Pf Γ (opair x z t) 800 := by
  have a : Hit Γ (Graph.tag x t) 24 := ⟨h,of_decide_eq_true rfl⟩
  have i := Union.opening a
  have E := k.map i
  have e := E.sameZero (a:=0) (b:=z.succ) a.opened.left.pf (pad (carry i hz) (by decide))
  have j : ∀ r, Pf _ (.eq (three x.succ 0 t.succ r) (three x.succ z.succ t.succ r)) 340 :=
    Fin.cases (pad (E.eq.refl x.succ) (by decide))
      (Fin.cases e (Fin.cases (pad (E.eq.refl t.succ) (by decide)) (fun r => r.elim0)))
  have q := E.eq.substitute (opair (0 : Fin 3) 1 2) (of_decide_eq_true rfl)
    (three x.succ 0 t.succ) (three x.succ z.succ t.succ) j
  rw [Graph.orderedEq,Graph.orderedEq] at q
  have w := ap q a.opened.right.pf
  exact pad (a.elim (p:=opair x z t) (done w) (of_decide_eq_true rfl)) (by decide)

private theorem toLabels (k : GroundNaturals Γ) (hz : Pf Γ (empty z) 0)
    (a : Slice Γ α W M θ L C N) (law : Pf Γ (Law (targetSite α) L U) 0)
    (m : Pf Γ (.mem t U) 0) : Pf Γ (labels N z t) T := by
  have r : Pf Γ (tagged (α 16) t) 51 := takeTest law m
  have p : Hit Γ (tagged (α 16) t) 51 := ⟨r,of_decide_eq_true rfl⟩
  have i := Union.opening p
  have o := normalize (x:=0) (t:=t.succ) (z:=z.succ) (k.map i) (carry i hz) p.opened.right.pf
  have v := (components (a.data.low.map i) (carry i (takeBound law m)) o).1
  have old : Inside _ (targetSite (Fin.succ ∘ α)) L.succ 0 (2^110) :=
    ⟨pad v (by decide),pad p.opened.left.pf (by decide)⟩
  have b := a.map i
  have x := Early.restrictName b.data b.carrier b.namesAt old
  refine pad (p.elim (p:=labels N z t) (e:=2^116) ?_ (of_decide_eq_true rfl)) (by decide)
  exact (Goal.witness (P:=andF (.mem 0 N.succ.succ) (opair 0 z.succ.succ t.succ.succ))
    0 ((done x).leftRight (done o))).raise (by decide)

private theorem fromName (e : Force.extend α (expanded (target (site Ω))) Γ)
    (a : Slice Γ α W M θ L C N) (law : Pf Γ (Law (targetSite α) L U) 0)
    (m : Pf Γ (.mem x N) 24) : Pf Γ (Graph.contributes x U) (7*T) := by
  let P := HF.Formula.mem x L
  let Q := named (targetSite α) x
  have i := Force.addContext Γ P
  have j := Force.addContext (P :: Γ) Q
  have r := comp i j
  have v := Listing.contributes (U:=U) (y:=x) (a.data.map r) (carryDescription r law)
    (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
  have l := Listed.inside a m
  have q := Listed.live e a (pad m (by decide))
  exact pad ((v.inlineProof (Order.extra P q)).inlineProof l) (by decide)

private theorem fromLabels (e : Force.extend α (expanded (target (site Ω))) Γ)
    (hz : Pf Γ (empty z) 0) (a : Slice Γ α W M θ L C N)
    (law : Pf Γ (Law (targetSite α) L U) 0)
    (m : Pf Γ (labels N z t) 0) : Pf Γ (.mem t U) (8*T) := by
  have p : Hit Γ (labels N z t) 0 := ⟨m,of_decide_eq_true rfl⟩
  have i := Union.opening p
  have h := fromName (U:=U.succ) (x:=0) (comp e i) (a.map i)
    (carryDescription i law) p.opened.left.pf
  have k := Hit.mk h (show depth (Graph.contributes 0 U.succ) ≤ 430 from of_decide_eq_true rfl)
  have r := Graph.tagIntro (c:=z.succ) (y:=0) (t:=t.succ) (carry i hz) p.opened.right.pf
  have q := (k.atSlot t.succ).ap r
  exact pad (p.elim (p:=.mem t U) (done q.pf) (of_decide_eq_true rfl)) (by decide)

theorem described (e : Force.extend α (expanded (target (site Ω))) Γ)
    (hz : Pf Γ (empty z) 0) (a : Slice Γ α W M θ L C N)
    (law : Pf Γ (Law (targetSite α) L U) 0) : Pf Γ (describes U N z) (9*T) := by
  have i := Order.added (HF.Formula.mem 0 U.succ) Γ
  have j := Order.added (labels N.succ z.succ 0) Γ
  have p := toLabels (U:=U.succ) (z:=z.succ) (t:=0) ((numbersAt e).map i)
    (carry i hz) (a.map i) (carryDescription i law) (get List.mem_cons_self)
  have q := fromLabels (U:=U.succ) (z:=z.succ) (t:=0) (comp e j)
    (carry j hz) (a.map j) (carryDescription j law) (get List.mem_cons_self)
  have out : Goal Γ (describes U N z) (9*T) :=
    ((done p).imp.leftRight (done q).imp).all.raise (by decide)
  exact out (of_decide_eq_true rfl)

theorem identical (k : GroundNaturals Γ) (l : Pf Γ (describes J N z) (18*T))
    (r : Pf Γ (describes U N z) (18*T)) : Pf Γ (.eq J U) (19*T) := by
  have u := (Hit.mk l (show depth (describes J N z) ≤ 430 from of_decide_eq_true rfl)).fresh
  have v := (Hit.mk r (show depth (describes U N z) ≤ 430 from of_decide_eq_true rfl)).fresh
  have p := ap (Order.extra _ v.right.pf) u.left.start.pf
  have q := ap (Order.extra _ u.right.pf) v.left.start.pf
  have out : Goal Γ (.all (iffF (.mem 0 J.succ) (.mem 0 U.succ))) (18*T+80) :=
    ((done p).imp.leftRight (done q).imp).all.raise (by decide)
  have ext := CheckUnique.extAt (get (d:=0) k.ext) J U
  exact pad (ap ext (out (of_decide_eq_true rfl))) (by decide)

end Cross.Listed
end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Collection
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteRankCollectionListedActual

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteRankCollectionListedTransfer
section




/-! # Compare the two listings by moving their defining formula -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Collection
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename)
open GraphKit (depth)
open Order.Compose (done Hit Goal)
open Force (Pf T named get pad ap carry comp)
open Decide
open Measure.Pinned (targetSite)
open Prepared.Bearing.HeadSite (expanded)
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {Ω : List (HF.Formula 1)} {α : Fin 19 → Fin n}
  {W L M S x y z : Fin n}

namespace Cross.Listed
open SetArithmetic (three)
open Q5Bounds.Choice.Relativize (rel)
open Q5Bounds.DoughertyJech.Embeddings.Relations (subF)
open Measure.Pinned.Signed (Scope Reading)
open private Family.tagSubset from Hub.CodeFamilyCleanValue
open private GroundNaturals.emptyIncl from Hub.CodeDecideChecks
variable {A C D N R U V H B F J θ : Fin n}

def Subsets (Γ : List (HF.Formula n)) (A B : Fin n) : Prop :=
  ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ X, Pf Δ (subF (f A) X) 96 → Pf Δ (.mem X (f B)) (10*T)

private theorem below (a : Domain Γ α W M A S) (k : CheckRank.Frame Γ (α 6) (α 12))
    (s : Subsets Γ A B) (h : Pf Γ (subF (α 12) x) (T+400)) :
    Pf Γ (.mem x B) (12*T) := by
  let P := HF.Formula.mem 0 x.succ
  have i := Order.added P Γ
  have r : Hit Γ (Order.Compose.sub x (α 12)) (T+400) := ⟨h,of_decide_eq_true rfl⟩
  have low : Pf (P :: Γ.map (rename Fin.succ)) (.mem 0 (α 12).succ) (T+400+2+1) :=
    ((r.fresh.under P).ap (get (d:=0) List.mem_cons_self)).pf
  have l := CheckRank.memberIn (k.map i) (a.data.low.map i) (carry i a.rise) low
  let Q := subF A x
  have q : Pf Γ Q (T+2000) := pad ((done l).imp.all (of_decide_eq_true rfl)) (by decide)
  have j := Force.addContext Γ Q
  exact pad ((s j x (get List.mem_cons_self)).inlineProof q) (by decide)

private theorem source (a : Domain Γ α W M A S) (s : Subsets Γ A B)
    (k : Slice Γ α W M (α 6) (α 12) C N) (u : Universe Γ α U W M)
    (hz : Pf Γ (empty z) 0) :
    ∀ i, Pf Γ (.mem (three U N z i) B) (12*T) := by
  have sub : Pf Γ (subF (α 12) N) (T+400) := by
    have i := Order.added (HF.Formula.mem 0 N.succ) Γ
    have h := Listed.inside (x:=0) (d:=0) (k.map i) (get List.mem_cons_self)
    exact pad ((done h).imp.all (of_decide_eq_true rfl)) (by decide)
  have emptySub : Pf Γ (subF (α 12) z) (T+400) := by
    have h := GroundNaturals.emptyIncl (a:=z.succ) (pad (hz.subst Fin.succ) (by decide))
      (α 12).succ 0
    exact pad ((done h).all (of_decide_eq_true rfl)) (by decide)
  exact Fin.cases (below (x:=U) a k.data.low s (pad (Family.tagSubset u.law) (by decide)))
    (Fin.cases (below (x:=N) a k.data.low s sub) (Fin.cases
      (below (x:=z) a k.data.low s emptySub) (fun i => i.elim0)))

abbrev Reads : Prop :=
  ∀ {n} {Γ : List (HF.Formula n)} {e H B F : Fin n}, Scope Γ e H B F (12*T) →
    ∀ (σ τ : Fin 3 → Fin n), (∀ i, Pf Γ (.mem (σ i) B) (12*T)) →
    (∀ i, Pf Γ (entry e (σ i) (τ i)) (12*T)) →
    Reading Γ (rel clause B σ) (rel clause F τ) 2200 (12*T+T)

theorem identify (read : Reads) (e : Force.extend α (expanded (target (site Ω))) Γ)
    (a : Domain Γ α W M A S) (u : Universe Γ α U W M) (v : MiddleAt Γ α L V W M θ)
    (k : Slice Γ α W M (α 6) (α 12) C N) (l : Slice Γ α W M θ L D R)
    (hz : Pf Γ (empty z) 0) (im : Pf Γ (entry (α 5) U J) 0)
    (w : Scope Γ (α 5) H B F (10*T)) (s : Subsets Γ A B) :
    Pf Γ (entry (α 5) U V) (20*T) := by
  have links : ∀ i, Pf Γ (entry (α 5) (three U N z i) (three J R z i)) (12*T) :=
    Fin.cases (pad im (by decide)) (Fin.cases (pad (namesMove e v.arrow k.namesAt l.namesAt) (by decide))
      (Fin.cases (pad (zeroMove e k.data.low hz) (by decide)) (fun i => i.elim0)))
  have lo := source a s k u hz
  have b := w.grow (d:=12*T) (by decide)
  have hi (i : Fin 3) : Pf Γ (.mem (three J R z i) F) (13*T) :=
    pad (b.tags.graph.member (links i) b.linked (lo i)) (by decide)
  have left := absolute (U:=U) (N:=N) (z:=z) (b.left.grow (by decide))
    (pad (lo 0) (by decide)) (pad (lo 1) (by decide)) (pad (lo 2) (by decide))
  have right := absolute (U:=J) (N:=R) (z:=z) (b.right.grow (by decide)) (hi 0) (hi 1) (hi 2)
  have move := read b (three U N z) (three J R z) lo links
  have start := described (U:=U) e hz k u.law
  have stop := described (U:=V) e hz l v.un.law
  have h := ap right.write (ap move.read (ap left.read start))
  have g := numbersAt e
  have eq := identical (J:=J) (U:=V) (N:=R) (z:=z) g (pad h (by decide)) (pad stop (by decide))
  have E := (Measure.Pinned.equalityAt (earlyTheory Ω)).map e
  exact pad (E.rewriteEntry (h:=19*T) (pad (g.eq.refl U) (by decide))
    (pad eq (by decide)) im) (by decide)

/-! # The critical listing is carried to the middle listing

The old domain supplies the image of the first listing. The two
smaller name sets come from their own regular levels. Their graph
link and the fixed empty condition identify the image uniquely. -/
private theorem refute (read : Reads) (boxes : WithScope Ω)
    (e : Force.extend α (expanded (target (site Ω))) Γ)
    (a : Domain Γ α W M A S) (u : Universe Γ α U W M) (v : MiddleAt Γ α L V W M θ)
    (k : Slice Γ α W M (α 6) (α 12) C N) (l : Slice Γ α W M θ L D R)
    (hz : Pf Γ (empty z) 0) (im : Pf Γ (entry (α 5) U J) 0)
    (bad : Pf Γ (Force.N (entry (α 5) U V)) 0) : Pf Γ .bot (24*T) := by
  refine pad (boxes e a (d:=21*T) ?_) (by decide)
  intro m Δ f i H B F w s _
  have move := identify (J:=f J) (z:=f z) read (comp e i) (a.map i) (u.map i)
    (v.map i) (k.map i) (l.map i) (carry i hz) (carry i im) w s
  have no : Pf Δ (Force.N (entry (f (α 5)) (f U) (f V))) 0 := carry i bad
  exact pad (ap no move) (by decide)

private theorem atBoth (read : Reads) (boxes : WithScope Ω)
    (e : Force.extend α (expanded (target (site Ω))) Γ)
    (a : Domain Γ α W M A S) (u : Universe Γ α U W M) (v : MiddleAt Γ α L V W M θ)
    (k : Slice Γ α W M (α 6) (α 12) C N) (l : Slice Γ α W M θ L D R)
    (im : Pf Γ (entry (α 5) U J) 0)
    (bad : Pf Γ (Force.N (entry (α 5) U V)) 0) : Pf Γ .bot (25*T) := by
  have r := NumberCases.obtainZero (numbersAt e).seed
  have i := Order.added (empty 0) Γ
  have t := refute (J:=J.succ) (z:=0) read boxes (comp e i) (a.map i) (u.map i)
    (v.map i) (k.map i) (l.map i) (get List.mem_cons_self) (carry i im) (carry i bad)
  exact pad (r.exE (q:=.bot) t (of_decide_eq_true rfl) (of_decide_eq_true rfl)) (by decide)

private theorem atImage (paid : Payment Ω) (read : Reads) (boxes : WithScope Ω)
    (e : Force.extend α (expanded (target (site Ω))) Γ)
    (a : Domain Γ α W M A S) (u : Universe Γ α U W M) (v : MiddleAt Γ α L V W M θ)
    (im : Pf Γ (entry (α 5) U J) 0)
    (bad : Pf Γ (Force.N (entry (α 5) U V)) 0) : Pf Γ .bot (27*T) := by
  refine pad (withSlice (θ:=α 6) (L:=α 12) (d:=26*T) e paid u.data ?_) (by decide)
  intro m Δ f i C N k
  refine pad (withSlice (θ:=f θ) (L:=f L) (d:=25*T) (comp e i) paid (v.map i).un.data ?_) (by decide)
  intro r Ξ g j D R l
  have p := comp i j
  exact atBoth (J:=g (f J)) read boxes (comp e p) (a.map p) (u.map p)
    (v.map p) (k.map j) l (carry p im) (carry p bad)

private theorem contradiction (paid : Payment Ω) (read : Reads) (boxes : WithScope Ω)
    (e : Force.extend α (expanded (target (site Ω))) Γ)
    (a : Domain Γ α W M A S) (u : Universe Γ α U W M) (v : MiddleAt Γ α L V W M θ)
    (bad : Pf Γ (Force.N (entry (α 5) U V)) 0) : Pf Γ .bot (35*T) := by
  have low : Inside Γ (targetSite α) A U T :=
    ⟨pad (CheckRank.subsetIn u.data.low a.data.low a.rise (Family.tagSubset u.law)) (by decide),
      pad u.name (by decide)⟩
  refine pad (a.withImage (d:=27*T) e low ?_) (by decide)
  intro m Δ f i J _ im _
  exact atImage (J:=J) paid read boxes (comp e i) (a.map i) (u.map i)
    (v.map i) im (carry i bad)

theorem result (paid : Payment Ω) (read : Reads) (boxes : WithScope Ω)
    (e : Force.extend α (expanded (target (site Ω))) Γ)
    (a : Domain Γ α W M A S) (u : Universe Γ α U W M) (v : Middle Γ α L V W M) :
    Pf Γ (entry (α 5) U V) (60*T) := by
  have i := Force.addContext Γ (Force.N (entry (α 5) U V))
  obtain ⟨θ,v⟩ := v
  have h := contradiction paid read boxes (comp e i) (a.map i) (u.map i) (v.map i)
    (get List.mem_cons_self)
  exact h.impI.classical.enlarge (of_decide_eq_true rfl) (by decide)

end Cross.Listed
end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Collection
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteRankCollectionListedTransfer

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteRankCollectionListed
section



/-! The listing field of the Collection comparison at the funded size. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Collection.Cross
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open Force (Pf T)
open Prepared.Bearing.HeadSite (expanded)
variable {Ω : List (HF.Formula 1)}

theorem listedFrom (run : Measure.Pinned.Signed.Calc.PointTransfer) (paid : Payment Ω)
    (boxes : WithScope Ω) {n} {Γ : List (HF.Formula n)} {α : Fin 19 → Fin n}
    (e : Force.extend α (expanded (target (site Ω))) Γ)
    {W M A S} (a : Domain Γ α W M A S) {U} (u : Universe Γ α U W M)
    {L V} (v : Middle Γ α L V W M) : Pf Γ (entry (α 5) U V) (60*T) := by
  refine Listed.result paid ?_ boxes e a u v
  intro m Δ q H B F b σ τ lo links
  exact b.readingFrom run Listed.clause 0 (by decide) (by decide) lo links

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Collection.Cross
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteRankCollectionListed

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureMovesAssemble
section







/-! # One signed computation for Collection and the cardinal test

The same pair of linked ranks serves the forward image calculation in
both deductions. The descent of the bijection test is independent of
the choice of ranks. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Collection.Cross
open Q5Bounds.Q5.Lower LaverWA0 CodeInduction CodeInduction.ForcedFinish
open Force (T pad carry comp)
open Measure.Pinned.Signed.Calc (PointTransfer)
open private Line.rename_comp from Hub.ClassCost

variable {Ω : List (HF.Formula 1)}

theorem WithScope.rooms (h : WithScope Ω) (paid : Payment Ω) : ReadyRooms Ω := by
  intro n Γ α e W M L S a D desc d go
  refine pad (h e a (d:=max d (11*T)+T) ?_) (by unfold T; omega)
  intro m Δ f i H U V s lift _
  have dt := carry i desc
  rw [Order.describes,Line.rename_comp,SetArithmetic.two_map] at dt
  refine withRooms (d:=d) (D:=f D) (comp e i) paid (a.map i) dt s (fun j => lift j) ?_
  intro k Θ g j X Y Z W₁ first second hc hd hs hx hy lc ld ls lx ly
  exact go (comp i j) (g H) (g U) (g V) X Y Z W₁ (s.map j) first second
    hc hd hs hx hy lc ld ls lx ly

theorem runOfPoints (r : PointTransfer) : Run := by
  intro n Γ H U V e s E F X Y Z W p q σ τ a sa live links
  exact (s.grow (show 10*T ≤ 12*T by decide)).computeFrom r E F X Y Z W p q σ τ a sa live links

theorem WithScope.images (h : WithScope Ω) (paid : Payment Ω) (r : PointTransfer) : Images Ω := by
  intro n Γ α e W M A S a D desc σ τ u kind live link
  exact Run.images (runOfPoints r) (h.rooms paid) e a desc σ τ u kind live link

theorem WithScope.signed (h : WithScope Ω) (paid : Payment Ω) (run : PointTransfer) : SignedAction Ω := by
  intro n Γ α e W M A S a D desc σ τ u kind live link
  exact Images.collection (h.images paid run) e a desc σ τ u kind live link

theorem graphAction (run : PointTransfer) (paid : Payment Ω) (h : WithScope Ω) : Action Ω := by
  refine (graphComparison paid (h.signed paid run) ?_).action paid
  intro n Γ α e W M A S a U u L V v
  exact listedFrom run paid h e a u v

theorem graphBijection (run : PointTransfer) (paid : Payment Ω) (h : WithScope Ω) :
    Checked.Card.Bijection Ω := by
  intro n Γ α e W M A S a p R x J k l vp pin r s t j fx nk ck nl cl yes
  exact Images.bijection (h.images paid run) paid h.boxes (downBij paid)
    e a vp pin r s t j fx nk ck nl cl yes

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Collection.Cross
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureMovesAssemble

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureCardPure
section



/-! # Excluding a bijection to the critical ordinal

The new graph must attain κ. At that input it agrees with the original
graph, which only takes values strictly below κ.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Checked.Card
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open Q5Bounds.Theory (ordinalFormula)
open CodeInduction
open Superhuge (bijective mapOn)
open SetArithmetic (rename)
open Measure (Pr ap pad move take specialize)
open Measure.Seed.Support.Pick.Comparison (Logic)
open GraphKit (depth depth_rename depth_and depth_ex)
open Measure.Seed (entDepth ordDepth)

local macro "card_cost" : tactic =>
  `(tactic| (simp only [price, Measure.R, moves, unchanged, lifted, bijective, mapOn,
    functional, ordinalFormula, Q5Bounds.Theory.transitiveFormula,
    entDepth, ordDepth, depth_rename, depth_ex, depth_and, depth] <;> decide +kernel))
variable {n m : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {a g k l G i y : Fin n}

private structure Claim (Γ : List (HF.Formula n)) (a g k l : Fin n) : Prop where
  logic : Logic Γ
  avoid : Pr Γ (.imp (.mem k k) .bot) 310
  ord : Pr Γ (ordinalFormula k) 0
  edge : Pr Γ (.mem k l) 0
  small : Pr Γ (.mem a k) 0
  old : Pr Γ (bijective g a k) 0

private theorem Claim.map (h : Claim Γ a g k l) (e : Force.extend f Γ Δ) :
    Claim Δ (f a) (f g) (f k) (f l) :=
  ⟨h.logic.map e,move e h.avoid,move e h.ord,move e h.edge,move e h.small,move e h.old⟩

private theorem impossible (h : Claim Γ a g k l)
    (fn : Pr Γ (functional G) 72) (rows : Pr Γ (unchanged g G k) 24)
    (ia : Pr Γ (.mem i a) 24) (hit : Pr Γ (entry G i k) 24)
    (yk : Pr Γ (.mem y k) 24) (val : Pr Γ (entry g i y) 24) :
    Pr Γ .bot 320 := by
  have t := specialize (h.ord.left (by card_cost)) a (by card_cost)
  have ik : Pr Γ (.mem i k) 30 :=
    ap (specialize (ap t h.small) i (by card_cost)) ia
  have keep : Pr Γ (.imp (.mem i k) (.imp (.mem y k)
      (.imp (entry g i y) (entry G i y)))) 28 :=
    specialize (specialize rows i (by card_cost)) y (by card_cost)
  have v := ap (ap (ap keep ik) yk) val
  have alone : Pr Γ (.imp (entry G i y) (.imp (entry G i k) (.eq y k))) 78 :=
    specialize (specialize (specialize fn i (by card_cost)) y
      (by card_cost)) k (by card_cost)
  have eq := ap (ap alone v) hit
  have refl := Order.AtRank.refl (k:=Measure.R) (by decide) h.logic.eqs k
  have own := ap (Order.AtRank.mem (by decide) h.logic.eqs eq refl) yk
  exact pad (ap h.avoid own) (by decide)

private theorem oldValue (h : Claim Γ a g k l)
    (fn : Pr Γ (functional G) 72) (rows : Pr Γ (unchanged g G k) 24)
    (ia : Pr Γ (.mem i a) 24) (hit : Pr Γ (entry G i k) 24) :
    Pr Γ .bot 370 := by
  have total : Pr Γ (.all (.imp (.mem 0 a.succ)
      (ex (andF (.mem 0 k.succ.succ) (entry g.succ.succ 1 0))))) 72 :=
    ((h.old.left (by card_cost)).right (by card_cost)).left
      (by card_cost)
  let P := andF (.mem 0 k.succ) (entry g.succ i.succ 0)
  have exY : Pr Γ (ex P) 75 := ap (specialize total i (by card_cost)) ia
  have e := Order.added P Γ
  have found : Pr (P :: Γ.map (rename Fin.succ)) P 0 := take List.mem_cons_self
  have bad := impossible (i:=i.succ) (G:=G.succ) (y:=0) (h.map e)
    (move e fn) (move e rows) (move e ia) (move e hit)
    (found.left (by card_cost)) (found.right (by card_cost))
  exact pad (exY.exE (q:=.bot) bad (by unfold P; card_cost) (by card_cost)) (by decide)

private theorem newIndex (h : Claim Γ a g k l)
    (image : Pr Γ (andF (bijective G a l) (unchanged g G k)) 0) :
    Pr Γ .bot 420 := by
  have bij := image.left (by card_cost)
  have fn : Pr Γ (functional G) 72 :=
    (bij.left (by card_cost)).left (by card_cost)
  have onto : Pr Γ (.all (.imp (.mem 0 l.succ)
      (ex (andF (.mem 0 a.succ.succ) (entry G.succ.succ 0 1))))) 72 :=
    (bij.right (by card_cost)).left (by card_cost)
  let P := andF (.mem 0 a.succ) (entry G.succ 0 k.succ)
  have exI : Pr Γ (ex P) 75 := ap (specialize onto k (by card_cost)) h.edge
  have e := Order.added P Γ
  have found : Pr (P :: Γ.map (rename Fin.succ)) P 0 := take List.mem_cons_self
  have bad := oldValue (i:=0) (G:=G.succ) (h.map e)
    (move e fn) (move e (image.right (by card_cost)))
    (found.left (by card_cost)) (found.right (by card_cost))
  exact pad (exI.exE (q:=.bot) bad (by unfold P; card_cost) (by card_cost)) (by decide)

private theorem refute (h : Claim Γ a g k l) (lift : Pr Γ (moves k l) 0) :
    Pr Γ .bot 470 := by
  have image : Pr Γ (lifted a g k l) 6 :=
    ap (specialize (ap (specialize lift a (by card_cost)) h.small) g
      (by card_cost)) h.old
  let P := andF (bijective 0 a.succ l.succ) (unchanged g.succ 0 k.succ)
  have e := Order.added P Γ
  have found : Pr (P :: Γ.map (rename Fin.succ)) P 0 := take List.mem_cons_self
  have bad := newIndex (G:=0) (h.map e) found
  exact pad (image.exE (q:=.bot) bad (by card_cost) (by card_cost)) (by decide)

def initial (k : Fin n) : HF.Formula n :=
  .all (.imp (.mem 0 k.succ) (.imp (ex (bijective 0 1 k.succ.succ)) .bot))

theorem noBijection (A : Logic Γ) (ord : Pr Γ (ordinalFormula k) 0)
    (irr : Pr Γ (.imp (.mem k k) .bot) 310) (edge : Pr Γ (.mem k l) 0)
    (lift : Pr Γ (moves k l) 0) : Pr Γ (initial k) 530 := by
  let P := HF.Formula.mem 0 k.succ
  let B := P :: Γ.map (rename Fin.succ)
  let q := ex (bijective 0 1 k.succ.succ)
  let D := q :: B
  let r := bijective 0 1 k.succ.succ
  have z := Order.added r D
  have j := Force.comp (Order.added P Γ) (Force.addContext B q)
  have i := Force.comp j z
  have old : Pr (r :: D.map (rename Fin.succ)) r 0 := take List.mem_cons_self
  have m : Pr D P 0 := take (.tail _ List.mem_cons_self)
  have h : Claim (r :: D.map (rename Fin.succ)) 1 0 k.succ.succ l.succ.succ :=
    ⟨A.map i,move i irr,move i ord,move i edge,move z m,old⟩
  have bad := refute h (move i lift)
  have some : Pr D q 0 := take List.mem_cons_self
  have no := some.exE (q:=.bot) bad (by card_cost) (by card_cost)
  exact no.impI.impI.allI.enlarge (by unfold q P; card_cost) (by decide)

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Checked.Card
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureCardPure

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureCard
section




/-! # The cardinal at the first checked index

The equality and induction instances already used in ordinal comparison
give irreflexivity. The comparison of the two graphs needs no new
induction instance.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Checked
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open Q5Bounds.Theory (ordinalFormula)
open CodeInduction
open Superhuge (uncountableCardinal)
open SetArithmetic (rename two)
open GraphKit (depth)
open Q5Bounds.Frontend.SetProof.Order (closed)
open Measure (Pr R take specialize)
open Measure.Pinned (targetSite validAt)
open Line.Ground (inductionF)
open Measure.Seed.Support.Pick.Comparison (Logic contrast reverseLaw outer universal innerAt outerAt)
open Force (Pf T Site tr checkAt named Bundle)
open Prepared.Bearing.HeadSite (expanded)
open private basis from Hub.CodeSiteBuildRows
open private Force.trRename from Hub.CodeSiteTagRank

variable {n : Nat} {Γ : List (HF.Formula n)} {w : Site n}
  {p W M : Fin n} {ρ : Fin 7 → Fin n} {α : Fin 19 → Fin n} {ps : List (HF.Formula 5)}

namespace Card

def tests : List (HF.Formula 7) :=
  [closed 7 Order.eqRefl,closed 7 Order.eqSymm,closed 7 Order.eqTrans,closed 7 Order.eqMem,
   closed 7 GroundMatrix.Equality.extF,closed 7 reverseLaw,rename (two 0 1) (inductionF outer),
   ordinalFormula 1,numbersBelow 1,.mem 1 2,moves 1 2]

private theorem env : Logic tests :=
  ⟨⟨List.get_mem tests (0 : Fin 11),List.get_mem tests (1 : Fin 11),
    List.get_mem tests (2 : Fin 11),List.get_mem tests (3 : Fin 11)⟩,
    take (List.get_mem tests (4 : Fin 11)),take (List.get_mem tests (5 : Fin 11))⟩

private theorem trace : Pr tests (uncountableCardinal 1) 600 := by
  have ord : Pr tests (ordinalFormula 1) 0 := take (List.get_mem tests (7 : Fin 11))
  have omegaSet : Pr tests (numbersBelow 1) 0 := take (List.get_mem tests (8 : Fin 11))
  have edge : Pr tests (.mem 1 2) 0 := take (List.get_mem tests (9 : Fin 11))
  have lift : Pr tests (moves 1 2) 0 := take (List.get_mem tests (10 : Fin 11))
  have all := universal (x:=0) (y:=1) env (take (List.get_mem tests (6 : Fin 11)))
  have irr : Pr tests (contrast 1) 279 := specialize all 1 (by decide)
  have init := noBijection env ord (Measure.pad (irr.left (by decide)) (by decide)) edge lift
  exact Measure.pad (ord.andI (omegaSet.andI init (by decide +kernel))
    (by decide +kernel)) (by decide)

private theorem sizes : ∀ q ∈ tests, depth q ≤ 2^220 := by
  simp only [tests,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  decide +kernel

attribute [local irreducible] tr checkAt

private theorem useClosed {q : HF.Formula 0} (a : Pf Γ (tr w p Fin.elim0 q) (318*T+100)) :
    Pf Γ (tr w p ρ (closed 7 q)) (318*T+100) := by
  rw [closed,Force.trRename,show ρ ∘ Fin.elim0 = (Fin.elim0 : Fin 0 → Fin n)
    from funext (fun j => j.elim0)]
  exact a

theorem assemble (A : Foundation.Data Γ w) (C : Decide.NameClosure Γ w)
    (E : Order.EqEnv Γ)
    (r : GroundRules.Ready Γ Measure.Seed.Support.Pick.Comparison.rules)
    (v : Pf Γ (Force.valid w p) T)
    (names : ∀ j, Pf Γ (named w (ρ j)) 512)
    (ord : Pf Γ (tr w p ρ (ordinalFormula 1)) (62*T))
    (nums : Pf Γ (tr w p ρ (numbersBelow 1)) (68*T))
    (edge : Pf Γ (tr w p ρ (.mem 1 2)) (318*T+100))
    (lift : Pf Γ (tr w p ρ (moves 1 2)) (318*T)) :
    Pf Γ (tr w p ρ (uncountableCardinal 1)) (318*T+12200) := by
  have eq : ForcedUnique.Equalities Γ w p (318*T+100) :=
    ForcedUnique.equalities A C v (by decide)
  have b : Bundle.Ready Γ w p ρ tests (318*T+100) := by
    refine ⟨⟨fun q m => ?_⟩,v,fun j => Force.pad (names j) (by decide)⟩
    simp only [tests,List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact useClosed eq.refl
    · exact useClosed eq.symm
    · exact useClosed eq.trans
    · exact useClosed eq.mem
    · exact useClosed eq.ext
    · exact Force.pad (innerAt A E r ρ p) (by decide)
    · exact Force.pad (outerAt A E r ρ p) (by decide)
    · exact Force.pad ord (by decide)
    · exact Force.pad nums (by decide)
    · exact edge
    · exact Force.pad lift (by decide)
  exact Force.pad (b.force trace le_rfl sizes A.order (by decide)) (by decide)

end Card

attribute [local irreducible] tr checkAt

theorem cardAt {θ : Fin n} (e : Force.extend α (expanded (target (site (Funded.inputs ps)))) Γ)
    (un : Universe Γ α (ρ 0) W M)
    (names : ∀ j, Pf Γ (named (targetSite α) (ρ j)) 512)
    (ck : Pf Γ (checkAt (ρ 1) (α 6)) 512)
    (kl : Pf Γ (.mem (α 6) θ) 950) (cl : Pf Γ (checkAt (ρ 2) θ) 0)
    (move : Pf Γ (tr (targetSite α) (α 13) ρ (moves 1 2)) (318*T)) :
    Pf Γ (tr (targetSite α) (α 13) ρ (uncountableCardinal 1)) (318*T+12200) := by
  have r : GroundRules.Ready Γ Measure.Seed.Support.Pick.Comparison.rules :=
    fun a h => BoundedName.receipt e (Funded.comparisonPaid a h) a List.mem_cons_self
  have col := collectionInputs
    (Operation.base (full (Forward.Joint.augment (baseList (site (Funded.inputs ps))))))
  have edge := Measure.Seed.Support.firstEdgeAtHead ρ e col (validAt e) (Force.pad kl (by decide)) ck cl
  exact Card.assemble (basis e) un.closure un.data.low.ground.equality r (validAt e) names
    (Card.ordinalAt (ρ:=ρ) e un (names 1) ck) (Card.numbersAt (ρ:=ρ) e un ck)
    (Force.pad edge (by decide)) move

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Checked
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureCard

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteRankUnionForwardWitness
section


/-! # A grandchild refutes the denial of a witness

At a refinement with both literal activities we can use the intermediate
name as the actual witness. Lower the representative equality first.
The universe guard is forced at this same refinement. The denier is
specialized in the original condition and applied at the refinement.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Union
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename three)
open Force (Pf T Site tr ap pad carry comp)
open Decide
open Atoms.EqLogic (memAt eqAt active)
open Measure.Pinned (targetSite)
open Prepared.Bearing.HeadSite (expanded)
open private atomicAt from Hub.CodeSiteBuildRows
open private basis from Hub.CodeSiteBuildRows

variable {n d : Nat} {Γ : List (HF.Formula n)} {Ω : List (HF.Formula 1)}
  {α : Fin 19 → Fin n} {p t W M U x y z a v : Fin n}

private theorem botAt {l : Nat} (w : Site n) (p : Fin n) (σ : Fin l → Fin n) :
    tr w p σ .bot = .bot := rfl

attribute [local irreducible] tr memAt eqAt

private theorem opposite (A : Foundation.Data Γ (targetSite α))
    (vt : Pf Γ (Force.valid (targetSite α) t) 512)
    (xa : Pf Γ (eqAt (targetSite α) t x a) (2^246)) :
    Pf Γ (eqAt (targetSite α) t a x) (2^246+T) := by
  have i := Force.addContext Γ (eqAt (targetSite α) t x a)
  have h := (A.map i).symmetry (x:=x) (y:=a) (Force.carryValid i vt) (Force.get List.mem_cons_self)
  exact h.inlineProof xa

theorem denyWitness (e : Force.extend α (expanded (target (site Ω))) Γ)
    (u : Universe Γ α U W M) (low : Inside Γ (targetSite α) (α 12) a d) (hd : d ≤ 2^243)
    (vt : Pf Γ (Force.valid (targetSite α) t) 512)
    (tp : Pf Γ (Force.edge (targetSite α) t p) 512)
    (xa : Pf Γ (eqAt (targetSite α) t x a) (2^246))
    (yz : Pf Γ (eqAt (targetSite α) t y z) 512)
    (left : Pf Γ (Atoms.EqLogic.active (targetSite α) t v a) 512)
    (right : Pf Γ (Atoms.EqLogic.active (targetSite α) t z v) 512)
    (no : Pf Γ (tr (targetSite α) p (three y x U)
      (.all (.imp (.mem 0 3) (.imp (andF (.mem 0 2) (.mem 1 0)) .bot)))) 512) :
    Pf Γ .bot (2^247) := by
  have A := basis e
  have va := childMember A vt left
  have vx := Decide.transport A vt (ap (A.here.refl t v) vt) (opposite A vt xa) va
  have yv := assignChild A vt (pad right (by decide)) yz
  let ρ : Fin 4 → Fin n := Fin.cases v (three y x U)
  have both := Decide.both (a:=.mem 0 2) (b:=.mem 1 0) (σ:=ρ) (d:=2^246+T+720)
    A.order vt (by decide) (by decide) (by rw [atomicAt]; exact pad vx (by decide))
    (by rw [atomicAt]; exact pad yv (by decide))
  have live := low.child u.data left
  have member := u.force e live vt
  have test := Force.allE (of_decide_eq_true rfl) no live.live
  have guard : Pf Γ (tr (targetSite α) t ρ (.mem 0 3)) (2^246+2^245) := by
    rw [atomicAt]
    exact pad member (by omega)
  have rejected := Force.mp (of_decide_eq_true rfl) test (pad vt (by decide))
    (pad tp (by decide)) guard
  have step := Force.self A.order (pad vt (by decide))
  have bad := Force.mp (of_decide_eq_true rfl) rejected (pad vt (by decide))
    (pad step (by decide)) both
  rw [botAt] at bad
  exact pad bad (by unfold T; omega)

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Union
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteRankUnionForwardWitness

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteRankUnionForward
section



/-! # From membership in the union name to a member of the original set

Open membership only after a condition has denied all witnesses. Expand
the resulting active row there and use its intermediate name to refute
the denial. The representative equality descends through both steps.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Union
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename three)
open Force (Pf T Site tr ap pad carry comp carryValid carryEdge carryTr)
open Decide
open Atoms.EqLogic (memAt eqAt carryEq)
open Measure.Pinned (targetSite)
open Prepared.Bearing.HeadSite (expanded)
open private basis from Hub.CodeSiteBuildRows
variable {n : Nat} {Γ : List (HF.Formula n)} {Ω : List (HF.Formula 1)}
  {α : Fin 19 → Fin n} {a x z t u W M U : Fin n}
attribute [local irreducible] memAt eqAt

theorem forward (e : Force.extend α (expanded (target (site Ω))) Γ)
    (h : Universe Γ α U W M) (rows : Expand Γ (targetSite α) u z)
    (l : Inside Γ (targetSite α) (α 12) u (57+2^120))
    (vt : Pf Γ (Force.valid (targetSite α) t) 512)
    (xu : Pf Γ (eqAt (targetSite α) t x u) (2^245))
    (m : Pf Γ (memAt (targetSite α) t a z) 512) :
    Pf Γ (tr (targetSite α) t (three a x U) query) (2^248) := by
  unfold query Core.inside
  refine pad (belowI (d:=2^247+2^243+160) (of_decide_eq_true rfl) ?_) (by decide)
  intro b Δ f i q vq qt no
  rw [SetArithmetic.three_map] at no
  have A := (basis e).map i
  have eq := A.lowerEq (carryValid i vt) vq qt (carryEq i xu)
  refine pad (Foundation.witness (k:=2^247+2^243) (Foundation.carryMem i m) vq qt ?_) (by decide)
  intro c Θ g j r y vr rq active ay
  have lower := (A.map j).lowerEq (carryValid j vq) vr rq (carryEq j eq)
  refine rows (comp i j) r y vr active (d:=2^247) ?_
  intro d Ξ k w v left right
  have ext := comp (comp i j) w
  have deny := carryTr (comp j w) no
  rw [SetArithmetic.three_map] at deny
  exact denyWitness (comp e ext) (h.map ext) (l.map ext) (by decide)
    (carryValid w vr) (carryEdge w rq) (pad (carryEq w lower) (by decide))
    (carryEq w ay) left right deny

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Union
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteRankUnionForward

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteRankUnionReverse
section


/-! # The guarded existential forces membership in the union

Regularity reduces this to an arbitrary condition denying membership.
Supply the existential with a refuter which opens the two membership
assumptions at successive conditions. The first assumption must descend
to the condition at which the second is supplied. The proof of the
guard is unused in this direction. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename two)
open GraphKit (depth depth_and depth_ex depth_rename)
open Order.Compose (Hit Goal done level)
open Force (Pf K T Site named get ap pad carry comp)
open Decide
open Decide.CheckSeparation (describe takeTest useFilter carryDescription)
open private Line.rename_and Line.rename_ex Line.rename_comp
  from Hub.ClassCost
variable {n m d h : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {w : Site n} {f : Fin n → Fin m} {Ω : List (HF.Formula 1)}
  {W κ L b M U x y c p : Fin n} {q : HF.Formula n}

open Prepared.Tag
open Prepared.Bearing.HeadSite (expanded)
open Measure.Pinned (targetSite)
open Force (Bundle tr)
open private Line.downF Line.powersF Line.commonF Line.omegaF
  from Hub.ClassCost

open Force (valid edge carryValid carryEdge N)
open Atoms.EqLogic (eqAt memAt carryEq)
open SetArithmetic (three)
variable {s r t z u v a b j : Fin n} {α : Fin 19 → Fin n}

namespace Union
open Atoms.EqLogic (active)

open Foundation (carryMem)
open Atoms.EqLogic (carryActive)
open private lower from Hub.CodeSiteBuildRows
variable {o : Fin n}

private def testUnion : HF.Formula 4 := andF (.mem 0 2) (.mem 1 0)
private def reject : HF.Formula 3 := .all (.imp (.mem 0 3) (N testUnion))

private theorem Denial.curry (σ : Fin 4 → Fin n)
    (h : Denial Γ w r t (σ 1) (σ 2) u z d) :
    Pf Γ (tr w t σ (.imp (.mem 0 2) (N (.mem 1 0)))) (max d Decide.H + 1600) := by
  refine pad (belowI (d:=max d Decide.H + 1590) (of_decide_eq_true rfl) ?_) (by omega)
  intro m Δ f i q vq qt vx
  have hq := h.next i q vq qt
  refine belowI (a:=.mem 1 0) (b:=.bot) (d:=max d Decide.H + 1580) (by decide) ?_
  intro l Ξ g j s vs sq av
  have hs := hq.next j s vs sq
  have a : Pf Δ (memAt (w.map f) q (f (σ 0)) (f (σ 2))) 512 := vx
  have y := lower hs.data (carryValid j vq) vs sq (carryMem j a)
  exact pad (hs.contradiction (v:=g (f (σ 0))) (pad y (by decide)) av)
    (by unfold Decide.H T;omega)

private theorem Denial.refute (σ : Fin 4 → Fin n)
    (h : Denial Γ w r t (σ 1) (σ 2) u z d)
    (src : Pf Γ (tr w t σ testUnion) 512) :
    Pf Γ .bot (max d Decide.H + 1610) := by
  have l := Force.self h.data.order (pad h.vt (by decide))
  exact pad (Force.mp (σ:=σ) (a:=.imp (.mem 0 2) (N (.mem 1 0))) (b:=.bot)
    (e:=max d Decide.H + 1600) (of_decide_eq_true rfl) src (pad h.vt (by unfold Decide.H;omega))
    (pad l (by unfold Decide.H T;omega)) (h.curry σ)) (by omega)

private theorem Denial.refuter (σ : Fin 3 → Fin n)
    (h : Denial Γ w r t (σ 0) (σ 1) u z d) :
    Pf Γ (tr w t σ reject) (max d Decide.H + 1700) := by
  refine pad (forallI (d:=max d Decide.H + 1694) (of_decide_eq_true rfl) ?_) (by omega)
  intro m Δ f i v _
  refine belowI (d:=max d Decide.H + 1684) (by decide) ?_
  intro k Ξ g j s vs st _
  have hs := h.next (comp i j) s vs st
  refine belowI (a:=testUnion) (b:=.bot) (d:=max d Decide.H + 1674) (by decide) ?_
  intro l Θ k' j' q vq qs src
  let ρ : Fin 4 → Fin l := k' ∘ g ∘ Fin.cases v (f ∘ σ)
  have a : Denial Θ (((w.map f).map g).map k') (k' (g (f r))) q (ρ 1) (ρ 2)
      (k' (g (f u))) (k' (g (f z))) (max T (max T d+5)+5) := hs.next j' q vq qs
  exact pad (a.refute ρ src) (by unfold Decide.H T;omega)

theorem backward (A : Foundation.Data Γ w) (ord : Force.Preorder Γ w) (rows : Compress Γ w u z)
    (vt : Pf Γ (Force.valid w t) 512) (xu : Pf Γ (eqAt w t x u) (2^245))
    (h : Pf Γ (tr w t (three a x U) query) 512) :
    Pf Γ (memAt w t a z) (2^248) := by
  refine pad (Decide.regular (σ:=two a z) (d:=2^247) A vt (.mem 0 1) (by decide) ?_) (by decide)
  intro m Δ f i r vr rt no
  rw [SetArithmetic.two_map] at no
  have D := A.map i
  have l := Force.self D.order (pad vr (by decide))
  have v := D.lowerEq (carryValid i vt) vr rt (carryEq i xu)
  have q : Denial Δ (w.map f) r r (f a) (f x) (f u) (f z) (2^245+4) :=
    ⟨D,ord.map i,Compress.map rows i,vr,vr,pad l (by decide),no,pad v (by decide)⟩
  have j := Force.carryTr i h
  rw [SetArithmetic.three_map] at j
  have c := q.refuter (three (f a) (f x) (f U))
  exact pad (Force.mp (σ:=three (f a) (f x) (f U)) (a:=reject) (b:=.bot)
    (e:=max (2^245+4) Decide.H+1700) (of_decide_eq_true rfl) j
    (pad vr (by decide)) (pad rt (by decide)) c) (by decide)

end Union

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteRankUnionReverse

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteRankUnionLaw
section




/-! # The forced membership equivalence for a single two-step name -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename two)
open GraphKit (depth depth_and depth_ex depth_rename)
open Order.Compose (Hit Goal done level)
open Force (Pf K T Site named get ap pad carry comp)
open Decide
open Decide.CheckSeparation (describe takeTest useFilter carryDescription)
open private Line.rename_and Line.rename_ex Line.rename_comp
  from Hub.ClassCost
variable {n m d h : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {w : Site n} {f : Fin n → Fin m} {Ω : List (HF.Formula 1)}
  {W κ L b M U x y c p : Fin n} {q : HF.Formula n}

open Prepared.Tag
open Prepared.Bearing.HeadSite (expanded)
open Measure.Pinned (targetSite)
open Force (Bundle tr)
open private Line.downF Line.powersF Line.commonF Line.omegaF
  from Hub.ClassCost

open Force (valid edge carryValid carryEdge N)
open Atoms.EqLogic (eqAt memAt carryEq)
open SetArithmetic (three)
variable {s r t z u v a b j : Fin n} {α : Fin 19 → Fin n}

namespace Union
open Atoms.EqLogic (active)

open private basis from Hub.CodeSiteBuildRows
open private atomicAt targetMap from Hub.CodeSiteBuildRows
open private Force.trRename from Hub.CodeSiteTagRank

private def RHS : HF.Formula 4 := rename (three 0 2 3) query
private theorem readRHS (w : Site n) (p : Fin n) (σ : Fin 4 → Fin n) :
    tr w p σ RHS = tr w p (three (σ 0) (σ 2) (σ 3)) query := by
  rw [RHS,Force.trRename,SetArithmetic.three_map]

attribute [local irreducible] Force.tr memAt eqAt

private theorem atName (e : Force.extend α (expanded (target (site Ω))) Γ)
    (σ : Fin 4 → Fin n) (h : Universe Γ α (σ 3) W M)
    (i : Compress Γ (targetSite α) u (σ 1)) (j : Expand Γ (targetSite α) u (σ 1))
    (l : Inside Γ (targetSite α) (α 12) u (57+2^120))
    (vp : Pf Γ (Force.valid (targetSite α) p) 512)
    (xu : Pf Γ (eqAt (targetSite α) p (σ 2) u) (T+4)) :
    Pf Γ (tr (targetSite α) p σ (Order.Compose.iffF (.mem 0 1) RHS)) (2^248+9110) := by
  have A := basis e
  refine Decide.both (σ:=σ) (a:=(HF.Formula.mem 0 1).imp RHS) (b:=RHS.imp (.mem 0 1))
    (d:=2^248+10) A.order vp (by decide) (by decide) ?_ ?_
  · refine belowI (d:=2^248) (by decide) ?_
    intro m Δ f k t vt tp mem
    rw [atomicAt] at mem
    rw [readRHS]
    have r := (A.map k).lowerEq (carryValid k vp) vt tp (carryEq k xu)
    rw [targetMap] at mem vt r ⊢
    exact forward (comp e k) (h.map k) (j.map k) (l.map k) vt (pad r (by decide)) mem
  · refine belowI (d:=2^248) (by decide) ?_
    intro m Δ f k t vt tp test
    rw [readRHS] at test
    rw [atomicAt]
    have r := (A.map k).lowerEq (carryValid k vp) vt tp (carryEq k xu)
    exact backward (A.map k) ((preorderAt e).map k) (i.map k) vt (pad r (by decide)) test

theorem law (e : Force.extend α (expanded (target (site Ω))) Γ)
    (h : Universe Γ α U W M) (i : Compress Γ (targetSite α) u z)
    (j : Expand Γ (targetSite α) u z)
    (l : Inside Γ (targetSite α) (α 12) u (57+2^120))
    (vp : Pf Γ (Force.valid (targetSite α) p) 512)
    (xu : Pf Γ (eqAt (targetSite α) p x u) 512) :
    Pf Γ (tr (targetSite α) p (Fin.cases z (two x U)) claim) (2^249) := by
  change Pf Γ (tr (targetSite α) p (Fin.cases z (two x U))
    (.all (.imp (.mem 0 3) (Order.Compose.iffF (.mem 0 1) RHS)))) _
  refine pad (Decide.forallI (d:=2^248+9120) (by decide) ?_) (by decide)
  intro m Δ f y a _
  refine belowI (d:=2^248+9110) (by decide) ?_
  intro k Ξ g r t vt tp _
  have D := ((basis e).map y).map r
  have v := carryValid r (carryValid y vp)
  have b := D.lowerEq v vt tp (carryEq r (carryEq y xu))
  rw [targetMap,targetMap] at vt b ⊢
  exact atName (comp (comp e y) r) _ ((h.map y).map r) (i.map (comp y r))
    (j.map (comp y r)) ((l.map y).map r) vt b

end Union

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteRankUnionLaw

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteRankUnionFinish
section







/-! # The bounded Union deduction for the selected generic rank -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename two)
open GraphKit (depth depth_and depth_ex depth_rename)
open Order.Compose (Hit Goal done level)
open Force (Pf K T Site named get ap pad carry comp)
open Decide
open Decide.CheckSeparation (describe takeTest useFilter carryDescription)
open private Line.rename_and Line.rename_ex Line.rename_comp
  from Hub.ClassCost
variable {n m d h : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {w : Site n} {f : Fin n → Fin m} {Ω : List (HF.Formula 1)}
  {W κ L b M U x y c p : Fin n} {q : HF.Formula n}

open Prepared.Tag
open Prepared.Bearing.HeadSite (expanded)
open Measure.Pinned (targetSite)
open Force (Bundle tr)
open private Line.downF Line.powersF Line.commonF Line.omegaF
  from Hub.ClassCost

open Force (valid edge carryValid carryEdge N)
open Atoms.EqLogic (eqAt memAt carryEq)
open SetArithmetic (three)
variable {s r t z u v a b j : Fin n} {α : Fin 19 → Fin n}

namespace Union
open Atoms.EqLogic (active)

/-- Find a common stage first, then separate out the names with a two-step
path. Both edges of a path are tested at the same condition. -/
theorem produce (paid : ∀ r ∈ rules, closedAtInput r.sentence ∈ Ω) : Produce Ω := by
  intro n Γ α e U W M h p x u vp xu low go
  refine pad (withStage (d:=2^249+2^247+160) e h low ?_) (by decide)
  intro m Δ f i θ J st
  have e₁ := comp e i
  have r := readyAt paid e₁
  refine withRows (Q:=.bot) (d:=2^249+2^247) r (targetSite (f ∘ α)) (f u) J
    (of_decide_eq_true rfl) ?_
  intro k Ξ g j z rows
  have ctx := comp e₁ j
  have h' := (h.map i).map j
  have st' := st.map j
  have small := (low.map i).map j
  have E := h'.data.low.ground.equality
  have zInside := st'.eligible ctx h' (rows.live E) rows.sub
  have down : Expand Ξ (targetSite (g ∘ f ∘ α)) (g (f u)) z := rows.expand E (preorderAt ctx)
  have up : Compress Ξ (targetSite (g ∘ f ∘ α)) (g (f u)) z := Rows.compress rows st' h' small
  have a := carryValid (comp i j) vp
  have b := carryEq (comp i j) xu
  have result := law ctx h' up down small a b
  exact go (comp i j) z zInside result

theorem bounded (paid : ∀ r ∈ rules, closedAtInput r.sentence ∈ Ω) :
    Short Ω (closedAt (PureZFCore.sentence .union)) := unionOf (produce paid)

end Union

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteRankUnionFinish

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteRankPairWitness
section



/-! # Two representatives at one refinement

The two witnesses of forced membership in the universe need not show
up at the same condition. Refine first for the left representative,
then for the right one. Descend the first equality to that second
condition before forming the literal pair name.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename two)
open GraphKit (depth depth_and depth_ex depth_rename)
open Order.Compose (Hit Goal done level)
open Force (Pf K T Site named get ap pad carry comp)
open Decide
open Decide.CheckSeparation (describe takeTest useFilter carryDescription)
open private Line.rename_and Line.rename_ex Line.rename_comp
  from Hub.ClassCost
variable {n m d h : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {w : Site n} {f : Fin n → Fin m} {Ω : List (HF.Formula 1)}
  {W κ L b M U x y c p : Fin n} {q : HF.Formula n}
open Measure.Pinned (targetSite)
open Prepared.Bearing.HeadSite (expanded)
open Atoms.EqLogic (memAt active)
variable {α : Fin 19 → Fin n} {s r t z u v a j : Fin n}

open private basis from Hub.CodeSiteBuildRows
open Atoms.EqLogic (eqAt carryEq)
open Foundation (carryMem)
open Force (carryEdge carryValid)

private theorem lowerEq (A : Foundation.Data Γ w)
    (vp : Pf Γ (Force.valid w p) 512) (vt : Pf Γ (Force.valid w t) 512)
    (e : Pf Γ (Force.edge w t p) 512) (b : Pf Γ (eqAt w p x y) 512) :
    Pf Γ (eqAt w t x y) (2^245) := by
  have l := (Force.Laws.here A.order).down (r:=2) (.eq 0 1) p t (two x y)
  exact pad (ap (ap (ap (ap l vp) vt) e) b) (by decide)

private theorem composeEdge (A : Foundation.Data Γ w)
    (vp : Pf Γ (Force.valid w p) 512) (vt : Pf Γ (Force.valid w t) 512)
    (vr : Pf Γ (Force.valid w r) 512) (rt : Pf Γ (Force.edge w r t) 512)
    (tp : Pf Γ (Force.edge w t p) 512) : Pf Γ (Force.edge w r p) (2^245) :=
  pad (Force.join A.order (pad vp (by decide)) (pad vt (by decide)) (pad vr (by decide))
    (pad rt (by decide)) (pad tp (by decide))) (by decide)

attribute [local irreducible] eqAt memAt Force.edge Force.valid
theorem withRepresentatives (e : Force.extend α (expanded (target (site Ω))) Γ)
    (u : Universe Γ α U W M)
    (vp : Pf Γ (Force.valid (targetSite α) p) 512)
    (vt : Pf Γ (Force.valid (targetSite α) t) 512)
    (tp : Pf Γ (Force.edge (targetSite α) t p) 512)
    (hx : Pf Γ (memAt (targetSite α) p x U) (2^245))
    (hy : Pf Γ (memAt (targetSite α) p y U) (2^245))
    (body : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ q a b z, Pf Δ (Force.valid (targetSite (f ∘ α)) q) 512 →
        Pf Δ (Force.edge (targetSite (f ∘ α)) q (f t)) (2^245) →
        Pf Δ (eqAt (targetSite (f ∘ α)) q (f x) a) (2^245) →
        Pf Δ (eqAt (targetSite (f ∘ α)) q (f y) b) (2^245) →
        PairRows Δ a b z → Inside Δ (targetSite (f ∘ α)) (f (α 12)) z (2^225) →
        Pf Δ .bot (2^248+2^247)) : Pf Γ .bot (2^248+2^247+3000) := by
  have A := basis e
  refine pad (Foundation.witness (k:=2^248+2^247+2000) hx vt tp ?_) (by decide)
  intro m Δ f i r a vr rt ac xa
  have B := A.map i
  have rp := composeEdge B (carryValid i vp) (carryValid i vt) vr rt (carryEdge i tp)
  have l := (u.map i).read ac
  refine pad (Foundation.witness (k:=2^248+2^247+1200) (carryMem i hy)
    (pad vr (by decide)) rp ?_) (by decide)
  intro k Θ g j q b vq qr bc yb
  have C := B.map j
  have qt := composeEdge C (carryValid j (carryValid i vt)) (carryValid j vr) vq qr (carryEdge j rt)
  have xq := lowerEq C (carryValid j vr) vq qr (carryEq j xa)
  have u' := (u.map i).map j
  refine withPair (x:=g a) (y:=b) (d:=2^248+2^247) (comp (comp e i) j) u' (l.map j) (u'.read bc) ?_
  intro o Ξ h w z law low
  exact body (f:=h ∘ (g ∘ f)) (comp (comp i j) w) (h q) (h (g a)) (h b) z (carryValid w vq)
    (carryEdge w qt) (carryEq w xq) (pad (carryEq w yb) (by decide)) law low

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteRankPairWitness

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteRankPairFinish
section



/-! # Pairing in the chosen rank at every extension of the initial condition -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename two)
open GraphKit (depth depth_and depth_ex depth_rename)
open Order.Compose (Hit Goal done level)
open Force (Pf K T Site named get ap pad carry comp)
open Decide
open Decide.CheckSeparation (describe takeTest useFilter carryDescription)
open private Line.rename_and Line.rename_ex Line.rename_comp
  from Hub.ClassCost
variable {n m d h : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {w : Site n} {f : Fin n → Fin m} {Ω : List (HF.Formula 1)}
  {W κ L b M U x y c p : Fin n} {q : HF.Formula n}

open Prepared.Tag
open Prepared.Bearing.HeadSite (expanded)
open Measure.Pinned (targetSite)
open Force (Bundle tr)
open private Line.downF Line.powersF Line.commonF Line.omegaF
  from Hub.ClassCost

open Force (valid edge carryValid carryEdge N)
open Atoms.EqLogic (eqAt memAt carryEq)
open SetArithmetic (three)
variable {s r t z u v a b j : Fin n} {α : Fin 19 → Fin n}

open private basis from Hub.CodeSiteBuildRows
open private botAt from Hub.CodeSiteRankPairReverse
open private targetMap from Hub.CodeSiteBuildRows

private theorem pairSlots (x y U : Fin n) (f : Fin n → Fin m) :
    f ∘ Fin.cases y (two x U) = Fin.cases (f y) (two (f x) (f U)) :=
  funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl fun j => j.elim0)))

attribute [local irreducible] Force.tr memAt eqAt

theorem pairsExist (Ω : List (HF.Formula 1)) : PairExists Ω := by
  intro n Γ α e U W M u p x y vp hx hy
  unfold Core.inside
  refine pad (Decide.belowI (d:=2^248+2^247+3000) (of_decide_eq_true rfl) ?_) (by decide)
  intro m Δ f i t vt tp no
  rw [botAt]
  rw [targetMap] at vt tp no
  rw [pairSlots] at no
  refine withRepresentatives (comp e i) (u.map i) (carryValid i vp) vt tp
    (Foundation.carryMem i hx) (Foundation.carryMem i hy) ?_
  intro l Ξ g j q a b z vq qt xa yb rows low
  have e' := comp (comp e i) j
  have u' := (u.map i).map j
  have D := basis e'
  have law := PairRows.law D u'.data.low.ground.equality rows vq xa yb (g (f U))
  have r := Force.carryTr j no
  rw [targetMap,pairSlots] at r
  have b := usePair D r vq qt low.live (u'.force e' low vq) law
  exact pad b (by decide)

theorem pairing (Ω : List (HF.Formula 1)) :
    Short Ω (closedAt (PureZFCore.sentence .pairing)) :=
  pairingOf (pairsExist Ω)

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteRankPairFinish

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSitePureInputs
section






/-! # Which laws still have to be supplied by the forced rank -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename two)
open GraphKit (depth depth_and depth_ex depth_rename)
open Order.Compose (Hit Goal done level)
open Force (Pf K T Site named get ap pad carry comp)
open Decide
open Decide.CheckSeparation (describe takeTest useFilter carryDescription)
open private Line.rename_and Line.rename_ex Line.rename_comp
  from Hub.ClassCost
variable {n m d h : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {w : Site n} {f : Fin n → Fin m} {Ω : List (HF.Formula 1)}
  {W κ L b M U x y c p : Fin n} {q : HF.Formula n}

open Prepared.Tag
open Prepared.Bearing.HeadSite (expanded)
open Measure.Pinned (targetSite)
open Force (Bundle tr)
open private Line.downF Line.powersF Line.commonF Line.omegaF
  from Hub.ClassCost

open Regularity (registration)

/-- Deductions still required after constructing names for pairs, unions and the finite ordinals. -/
structure Remaining (Ω : List (HF.Formula 1)) : Prop where
  decideHead : Power.Recode.AtHead Ω
  collection : Test Ω collectionF
  selector : Transversal.Setup Ω
  measure : Test Ω Measure.inRank

theorem Remaining.residual (r : Remaining Ω) (paid : closedAtInput registration.sentence ∈ Ω)
    (powerPaid : closedAtInput Power.rule.sentence ∈ Ω)
    (recodePaid : closedAtInput Power.Recode.rule.sentence ∈ Ω)
    (selectorPaid : closedAtInput Transversal.selection.rule.sentence ∈ Ω)
    (numerical : Component Ω Line.omegaF)
    (unionPaid : ∀ r ∈ Union.rules, closedAtInput r.sentence ∈ Ω) :
    Residual Ω := by
  have un : Short Ω (closedAt (PureZFCore.sentence .union)) := Union.bounded unionPaid
  have powers : Component Ω Line.powersF := Power.powers powerPaid
    (Power.Recode.ofDecision recodePaid r.decideHead)
  refine ⟨powers,common (pairing Ω) un,numerical,r.collection,?_,
    Transversal.Setup.choice r.selector selectorPaid,r.measure⟩
  intro a _
  cases a with
  | extensionality => exact extensionality Ω
  | pairing => exact Short.test (pairing Ω)
  | union => exact Short.test un
  | powerSet => exact powerSet powers
  | infinity => exact infinity numerical
  | foundation => exact foundation paid

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSitePureInputs

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericTail
section


/-! # The head of a nonempty numerical assignment

When a bounded quantifier supplies a new witness, the numeric stack has the
form J(w,a) with a previously populated tail a. The singleton table still
uses zero as its program. Only the stack coordinate changes.
-/

noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root
open Q5Bounds.Q5.Lower
open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename)
open GraphKit (depth depth_rename depth_and depth_ex)
open Source.Forcing.Arithmetic.Test (pairF numeralF tagged)
open Strong (Pf K fit pad carry ap get extra)
open Row.MP.Witness.Reach (Base)
open Row.Rejection.Trail (Fits done)
open Row.Rejection.Probe.Logic.Special.Alignment (index indexMap indexSize Address)
open Row.Rejection.Term (tripleMap)
open private Line.rename_number Line.rename_comp Line.rename_and Line.rename_pair
  Line.rename_ex Line.rename_plus Line.rename_num
  from Hub.ClassCost
variable {n m d e k : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {g : Fin n → Fin m} {good : HF.Formula 1}
  {T σ N r a b i j u x y z p h w o : Fin n}

open Search.Reflection.Operation.Forward.Joint (adjoinF)
open Row.Rejection.Probe.Logic.Special.Counter (join)
open DecoderArithmetic.Values (num closedMap)
variable {W : Fin n}

variable {G : HF.Formula 1} {S : Fin 6 → Fin n} {ν : Fin n}

/-- Validity of the singleton head table for every numerical tail. -/
def BindingLaw (Γ : List (HF.Formula n)) (good : HF.Formula 1) : Prop :=
  ∀ {m} {Δ : List (HF.Formula m)} {g : Fin n → Fin m},
    Force.extend g Γ Δ → ∀ z w a y i r t W,
      AddSeed.Pf Δ (number z) 0 → AddSeed.Pf Δ (numeralF z 0) 0 →
      AddSeed.Pf Δ (number w) 0 → AddSeed.Pf Δ (number a) 0 →
      AddSeed.Pf Δ (number y) 0 →
      AddSeed.Pf Δ (pairF w a y) 0 → AddSeed.Pf Δ (number i) 0 →
      Address Δ 0 i z y w z r t → SingleRow Δ W i → Pf Δ (accepts good W) (2^231)

theorem BindingLaw.map (h : BindingLaw Γ good) (e : Force.extend g Γ Δ) :
    BindingLaw Δ good := by
  intro k Θ f j
  exact h (Force.comp e j)

theorem BindingLaw.head (h : BindingLaw Γ good) : HeadLaw Γ good := by
  intro m Δ g e z w y i r t W nz zero nw ny stack ni addr row
  exact pad (h e z w z y i r t W nz zero nw nz ny stack ni addr row) (by decide)

/-- Locate the row whose address uses the new numeric stack. -/
theorem BindingLaw.answer (law : BindingLaw Γ good) (A : Base Γ)
    (paid : Order.closed n adjoinF ∈ Γ) (sg : depth good ≤ 1000)
    (nz : AddSeed.Pf Γ (number z) 0) (zero : AddSeed.Pf Γ (numeralF z 0) 0)
    (nw : AddSeed.Pf Γ (number w) 0) (na : AddSeed.Pf Γ (number a) 0)
    (ny : AddSeed.Pf Γ (number y) 0) (stack : AddSeed.Pf Γ (pairF w a y) 0) :
    Pf Γ (CanHit good 0 z y w) (2^232) := by
  let N := (CanHit good 0 z y w).imp .bot
  let i := Force.addContext Γ N
  have stop : Pf (N::Γ) .bot (2^231+12000) := by
    refine pad (withNumericAddress (d:=2^231+1100) (A.map i) (num i nz) (Index.liftNum i zero)
      (num i nz) (num i ny) (num i nw) ?_) (by decide)
    intro k Θ f j idx r t ni addr
    have v := Force.comp i j
    refine pad (Row.Unary.Lookup.openAdjoin (P:=.bot) (d:=2^231+1000)
      (closedMap v paid) (f z) idx (of_decide_eq_true rfl) ?_) (by decide)
    intro k' Ξ q u W ins
    have post := Force.comp j u
    have full := Force.comp i post
    have zz := Index.liftNum full zero
    have ss := DecoderArithmetic.Values.carry full stack
    rw [Line.rename_pair] at ss
    have zero' := zz
    rw [numeralF] at zero'
    have row : SingleRow Ξ W (q idx) :=
      ⟨q (f z),zero'.enlarge (show AddSeed.K ≤ K by decide) le_rfl,ins⟩
    have ok := law full _ _ _ _ _ _ _ W (num full nz) zz (num full nw)
      (num full na) (num full ny) ss (num u ni) (addr.map u) row
    have answer := row.answer (A.map full) sg (num u ni) ok
    have hit := hitAtAddress sg (by decide) (addr.map u) answer
    have deny := carry post (get (Γ:=N::Γ) (p:=N) (d:=0) List.mem_cons_self)
    unfold N at deny
    rw [rename,canHitMap] at deny
    exact pad (ap deny hit) (by decide)
  have sm := canHitSize sg (k:=0) (by decide) z y w
  apply stop.impI.classical.enlarge _ (by decide)
  simp only [price,K,N,depth]
  omega

/-- The new variable has displacement zero, regardless of the length of
the two previous assignments or of their respective encodings. -/
theorem BindingLaw.atZero (law : BindingLaw Γ good) (sg : depth good ≤ 1000)
    (B : Tag.Book Γ G S) (paid : Order.closed n adjoinF ∈ Γ)
    (nz : Pf Γ (number z) 0) (zero : AddSeed.Pf Γ (numeralF z 0) 0)
    (nw : Pf Γ (number w) 0) (na : AddSeed.Pf Γ (number a) 0)
    (ny : AddSeed.Pf Γ (number y) 0) (stack : AddSeed.Pf Γ (pairF w a y) 0)
    (head : Pf Γ (.mem w (S 2)) 0) (push : Pf Γ (ordered w ν σ) 0)
    (live : Pf Γ (.mem σ (S 2)) 0) :
    Pf Γ (assignedAt good (S 4) σ z y z) (2^232+220) := by
  have hit := law.answer B.basis paid sg nz.arithmetic zero nw.arithmetic na ny stack
  have value := headValue B paid nz zero head push live
  have tag := zeroTagged B.basis nz zero
  rw [numeralF] at zero
  have add := DecoderArithmetic.Unpair.sumZero B.basis.facts.data.basis.env
    nz.arithmetic (AddSeed.pad zero (by decide))
  exact assignedAtIntro (d:=2^232) sg
    (pad nw (by decide)) (pad nz (by decide)) (add.enlarge (by decide) (by decide))
    (pad tag (by decide)) (pad value (by decide)) (pad tag (by decide)) hit

end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericTail
