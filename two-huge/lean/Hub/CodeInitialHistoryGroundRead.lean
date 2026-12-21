import Hub.CodeSitePowerShortJoin
import Hub.CodeInitialHistoryDecisionRun
import Hub.CodeInitialListingGraphRows
import Hub.CodeSetFacts
import Hub.CodeSitePowerShortCandidate
import Hub.CodeSitePowerShortEarlier
import Hub.CodeInitialExclusionPick
import Hub.CodeSitePowerCommonRead

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeInitialHistoryGroundRead
section


/-! # Reading a checked comparison in a short history

Open the forced link, then read its ground pair from the comparison
table. Check uniqueness identifies the coordinates. The comparison
itself says every common extension covers its second endpoint, exactly
the assertion tested by the selector at this head.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Power.Recode.Common
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_ex depth_rename)
open Order.Compose (Hit Goal done bounded)
open Force (Pf K Site get ap pad carry comp edge carryEdge carryValid)
open Atoms.EqLogic (eqAt memAt carryEq carryActive)
open Foundation (carryMem)
open Decide
open Measure.Pinned (targetSite)
open Prepared.Bearing.HeadSite (expanded)
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {w : Site n} {f : Fin n → Fin m} {Ω : List (HF.Formula 1)}
  {U W M x y c p j q a l H s t r v u θ β : Fin n} {α : Fin 19 → Fin n}
local notation "op" => VonNeumannArithmetic.ordered

open Order.Compose (small)
open Transversal (assigned assignedMap assignedSize)
open private Line.rename_and Line.rename_ex Line.rename_comp
  from Hub.ClassCost
open private Union.opening from Hub.CodeSiteRankUnionProjectionRow
variable {b g z h i σ j' : Fin n}

open GraphKit.Orders (carrierF edgeF cutF relationF)
open Prepared.Bearing.HeadSite.PinBuild (readCarrier rawOfMember)
open Prepared.Bearing.HeadSite.Five (cutOrder)
open private LowTag.Cut.readEdge from Hub.CodeJointLowCut
variable {C R κ N X D B T : Fin n}

open QuotientRows (Names cost)
open HeadForcing.Dependent (Link History)
open HeadForcing.Dependent.Transition (GoodAt StepAt)
open HeadForcing.Dependent.Transition.Short (Admits Arc Earlier issue CheckedMoves)
open GraphCollect.Assemble.Gap.Early.Index.DC.First (chainJoin)
open Force (checkAt)
variable {Y : Fin n}

open Order.Compose (raw depthRaw level)
open Q5Bounds.Frontend.SetProof.Order (extra)
open GroundRules (Ready Rule)
open Prepared.Bearing.HeadSite.Five.Mixing (spec)
open GraphKit.Orders (inLevelF regularF)
open HeadForcing.Dependent.Transition (carryHistory carryPrefix)

open HeadForcing.Dependent.Transition.Short (Rules Read sameMap)
open GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion (SiteAt)
open MixedHistory
open MixedHistory.Projected (Image Reading Reach Secures)
variable {δ₀ F₀ G E L K₀ F k J : Fin n}

namespace GeneralMix

open HeadForcing.Dependent.Transition (validStep prefixArgs pairAt)
open HeadForcing.Dependent.Transition.Short (linkSlots carryLink openLink)
open HeadForcing.Dependent.Transition.Short.Inject (pairRename)
open HeadForcing.Dependent.Transition.Short.Tight (coordinates)
open private MixedHistory.Projected.transfer from Hub.CodeInitialHistoryDecisionRun
open private lower from Hub.CodeSiteBuildRows
open GraphCollect.Assemble.Gap.Early.Index.DC.First
open Greatest.Permutation (cite)
attribute [local irreducible] checkAt

variable {A : QuotientRows.Args n} {I : Fin n}

private theorem arcCover (a : Arc Γ A.head A.w F₀ A.θ p x y (2^244)) :
    Pf Γ (covers A.w x p y) (2^244+10) := by
  let V := Force.valid (A.w.map Fin.succ) 0
  let X := edge (A.w.map Fin.succ) 0 x.succ
  let P := edge (A.w.map Fin.succ) 0 p.succ
  let Θ := P :: X :: V :: Γ.map (rename Fin.succ)
  have j : Force.extend Fin.succ Γ Θ :=
    fun _ h => .tail _ (.tail _ (.tail _ (List.mem_map_of_mem h)))
  have u := a.below j 0 (get (.tail _ (.tail _ List.mem_cons_self)))
    (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
  exact ((done u).imp.imp.imp.all) ((coversSize ..).trans (by decide))

private theorem checkedLink (a : Reach Γ A p x y e) (R : Rules Γ A.head)
    (N : Read Γ A.head A.w F₀ A.θ B) (same : Pf Γ (Same.allChecks A.head) (2^246+31))
    (vp : Pf Γ (.mem p A.C) 512)
    (cx : Pf Γ (checkAt I x) 2000) (cy : Pf Γ (checkAt J y) 2000)
    (hit : Pf Γ (Link A.head p B I J) d) (smallCost : e ≤ 2^248) :
    Pf Γ .bot (max d limit+29400) := by
  refine pad (openLink (e:=limit) R vp hit ?_) (by unfold limit; omega)
  intro m Δ f k q c vq qp act pair
  refine pad (N (e:=2^248+40000) k q c vq act ?_) (by unfold limit; decide)
  intro r Ξ g l b b' z pr cc row
  have kl := comp k l
  have pp := carry l pair
  rw [pairRename] at pp
  refine pad (HeadForcing.Dependent.Transition.Short.Tight.coordinates (p:=g q) (e:=2^248+10000) (R.map kl) (sameMap kl same)
    (carryValid (w:=A.head.map f) l vq) (carryCheck kl cx) (carryCheck kl cy) (pad cc (by decide)) pr pp ?_) (by decide)
  intro o Ξ₁ u j ex ey
  have all := comp kl j
  have valid := carryValid (w:=A.head.map f) (comp l j) vq
  have refl := ap ((R.O.map all).refl (u (g q))) valid
  have cv := arcCover (A:=A.map (u ∘ g ∘ f)) (p:=u (g q)) (x:=u b) (y:=u b') (F₀:=u (g (f F₀))) (row.map j)
  let P := covers (A.w.map (u ∘ g ∘ f)) (u b) (u (g q)) (u b')
  have i := Force.addContext Ξ₁ P
  have ce := MixedHistory.Projected.transfer (w:=A.w.map (u ∘ g ∘ f))
    (h:=u (g q)) (R.E.map (comp all i)) (Order.extra P ex) (Order.extra P ey)
    (get List.mem_cons_self)
  have qv := carryEdge (w:=A.head.map f) (comp l j) qp
  have fin := Reach.atHead (A:=A.map (u ∘ g ∘ f)) (a.map (comp all i))
    (r:=u (g q)) (h:=u (g q)) (Order.extra P valid) (Order.extra P qv)
    (Order.extra P valid) (pad (Order.extra P refl) (by decide)) ce
  exact pad (cite (Q:=.bot) cv ((coversSize ..).trans (by decide))
    (of_decide_eq_true rfl) fin) (by omega)

theorem start (a : Reach Γ A p x y (2^244)) (R : Rules Γ A.head)
    (N : Read Γ A.head A.w F₀ A.θ B) (same : Pf Γ (Same.allChecks A.head) (2^246+31))
    (vp : Pf Γ (.mem p A.C) 512)
    (cx : Pf Γ (checkAt I x) 2000) (cy : Pf Γ (checkAt J y) 2000)
    (hit : Pf Γ (StepAt A.head p i s I U B T J) d) :
    Pf Γ .bot (max d (max (2^244) limit)+30000) := by
  unfold StepAt validStep HeadForcing.Dependent.Transition.next at hit
  refine pad (HeadForcing.Normal.takeRight (e:=max (2^244) limit+29900)
    R.O vp (by decide +kernel) hit ?_) (by unfold limit; omega)
  intro m Δ f k r vr rp body
  have vr' := pad vr (by decide : 0 ≤ 512)
  refine pad (HeadForcing.Dependent.openBoth (a:=entry (4:Fin 7) 0 6)
    (e:=max (2^244) limit+29800) (R.O.map k) vr' .arrow
    (by decide +kernel) body ?_) (by unfold limit; omega)
  intro o Ξ g l q vq qr link _
  have j := comp k l
  have vq' := pad vq (by decide : 0 ≤ 512)
  have first : Reach Δ (A.map f) r (f x) (f y) (max (2^244) (2^247+14000)+40) :=
    Reach.down (a.map k) (R.O.map k) (carry k vp) vr' rp
  have second : Reach Ξ (A.map (g ∘ f)) q (g (f x)) (g (f y)) _ := Reach.down (A:=A.map (g ∘ f)) (first.map l) (R.O.map j)
    (carry l vr') vq' qr
  erw [linkSlots (w:=A.head.map (g ∘ f))] at link
  have cx' := carryCheck j cx
  have cy' := carryCheck j cy
  exact pad (checkedLink (A:=A.map (g ∘ f)) second (R.map j) (Read.map N j) (sameMap j same)
    vq' cx' cy' link (by decide)) (by unfold limit; omega)

private def prior : HF.Formula 7 :=
  .all ((HF.Formula.mem 0 2).imp (.all ((entry 4 1 0).imp (entry 6 2 0))))

private theorem callPrior {ρ : Fin 7 → Fin n}
    (O : Force.Preorder Γ w) (vp : Pf Γ (Force.valid w p) 512)
    (m : Pf Γ (memAt w p J (ρ 1)) (2^247)) (read : Pf Γ (Link w p (ρ 2) J Y) (2^247))
    (h : Pf Γ (tr p w.carrier w.order ρ prior) 0) :
    Pf Γ (Link w p (ρ 4) (ρ 0) Y) (2^247+12) := by
  unfold prior at h
  have b := everyAt (by decide +kernel) h J
  have pp := ap (O.refl p) vp
  have i : Pf Γ (tr p w.carrier w.order (Fin.cases J ρ) (.mem 0 2)) (2^247) := m
  have r := everyAt (by decide +kernel) (applyAt (by decide +kernel) b vp pp i) Y
  have s : Pf Γ (tr p w.carrier w.order (Fin.cases Y (Fin.cases J ρ))
      (entry 4 1 0)) (2^247) := by
    rw [linkSlots (w:=w)]
    exact read
  have t := applyAt (by decide +kernel) r vp pp s
  rw [linkSlots (w:=w)] at t
  exact pad t (by decide)

theorem before (a : Reach Γ A p x y (2^244)) (R : Rules Γ A.head)
    (N : Read Γ A.head A.w F₀ A.θ B) (same : Pf Γ (Same.allChecks A.head) (2^246+31))
    (vp : Pf Γ (.mem p A.C) 512)
    (cx : Pf Γ (checkAt I x) 2000) (cy : Pf Γ (checkAt Y y) 2000)
    (m : Pf Γ (memAt A.head p J i) (2^246))
    (read : Pf Γ (Link A.head p s J Y) (2^246))
    (hit : Pf Γ (StepAt A.head p i s I U B T D) d) :
    Pf Γ .bot (max d (max (2^244) limit)+31000) := by
  unfold StepAt validStep HeadForcing.Dependent.Transition.next at hit
  refine pad (HeadForcing.Normal.takeRight (e:=max (2^244) limit+30900)
    R.O vp (by decide +kernel) hit ?_) (by unfold limit; omega)
  intro o Δ f k r vr rp body
  have vr' := pad vr (by decide : 0 ≤ 512)
  refine pad (HeadForcing.Normal.takeRight (e:=max (2^244) limit+30800)
    (R.O.map k) vr' (by decide +kernel) body ?_) (by unfold limit; omega)
  intro u Ξ g l q vq qr tail
  have kl := comp k l
  have vq' := pad vq (by decide : 0 ≤ 512)
  refine pad (HeadForcing.Normal.takeRight (e:=max (2^244) limit+30700)
    (R.O.map kl) vq' (by decide +kernel) tail ?_) (by unfold limit; omega)
  intro b Θ h j t vt tq pr
  have all := comp kl j
  have vt' := pad vt (by decide : 0 ≤ 512)
  have first : Reach Δ (A.map f) r (f x) (f y) (max (2^244) (2^247+14000)+40) :=
    Reach.down (a.map k) (R.O.map k) (carry k vp) vr' rp
  have second : Reach Ξ (A.map (g ∘ f)) q (g (f x)) (g (f y))
      (max (max (2^244) (2^247+14000)+40) (2^247+14000)+40) :=
    Reach.down (first.map l) (R.O.map kl) (carry l vr') vq' qr
  let z := h ∘ (g ∘ f)
  have third : Reach Θ (A.map z) t (z x) (z y) _ := Reach.down (A:=A.map z) (second.map j) (R.O.map all) (carry j vq') vt' tq
  let w := A.head.map z
  have rr : Pf Θ (Force.valid w (h (g r))) 512 := carry (comp l j) vr'
  have qq : Pf Θ (Force.valid w (h q)) 512 := carry j vq'
  have pp : Pf Θ (Force.valid w (z p)) 512 := carry all vp
  have tr' := chainJoin (R.O.map all) rr qq vt' tq (carry j qr)
  have tp := chainJoin (R.O.map all) pp rr vt' tr' (carry (comp l j) rp)
  have m' := lower (R.A.map all) pp vt' tp (carryMem all m)
  have read' := descendLink (R.O.map all) pp vt' tp (carryLink all read)
  let ρ : Fin 7 → Fin b := h ∘ (g ∘ (f ∘ Fin.cases I (prefixArgs i s U B T D)))
  have link := callPrior (w:=w) (ρ:=ρ) (J:=z J) (Y:=z Y) (R.O.map all) vt'
    (pad m' (by decide)) (pad read' (by decide)) pr
  exact pad (checkedLink (A:=A.map z) third (R.map all) (Read.map N all) (sameMap all same)
    vt' (carryCheck all cx) (carryCheck all cy) link (by decide)) (by unfold limit; omega)

end GeneralMix

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Power.Recode.Common
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeInitialHistoryGroundRead

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeInitialHistoryMixFire
section



/-! # Projected history rows before the full verifier is installed

The upper site's ground laws already supply composition of steps.
Combine them with its carrier and edge descriptions to run the same
trigger as at the final site. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Power.Recode.Common
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename)
open GraphKit (depth depth_and depth_ex depth_rename)
open Order.Compose (Hit Goal done bounded small level ordOfReg)
open Force (Pf K Site get ap pad carry comp edge carryEdge carryValid)
open Decide
open Measure.Pinned (targetSite)
open Prepared.Bearing.HeadSite (expanded)
open Prepared.Bearing.HeadSite.Five.Mixing (TriggerBasis spec specMap)
open Prepared.Bearing.HeadSite.Five.HistoryTable (atOrdinal)
open GraphKit.Orders (carrierF edgeF cutF relationF stepF regularF)
open private Line.rename_comp from Hub.ClassCost
open private Union.opening from Hub.CodeSiteRankUnionProjectionRow
open private Order.recordFits from Hub.CodeEquationForward
open Greatest.Permutation.Mixed (carryLaw)
open HeadForcing.Dependent.Transition.Short (Admits)
namespace GeneralMix
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {w : Site n} {f : Fin n → Fin m} {Ω : List (HF.Formula 1)}
  {U W M x y c p j q a l H s t r v u θ β : Fin n} {α : Fin 19 → Fin n}
  {b g z h i σ C R κ N X D B T Y G E L K₀ F o : Fin n}

open GraphCollect.Assemble.Gap.Early.Index
open private DC.First.steps from Hub.ForcingGraphFirstFrame
open MixedHistory.Projected (FireData fireAtRecord)

theorem Region.basis (Z : Region Γ w θ H h M) :
    TriggerBasis DC.First.ordLaws Γ h := by
  obtain ⟨j,i⟩ := Z.table.ground
  refine ⟨?_, DC.First.steps, Z.pair, Z.un⟩
  intro p hp
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hp
  have t := i _ (List.mem_map_of_mem (f:=Order.closed 7) hz)
  rw [Order.closed,Line.rename_comp] at t
  rw [closedAtInput,Line.rename_comp]
  rwa [show (fun _ : Fin 1 => h) ∘ (Fin.elim0 : Fin 0 → Fin 1) =
    j ∘ (Fin.elim0 : Fin 0 → Fin 7) from funext fun k => k.elim0]

theorem Region.fireData (Z : Region Γ w θ H h M) :
    FireData Γ w θ H h M :=
  ⟨Z.lo,Z.hi,Z.env,Z.lt,Z.upper.carrier,
    fun i => (Z.map i).upper.readEdge,fun i => (Z.map i).upper.write⟩

attribute [local irreducible] stepF regularF cutF Order.history

theorem generalFire (Z : Region Γ w θ H h M) (law : Order.closed n Order.Change.law ∈ Γ)
    (label : Pf Γ (Order.describes carrierF C θ) 24)
    (lim : Pf Γ (Head.limitAt θ) 0)
    (desc : Pf Γ (spec z M v C w.carrier θ E) 0)
    (vq : Pf Γ (.mem q C) 0) (vx : Pf Γ (Force.valid w x) 0)
    (hit : Pf Γ (entry E q x) 0) (cut : Pf Γ (cutF x θ b) 0)
    (vr : Pf Γ (Force.valid w r) 0)
    (rz : Pf Γ (edge w r z) 0) (rq : Pf Γ (edge w r q) 0)
    (qb : Pf Γ (relationF h q b) 0) :
    Pf Γ (edge w r x) (2^238) := by
  have p := Z.upper.diagonal (r:=r) (pad vr (by decide))
  have l := Union.opening p
  have H' := Z.map l
  have a := carry l lim
  have k := carry l label
  rw [Head.limitAt,Line.rename_comp] at a
  rw [Order.describes,Line.rename_comp,SetArithmetic.two_map] at k
  have d := carry l desc
  have c := carry l cut
  have e := carry l qb
  rw [specMap] at d
  rw [Order.Compose.renCut] at c
  rw [Order.renameRelation] at e
  refine pad (p.elim (p:=edge w r x) (e:=2^237) ?_
    (of_decide_eq_true rfl)) (by decide)
  exact done (fireAtRecord (g:=0) (r:=r.succ) (x:=x.succ) (q:=q.succ) (E:=E.succ)
    H'.basis H'.fireData (carryLaw l law) k a d
    (carry l vq) (carryValid l vx) (carry l hit) c (carryEdge l rz) (carryEdge l rq) e p.opened)

end GeneralMix
end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Power.Recode.Common
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeInitialHistoryMixFire

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeInitialHistoryGroundLevels
section



/-! # Comparing selections across the two local orders

Pass an early relation to the upper level by the identity cut. For
an active pair of rows project a common condition down to the head.
Lifting and two successive unions then give a common extension at
which the two guard tests can be read together.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Power.Recode.Common
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_ex depth_rename)
open Order.Compose (Hit Goal done bounded)
open Force (Pf K Site get ap pad carry comp edge carryEdge carryValid)
open Atoms.EqLogic (eqAt memAt carryEq carryActive)
open Foundation (carryMem)
open Decide
open Measure.Pinned (targetSite)
open Prepared.Bearing.HeadSite (expanded)
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {w : Site n} {f : Fin n → Fin m} {Ω : List (HF.Formula 1)}
  {U W M x y c p j q a l H s t r v u θ β : Fin n} {α : Fin 19 → Fin n}
local notation "op" => VonNeumannArithmetic.ordered

open Order.Compose (small)
open Transversal (assigned assignedMap assignedSize)
open private Line.rename_and Line.rename_ex Line.rename_comp
  from Hub.ClassCost
open private Union.opening from Hub.CodeSiteRankUnionProjectionRow
variable {b g z h i σ j' : Fin n}

open GraphKit.Orders (carrierF edgeF cutF relationF)
open Prepared.Bearing.HeadSite.PinBuild (readCarrier rawOfMember)
open Prepared.Bearing.HeadSite.Five (cutOrder)
open private LowTag.Cut.readEdge from Hub.CodeJointLowCut
variable {C R κ N X D B T : Fin n}

open QuotientRows (Names cost)
open HeadForcing.Dependent (Link History)
open HeadForcing.Dependent.Transition (GoodAt StepAt)
open HeadForcing.Dependent.Transition.Short (Admits Arc Earlier issue CheckedMoves)
open GraphCollect.Assemble.Gap.Early.Index.DC.First (chainJoin)
open Force (checkAt)
variable {Y : Fin n}

open Order.Compose (raw depthRaw level)
open Q5Bounds.Frontend.SetProof.Order (extra)
open GroundRules (Ready Rule)
open Prepared.Bearing.HeadSite.Five.Mixing (spec)
open GraphKit.Orders (inLevelF regularF)
open HeadForcing.Dependent.Transition (carryHistory carryPrefix)

open HeadForcing.Dependent.Transition.Short (Rules Read sameMap)
open GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion (SiteAt)
open MixedHistory
open MixedHistory.Projected (Image Reading Reach Secures)
variable {δ₀ F₀ G E L K₀ F k J : Fin n}

namespace GeneralMix

open Order.Compose (ordOfReg stepCarry unpack regularAt stepSelf renCut renCoord renTest)
open Prepared.Bearing.HeadSite.Five.Mixing (Active Stage TriggerBasis nextStepOf spec specMap)
open Prepared.Bearing.HeadSite.Five.HistoryTable (atOrdinal)
open GraphKit.Orders (stepF coordinateF dep_cut dep_step dep_in dep_con dep_fire)
open Greatest.Permutation (cite)
open private Order.recordFits from Hub.CodeEquationForward
open private Prepared.Bearing.Pin.existsAt from Hub.ForcingMeasureRegistryMap
open private Prepared.Bearing.HeadSite.Five.fixedLow Prepared.Bearing.HeadSite.Five.inRank
  from Hub.CodeSiteChooseFire
open private Decide.NameChild.existsLevel from Hub.CodeFamilyCheckFirst
open private Q5Bounds.Choice.SetForcing.Term.fireF from Q5Bounds.Choice.TermTest
local notation "fires" => Q5Bounds.Choice.SetForcing.Term.fireF
variable {τ δ V I Z o ρ b' q' c' x' : Fin n}
open MixedHistory.Projected (accept assumeStep joinSteps)

theorem Input.lower (h : Input Γ w θ H δ₀ M t C R p D) :
    GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion.PathName.Coverage.Region Γ ⟨C,R,w.names⟩ θ H :=
  ⟨h.zone.lo,h.zone.env,h.zone.pair,h.zone.un,h.base⟩

open Q5Bounds.Frontend.SetProof.Order
open Order.Compose
open Greatest.Permutation.Mixed (carryLaw)
open GraphKit.Orders (dep_relation)
open private LowTag.Cut.identity from Hub.CodeJointLowCut
open Order.Compose.Joint (crossBounds stepUp highLevel)

theorem Input.raiseRelation (h : Input Γ w θ H δ₀ M t C R p D)
    (va : Pf Γ (.mem a C) 512) (vv : Pf Γ (.mem v C) 512)
    (link : Pf Γ (entry R a v) 512) : Pf Γ (relationF δ₀ a v) (2^229+48) := by
  have st := h.zone.upper.diagonal h.live
  have l := Union.opening st
  have k := h.map l
  have q := k.base
  have desc (x : Fin n) (e : Pf Γ (.mem x C) 512) :=
    pad (ap (readCarrier (s:=θ.succ) (B:=C.succ) (pad q.carrier (by decide)) x.succ).1
      (carry l e)) (show 513 ≤ 5318 by decide)
  have lo := Common.headSmall k.zone.lo (pad k.base.carrier (by decide)) (carry l va)
  let P := HF.Formula.mem a.succ H.succ
  have cut := LowTag.Cut.identity (s:=a.succ) (k.cut.map (Force.addContext _ P))
    (get List.mem_cons_self)
  refine st.elim (e:=2^229) ?_ (small (dep_relation ..))
  rw [renameRelation]
  exact done (Common.raiseAt (g:=0) (t:=t.succ) k.zone.lo k.zone.hi k.zone.env k.zone.lt
    k.zone.change st.opened
    (desc a va) (desc v vv) (k.lower.readEdge (carry l link))
    (pad (cut.inlineProof lo) (by decide)))

theorem atHead (h : Input Γ w θ H δ₀ M t C R p D)
    (top : Stage Γ g θ V) (hit : Pf Γ (entry R q r) 512) :
    Pf Γ (stepF g θ q r) (2^228) := by
  have k := h.lower.readEdge hit
  exact pad (atOrdinal h.zone.change (pad (ordOfReg top.frame.reg) (by decide))
    (pad top.history (by decide)) (pad k (by decide))) (by decide)

theorem atTop (h : Input Γ w θ H δ₀ M t C R p D)
    (top : Stage Γ g δ₀ M) (hit : Pf Γ (edge w q r) 512) :
    Pf Γ (stepF g δ₀ q r) (2^228) := by
  have k := h.zone.upper.readEdge hit
  exact pad (atOrdinal h.zone.change (pad (ordOfReg top.frame.reg) (by decide))
    (pad top.history (by decide)) (pad k (by decide))) (by decide)

theorem toHead (h : Input Γ w θ H δ₀ M t C R p D)
    (bot : Stage Γ g θ V) (vq : Pf Γ (.mem q C) 12500)
    (hq : Pf Γ (stepF g θ r q) (2^160)) :
    Pf Γ (.mem r C) (2^200) ∧ Pf Γ (entry R r q) (2^200) := by
  have diag := Order.introduce (bot.history.andI (stepSelf hq) (Order.recordFits g θ r r))
  have val := ap (readCarrier (s:=θ) (B:=C) (pad h.base.carrier (by decide)) r).2 diag
  have rel := Order.introduce (bot.history.andI hq (Order.recordFits g θ r q))
  have low := ap (readCarrier (s:=θ) (B:=C) (pad h.base.carrier (by decide)) q).1 vq
  let P := Order.describes edgeF R θ
  have write := Order.Compose.Joint.Ordinals.writeAt (D:=R) (s:=θ)
    (d:=2^175) (get (u:=P) List.mem_cons_self) (.tail P h.zone.pair)
    (pad (Order.extra P rel) (by decide)) (pad (Order.extra P low) (by decide))
  exact ⟨pad val (by decide),pad (write.inlineProof h.base.order) (by decide)⟩

attribute [local irreducible] stepF cutF regularF spec

open private Order.spec from Hub.CodeSetOrderPairs

private theorem highValid (h : Input Γ w θ H δ₀ M t C R p D)
    (high : Stage Γ g δ₀ M) (ax : Pf Γ (stepF g δ₀ a x) 0) :
    Pf Γ (Force.valid w a) 1024 := by
  have diag := Order.introduce (high.history.andI (stepSelf ax) (Order.recordFits g δ₀ a a))
  have sz : depth carrierF ≤ 420 := (GraphKit.Orders.dep_relation 1 0 0).trans (by decide)
  have k := (Order.spec h.zone.upper.carrier a sz).2
  rw [Order.renameCarrier] at k
  exact pad (ap k diag) (by decide)

private theorem highEdge (h : Input Γ w θ H δ₀ M t C R p D)
    (high : Stage Γ g δ₀ M) (vx : Pf Γ (Force.valid w x) 12500)
    (ax : Pf Γ (stepF g δ₀ a x) 0) :
    Pf Γ (edge w a x) 17000 := by
  have rel := Order.introduce (high.history.andI ax (Order.recordFits g δ₀ a x))
  have sz : depth carrierF ≤ 420 := (GraphKit.Orders.dep_relation 1 0 0).trans (by decide)
  have k := (Order.spec h.zone.upper.carrier x sz).1
  rw [Order.renameCarrier] at k
  exact pad (h.zone.upper.write (pad rel (by decide : _ ≤ 15000))
    (pad (ap k vx) (by decide))) (by decide)

private theorem highTag (h : Input Γ w θ H δ₀ M t C R p D)
    (high : Stage Γ g δ₀ M) (ar : Pf Γ (stepF g δ₀ a r) 0)
    (vr : Pf Γ (.mem r C) 512) (vb : Pf Γ (.mem b C) 512) (rb : Pf Γ (entry R r b) 512) :
    Pf Γ (edge w a b) (2^240) := by
  let P := entry R b b
  have i := Force.addContext Γ P
  have diag := (h.map i).raiseRelation (Order.extra P vb) (Order.extra P vb)
    (get List.mem_cons_self)
  have d := diag.inlineProof (ap (h.rules.O.refl b) vb)
  have rel := h.raiseRelation vr vb rb
  let Q := relationF δ₀ r b
  let L := stepF g δ₀ r b
  have j := Force.addContext Γ Q
  have step := atOrdinal (Greatest.Permutation.Mixed.carryLaw j h.zone.change)
    (pad (ordOfReg (high.map j).frame.reg) (by decide))
    (pad (high.map j).history (by decide)) (x:=r) (y:=b) (get List.mem_cons_self)
  have k := Force.addContext Γ L
  have past := nextStepOf ((h.map k).zone.basis)
    (high.map k) (pad (Order.extra L ar) (by decide)) (p:=b) (get List.mem_cons_self)
  have step' := past.inlineProof (step.inlineProof rel)
  have edge := Order.introduce (high.history.andI step' (Order.recordFits g δ₀ a b))
  exact pad (h.zone.upper.write (pad edge (by decide : _ ≤ 2^239))
    (pad d (by decide))) (by decide)

theorem useHighTag (h : Input Γ w θ H δ₀ M t C R p D)
    (high : Stage Γ g δ₀ M) (ax : Pf Γ (stepF g δ₀ a x) 0)
    (ar : Pf Γ (stepF g δ₀ a r) 0)
    (vr : Pf Γ (.mem r C) 512) (vb : Pf Γ (.mem b C) 512) (rb : Pf Γ (entry R r b) 512)
    (vx : Pf Γ (Force.valid w x) 12500)
    (cov : Pf Γ (covers w x b x') 512) :
    Pf Γ (stepF g δ₀ a x') (2^241) := by
  have va := highValid h high ax
  have xa := highEdge h high vx ax
  have ba := highTag h high ar vr vb rb
  let P := Force.valid w a
  let Q := edge w a x'
  have hit := useCover (Order.extra P cov) (v:=a) (get List.mem_cons_self)
    (Order.extra P xa) (Order.extra P ba)
  have j := Force.addContext Γ Q
  have ans := atTop (q:=a) (r:=x') (h.map j) (high.map j) (get List.mem_cons_self)
  exact pad (ans.inlineProof (hit.inlineProof va)) (by decide)

end GeneralMix

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Power.Recode.Common
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeInitialHistoryGroundLevels

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeInitialHistoryGroundCompare
section




/-! Two history entries below a common selector can be compared.
The start is treated separately. For other rows compare the two
indices, using functionality if the indices agree. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Power.Recode.Common
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_ex depth_rename)
open Order.Compose (Hit Goal done bounded)
open Force (Pf K Site get ap pad carry comp edge carryEdge carryValid)
open Atoms.EqLogic (eqAt memAt carryEq carryActive)
open Foundation (carryMem)
open Decide
open Measure.Pinned (targetSite)
open Prepared.Bearing.HeadSite (expanded)
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {w : Site n} {f : Fin n → Fin m} {Ω : List (HF.Formula 1)}
  {U W M x y c p j q a l H s t r v u θ β : Fin n} {α : Fin 19 → Fin n}
local notation "op" => VonNeumannArithmetic.ordered

open Order.Compose (small)
open Transversal (assigned assignedMap assignedSize)
open private Line.rename_and Line.rename_ex Line.rename_comp
  from Hub.ClassCost
open private Union.opening from Hub.CodeSiteRankUnionProjectionRow
variable {b g z h i σ j' : Fin n}

open GraphKit.Orders (carrierF edgeF cutF relationF)
open Prepared.Bearing.HeadSite.PinBuild (readCarrier rawOfMember)
open Prepared.Bearing.HeadSite.Five (cutOrder)
open private LowTag.Cut.readEdge from Hub.CodeJointLowCut
variable {C R κ N X D B T : Fin n}

open QuotientRows (Names cost)
open HeadForcing.Dependent (Link History)
open HeadForcing.Dependent.Transition (GoodAt StepAt)
open HeadForcing.Dependent.Transition.Short (Admits Arc Earlier issue CheckedMoves)
open GraphCollect.Assemble.Gap.Early.Index.DC.First (chainJoin)
open Force (checkAt)
variable {Y : Fin n}

open Order.Compose (raw depthRaw level)
open Q5Bounds.Frontend.SetProof.Order (extra)
open GroundRules (Ready Rule)
open Prepared.Bearing.HeadSite.Five.Mixing (spec)
open GraphKit.Orders (inLevelF regularF)
open HeadForcing.Dependent.Transition (carryHistory carryPrefix)

open HeadForcing.Dependent.Transition.Short (Rules Read sameMap)
open GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion (SiteAt)
open MixedHistory
open MixedHistory.Projected (Image Reading Reach Secures)
variable {δ₀ F₀ G E L K₀ F k J : Fin n}

namespace GeneralMix

open HeadForcing.Dependent.Transition (refineHistory)
open Greatest.Permutation (cite)
open Q5Bounds.Theory (ordinalFormula)
open Order.Compose (ordinalDown)
open private MixedHistory.Projected.shiftCheck MixedHistory.Projected.withReading
  from Hub.CodeInitialHistoryDecisionRun
open private MixedHistory.Projected.casesAt from Hub.CodeInitialHistoryDecisionRun
attribute [local irreducible] checkAt Q5Bounds.Choice.SetForcing.Atomic.translate
variable {δ τ V I Z o ρ b' q' c' x' : Fin n}

theorem State.readAt (h : State Γ w θ H δ₀ M t C R p X D F₀ B T i a s v K₀ L G F E z)
    (vr : Pf Γ (.mem r C) 512) (rq : Pf Γ (entry R r q) 512)
    (hit : Pf Γ (entry E q x) e)
    (initial : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      Pf Δ (.eq (f t) (f x)) 0 → Pf Δ (checkAt (f D) (f x)) 512 → Pf Δ .bot d)
    (past : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ j J Y, Reading Δ ⟨f C,f R,f (w.names)⟩ (f i) (f v) (f s) (f r) j J (f x) Y →
      Pf Δ .bot d) :
    Pf Γ .bot (max e (max d (2^240))+65000) := by
  refine pad (h.inspect (d:=max d (2^240)+12) hit ?_ ?_) (by omega)
  · intro m Δ f j _ tx
    let P := checkAt (f D) (f x)
    have ck := MixedHistory.Projected.shiftCheck (h.query.zone.env.ground.equality.map j) tx
      (pad (carryCheck j h.query.point) (by decide))
    have ans := initial (comp j (Force.addContext Δ P)) (Order.extra P tx) (get List.mem_cons_self)
    exact pad (cite ck ((checkDepth ..).trans (by decide)) (of_decide_eq_true rfl) ans) (by omega)
  intro m Δ f j b k c J Y law
  refine pad (MixedHistory.Projected.withReading (d:=d) (A:=(⟨C,R,θ,w,θ,θ,θ⟩ : QuotientRows.Args n).map f)
    (h.query.rules.O.map j)
    (r:=f r) (q:=f q) (carry j vr) (carry j rq) law ?_ (carry j h.live)) (by omega)
  intro l Ξ g e' u'
  exact past (comp j e') (g b) (g J) (g Y) u'

private theorem starting (h : State Γ w θ H δ₀ M t C R p X D F₀ B T i a s v K₀ L G F E z)
    (vr : Pf Γ (.mem r C) 512)
    (l : Reading Γ ⟨C,R,w.names⟩ i v s r j J x Y)
    (c : Pf Γ (checkAt D x') 512)
    (go : Reach Γ ⟨C,R,θ,w,θ,θ,θ⟩ r x x' (2^244)) :
    Pf Γ .bot (max (2^244) limit+30000) := by
  have rules' := h.query.rules
  have same := h.query.same
  have law := l.stepAt rules' h.live vr h.checked h.good
  exact pad (start go rules' h.read same vr (pad l.value (by decide))
    (pad c (by decide)) law) (by unfold limit; omega)

private theorem preceding (h : State Γ w θ H δ₀ M t C R p X D F₀ B T i a s v K₀ L G F E z)
    (vr : Pf Γ (.mem r C) 512)
    (l : Reading Γ ⟨C,R,w.names⟩ i v s r j J x Y)
    (r' : Reading Γ ⟨C,R,w.names⟩ i v s r k I x' Z)
    (jk : Pf Γ (.mem j k) 0)
    (go : Reach Γ ⟨C,R,θ,w,θ,θ,θ⟩ r x' x (2^244)) :
    Pf Γ .bot (max (2^244) limit+31000) := by
  have rules' := h.query.rules
  have same := h.query.same
  have law := r'.stepAt rules' h.live vr h.checked h.good
  have act := Decide.Graph.realiseAt (⟨C,R,w.names⟩ : Site n) r rules'.E rules'.pair
    rules'.zero rules'.uniq r'.index (pad jk (by decide)) l.index
  have m := childMember rules'.A vr act
  exact pad (before go rules' h.read same vr (pad r'.value (by decide))
    (pad l.value (by decide)) (pad m (by decide)) (pad l.link (by decide)) law)
    (by unfold limit; omega)

private theorem duplicate (h : State Γ w θ H δ₀ M t C R p X D F₀ B T i a s v K₀ L G F E z)
    (vr : Pf Γ (.mem r C) 512)
    (l : Reading Γ ⟨C,R,w.names⟩ i v s r j J x Y)
    (r' : Reading Γ ⟨C,R,w.names⟩ i v s r k I x' Z)
    (eq : Pf Γ (.eq j k) 0)
    (go : Reach Γ ⟨C,R,θ,w,θ,θ,θ⟩ r x x' (2^244)) :
    Pf Γ .bot (max (2^244) limit+31000) := by
  let P := checkAt J k
  have i' := Force.addContext Γ P
  have hj := h.map i'
  have rules' := hj.query.rules
  have same := hj.query.same
  have law := refineHistory rules'.O hj.live (Order.extra P vr)
    (pad (Order.extra P l.below) (by decide)) hj.history
  have a := Records.agree (j:=k) (J:=J) rules' same (Order.extra P vr)
    (pad law (by decide)) (get List.mem_cons_self) (Order.extra P r'.index)
    (Order.extra P l.value) (Order.extra P r'.value)
    (Order.extra P l.link) (Order.extra P r'.link)
  have ck := MixedHistory.Projected.shiftCheck h.query.zone.env.ground.equality eq l.index
  have b := a.inlineProof ck
  exact pad (Reach.identical go (h.query.rules)
    vr b) (by unfold limit; omega)

private theorem atTwo (h : State Γ w θ H δ₀ M t C R p X D F₀ B T i a s v K₀ L G F E z)
    (vr : Pf Γ (.mem r C) 512)
    (l : Reading Γ ⟨C,R,w.names⟩ i v s r j J x Y)
    (r' : Reading Γ ⟨C,R,w.names⟩ i v s r k I x' Z)
    (lr : Reach Γ ⟨C,R,θ,w,θ,θ,θ⟩ r x x' (2^244))
    (rl : Reach Γ ⟨C,R,θ,w,θ,θ,θ⟩ r x' x (2^244)) :
    Pf Γ .bot (max (2^244) limit+32000) := by
  have ord := ordinalDown (Order.Compose.ordOfReg h.query.zone.lo.reg) h.length
  have u := Force.addContext Γ (ordinalFormula i)
  refine pad (cite (Q:=.bot) ord (of_decide_eq_true rfl) (of_decide_eq_true rfl)
    (MixedHistory.Projected.casesAt (d:=max (2^244) limit+31000) (i:=i) (j:=j) (k:=k)
      (h.map u).query.zone.env (get List.mem_cons_self)
      (Order.extra _ l.member) (Order.extra _ r'.member) ?_ ?_ ?_)) (by unfold limit; omega)
  · intro Δ b a'
    have v := comp u b
    exact preceding (h.map v) (carry v vr) (l.map v) (r'.map v) a' (rl.map v)
  · intro Δ b a'
    have v := comp u b
    exact preceding (h.map v) (carry v vr) (r'.map v) (l.map v) a' (lr.map v)
  · intro Δ b a'
    have v := comp u b
    exact duplicate (h.map v) (carry v vr) (l.map v) (r'.map v) a' (lr.map v)

private theorem withBase (h : State Γ w θ H δ₀ M t C R p X D F₀ B T i a s v K₀ L G F E z)
    (vr : Pf Γ (.mem r C) 512) (rq : Pf Γ (entry R r q) 512)
    (hit : Pf Γ (entry E q x) e) (tx : Pf Γ (.eq t x') 0) (ck : Pf Γ (checkAt D x') 512)
    (go : Reach Γ ⟨C,R,θ,w,θ,θ,θ⟩ r x x' (2^244)) :
    Pf Γ .bot (max e (max (2^244) limit)+100000) := by
  refine pad (h.readAt (d:=max (2^244) limit+30000) vr rq hit ?_ ?_) (by unfold limit; omega)
  · intro m Δ f j eq _
    have a := (h.map j).query
    have E := a.zone.env.ground.equality
    have eq' := E.trans (E.symm eq) (carry j tx)
    exact pad (Reach.identical (go.map j) (a.rules)
      (carry j vr) eq') (by unfold limit; omega)
  intro m Δ f j b J Y l
  exact starting (h.map j) (carry j vr) l (carryCheck j ck) (go.map j)

private theorem withOrdinary (h : State Γ w θ H δ₀ M t C R p X D F₀ B T i a s v K₀ L G F E z)
    (vr : Pf Γ (.mem r C) 512) (rq : Pf Γ (entry R r q) 512)
    (hit : Pf Γ (entry E q x) e)
    (row : Reading Γ ⟨C,R,w.names⟩ i v s r k I x' Z)
    (lr : Reach Γ ⟨C,R,θ,w,θ,θ,θ⟩ r x x' (2^244))
    (rl : Reach Γ ⟨C,R,θ,w,θ,θ,θ⟩ r x' x (2^244)) :
    Pf Γ .bot (max e (max (2^244) limit)+100000) := by
  refine pad (h.readAt (d:=max (2^244) limit+32000) vr rq hit ?_ ?_) (by unfold limit; omega)
  · intro m Δ f j _ ck
    exact pad (starting (h.map j) (carry j vr) (row.map j) ck (rl.map j)) (by omega)
  intro m Δ f j b J Y l
  exact atTwo (h.map j) (carry j vr) l (row.map j) (lr.map j) (rl.map j)

/-- Two selectors active below a common head always admit a comparison
tag in one direction at a refinement of that head. -/
theorem State.compare (h : State Γ w θ H δ₀ M t C R p X D F₀ B T i a s v K₀ L G F E z)
    (vr : Pf Γ (.mem r C) 512)
    (rq : Pf Γ (entry R r q) 512) (rq' : Pf Γ (entry R r q') 512)
    (first : Pf Γ (entry E q x) e) (second : Pf Γ (entry E q' x') e)
    (lr : Reach Γ ⟨C,R,θ,w,θ,θ,θ⟩ r x x' (2^244))
    (rl : Reach Γ ⟨C,R,θ,w,θ,θ,θ⟩ r x' x (2^244)) :
    Pf Γ .bot (max e (max (2^244) limit)+170000) := by
  refine pad (h.readAt (d:=max e (max (2^244) limit)+100000) vr rq' second ?_ ?_)
    (by unfold limit; omega)
  · intro m Δ f j tx ck
    exact withBase (h.map j) (carry j vr) (carry j rq) (carry j first) tx ck (lr.map j)
  intro m Δ f j b J Y row
  exact withOrdinary (h.map j) (carry j vr) (carry j rq) (carry j first) row
    (lr.map j) (rl.map j)

open Order.Compose (ordOfReg stepCarry unpack regularAt stepSelf renCut renCoord renTest)
open Prepared.Bearing.HeadSite.Five.Mixing (Active Stage TriggerBasis nextStepOf spec specMap)
open Prepared.Bearing.HeadSite.Five.HistoryTable (atOrdinal)
open GraphKit.Orders (stepF coordinateF dep_cut dep_step dep_in dep_con dep_fire)
open private Order.recordFits from Hub.CodeEquationForward
open private Prepared.Bearing.Pin.existsAt from Hub.ForcingMeasureRegistryMap
open private Prepared.Bearing.HeadSite.Five.fixedLow Prepared.Bearing.HeadSite.Five.inRank
  from Hub.CodeSiteChooseFire
open private Decide.NameChild.existsLevel from Hub.CodeFamilyCheckFirst
open private Q5Bounds.Choice.SetForcing.Term.fireF from Q5Bounds.Choice.TermTest
local notation "fires" => Q5Bounds.Choice.SetForcing.Term.fireF
open MixedHistory.Projected (Levels agreeRows doubleLift accept assumeStep joinSteps)

/-- Equality of outputs for two guards at the same coordinate. -/
def AgreementAt : Prop :=
  ∀ {n} {Γ : List (HF.Formula n)} {w : Site n}
    {θ H δ₀ M t C R p X D F₀ B T i a s v K₀ L G F E z},
    State Γ w θ H δ₀ M t C R p X D F₀ B T i a s v K₀ L G F E z →
      ∀ g τ b, Stage Γ g δ₀ M → Pf Γ (.mem τ δ₀) 0 → Pf Γ (coordinateF τ) 0 →
        Pf Γ (Order.Compose.test g z τ b) 0 →
        ∀ j c c' q x q' x', Active Γ g C w.carrier θ E τ b j c q x →
          Active Γ g C w.carrier θ E τ b j c' q' x' → Pf Γ (.eq c c') (limit+2^242)

open Prepared.Bearing.HeadSite.Five.Mixing (withCutAt)
open private Union.single from Hub.CodeSiteRankPowerEntry
variable {μ u' a' : Fin n}
attribute [local irreducible] stepF cutF regularF spec

private theorem denyLater (a : Input Γ w θ H δ₀ M t C R p D)
    (h : Levels Γ g θ τ δ₀ μ V M z b l r)
    (left : Active Γ g C w.carrier θ E τ b j c q x)
    (right : Active Γ g C w.carrier θ E τ b j c' q' x')
    (no : Pf Γ ((HF.Formula.eq c c').imp .bot) 96)
    (vr : Pf Γ (.mem s C) 512) (vh : Pf Γ (.mem u' C) 512)
    (sh : Pf Γ (entry R s u') 512)
    (cov : Pf Γ (covers w x u' x') 512)
    (ax : Pf Γ (stepF g δ₀ a' x) 0)
    (ab : Pf Γ (stepF g δ₀ a' b) 0)
    (as' : Pf Γ (stepF g δ₀ a' s) 0) :
    Pf Γ .bot (2^243+1) := by
  have ay := useHighTag a h.top ax as' vr vh sh left.image cov
  have eq := agreeRows a.zone.basis h.middle h.top h.late h.coord
    h.diag ab (pad ax (by decide)) ay left.firing right.firing
  exact pad (ap no eq) (by decide)

private theorem denySteps (a : Input Γ w θ H δ₀ M t C R p D)
    (h : Levels Γ g θ τ δ₀ μ V M z b l r)
    (left : Active Γ g C w.carrier θ E τ b j c q x)
    (right : Active Γ g C w.carrier θ E τ b j c' q' x')
    (no : Pf Γ ((HF.Formula.eq c c').imp .bot) 96)
    (vr : Pf Γ (.mem s C) 512) (sr : Pf Γ (entry R s r) 512)
    (vh : Pf Γ (.mem u' C) 512) (sh : Pf Γ (entry R s u') 512)
    (cov : Pf Γ (covers w x u' x') 512)
    (sx : Pf Γ (cutF x τ Z) 0) (low : Pf Γ (stepF g τ b Z) (2^233)) :
    Pf Γ .bot (2^243+1000) := by
  have self := ap ((a.zone.table.pre w.names).refl x) left.image
  let P := edge w x x
  have i := Force.addContext Γ P
  have top := atTop (q:=x) (r:=x) (a.map i) (h.map i).top (get List.mem_cons_self)
  have xx := top.inlineProof self
  have head := atHead a h.low sr
  refine pad (assumeStep (e:=2^243+900) xx ?_) (by decide)
  intro Δ k xx'
  refine pad (assumeStep (e:=2^243+800) (stepCarry k head) ?_) (by decide)
  intro Ξ j sr'
  have kj := comp k j
  refine pad (assumeStep (e:=2^243+700) (stepCarry kj low) ?_) (by decide)
  intro Θ u low'
  have e := comp kj u
  have v' := h.map e
  have a₀ := a.map e
  have c₀ := carry e sx
  rw [renCut] at c₀
  refine pad (doubleLift (d:=2^243+1) a₀.zone.env a₀.zone.pair a₀.zone.un
    a₀.zone.basis v'.low v'.middle v'.top v'.early v'.late
    v'.diag (stepCarry u sr') v'.first (stepCarry (comp j u) xx') low' c₀ ?_) (by decide)
  intro m Λ f m' z' zx zb zs
  have all := comp e m'
  exact denyLater (s:=f s) (u':=f u') (a':=z') (a.map all) (h.map all)
    (left.map all) (right.map all) (carry all no) (carry all vr) (carry all vh)
    (carry all sh) (carry all cov) zx zb zs

private theorem noTag (s₀ : State Γ w θ H δ₀ M t C R p X D F₀ B T i a s v K₀ L G F E z)
    (h : Levels Γ g θ τ δ₀ μ V M z b l r)
    (left : Active Γ g C w.carrier θ E τ b j c q x)
    (right : Active Γ g C w.carrier θ E τ b j c' q' x')
    (no : Pf Γ ((HF.Formula.eq c c').imp .bot) 96) :
    Reach Γ ⟨C,R,θ,w,θ,θ,θ⟩ r x x' (2^244) := by
  intro m Δ f k t' u' vt tr vu tu cov
  have act := left.map k
  refine pad ((s₀.map k).admitsAt (q:=f q) (x:=f x) (d:=2^243+2^239)
    act.linked ?_) (by decide)
  intro n' Ξ g' j' adm
  have e := comp k j'
  have b' := h.map e
  have v' := Prepared.Bearing.Pin.existsAt b'.top.ground (pad b'.middle.regular (by decide))
    (pad b'.top.regular (by decide)) (pad b'.late (by decide)) (g' (f x))
  refine pad (withCutAt (Q:=.bot) (d:=2^243+1000) v' (of_decide_eq_true rfl) ?_) (by decide)
  intro o Λ g'' l' d' cut
  have j := comp j' l'
  have all := comp k j
  have levels := h.map all
  have w := s₀.map all
  have a' := left.map all
  have bx := levels.below w.query.zone.env
    w.query.zone.basis
    (pad w.query.base.carrier (by decide)) w.query.base.limit w.query.zone.upper.carrier w.query.zone.change
    (fun hit => atHead w.query levels.low hit) w.spec a' (Admits.map adm l') cut
  exact denySteps (s:=g'' (g' t')) (u':=g'' (g' u')) w.query levels a' (right.map all)
    (carry all no) (carry j vt) (carry j tr) (carry j vu) (carry j tu)
    (carry j cov) cut bx

private theorem dispute (s₀ : State Γ w θ H δ₀ M t C R p X D F₀ B T i a s v K₀ L G F E z)
    (h : Levels Γ g θ τ δ₀ μ V M z b l r)
    (left : Active Γ g C w.carrier θ E τ b j c q x)
    (right : Active Γ g C w.carrier θ E τ b j c' q' x')
    (no : Pf Γ ((HF.Formula.eq c c').imp .bot) 0) :
    Pf Γ .bot (limit+180000) := by
  have a₀ := s₀.query
  let P := HF.Formula.eq c' c
  have flip : Pf Γ (P.imp .bot) 96 := by
    have eq : Pf (P :: Γ) P 0 := get List.mem_cons_self
    have yes := (a₀.zone.env.ground.equality.push P).symm eq
    exact (ap (Order.extra P no) yes).impI.enlarge (of_decide_eq_true rfl) (by decide)
  obtain ⟨vr,rq⟩ := toHead a₀ h.low left.selector (pad (h.project (pad a₀.base.carrier (by decide)) left) (by decide))
  have rr := (toHead a₀ h.low right.selector (pad (h.project (pad a₀.base.carrier (by decide)) right) (by decide))).2
  let A := HF.Formula.mem r C
  let L := entry R r q
  let R' := entry R r q'
  have k := comp (Force.addContext Γ A)
    (comp (Force.addContext _ L) (Force.addContext _ R'))
  have st := s₀.map k
  have v₀ := h.map k
  have l₀ := left.map k
  have r₀ := right.map k
  have out := st.compare (r:=r) (q:=q) (q':=q') (x:=x) (x':=x')
    (get (.tail _ (.tail _ List.mem_cons_self))) (get (.tail _ List.mem_cons_self))
    (get List.mem_cons_self) l₀.linked r₀.linked
    (noTag st v₀ l₀ r₀ (pad (carry k no) (by decide))) (noTag st v₀ r₀ l₀ (carry k flip))
  have one := cite (Q:=.bot) (Order.extra L (Order.extra A rr))
    (of_decide_eq_true rfl) (of_decide_eq_true rfl) out
  have two := cite (Q:=.bot) (Order.extra A rq) (of_decide_eq_true rfl)
    (of_decide_eq_true rfl) one
  exact pad (cite vr (of_decide_eq_true rfl) (of_decide_eq_true rfl) two)
    (by unfold limit; omega)

private theorem withTest (s₀ : State Γ w θ H δ₀ M t C R p X D F₀ B T i a s v K₀ L G F E z)
    (lo : Stage Γ g θ μ) (mid : Stage Γ g τ V) (high : Stage Γ g δ₀ M)
    (st : Pf Γ (.mem θ τ) 0) (lt : Pf Γ (.mem τ δ₀) 0)
    (co : Pf Γ (coordinateF τ) 0) (sl : Pf Γ (cutF b θ r) 0)
    (test : Pf Γ (Order.Compose.test g z τ b) 0)
    (left : Active Γ g C w.carrier θ E τ b j c q x)
    (right : Active Γ g C w.carrier θ E τ b j c' q' x')
    (no : Pf Γ ((HF.Formula.eq c c').imp .bot) 0) :
    Pf Γ .bot (limit+181000) := by
  have h := Hit.mk test (small (Order.Compose.depthTest ..))
  unfold Order.Compose.test at h
  refine pad (Union.single (Q:=.bot) (d:=limit+180900) h (of_decide_eq_true rfl) ?_) (by omega)
  intro Δ k law _
  have step := ((Order.Compose.Joint.historyRow (high.map k).history
    (carry k lt) b.succ 0).left.ap law.right.pf).pf
  refine pad (assumeStep (e:=limit+180800) step ?_) (by unfold limit; omega)
  intro Ξ l' test'
  refine pad (assumeStep (e:=limit+180700) (stepSelf test') ?_) (by unfold limit; omega)
  intro Θ u' diag
  have ck := carry (comp l' u') law.left.pf
  rw [renCut] at ck
  refine pad (accept (e:=limit+180000) ck ((dep_cut ..).trans (by decide)) ?_)
    (by unfold limit; omega)
  intro p' cz
  have all := comp k (comp l' (comp u' p'))
  have st' := carry all st
  have lt' := carry all lt
  have co' := carry all co
  have sl' := carry all sl
  rw [renCoord] at co'
  rw [renCut] at sl'
  have test'' := stepCarry (comp u' p') test'
  have diag' := stepCarry p' diag
  have L : Levels _ g.succ θ.succ τ.succ δ₀.succ μ.succ V.succ M.succ
      z.succ b.succ 0 r.succ := ⟨lo.map all,mid.map all,high.map all,st',lt',co',
        sl',cz,test'',diag'⟩
  exact dispute (s₀.map all) L (left.map all) (right.map all) (carry all no)

private theorem atMiddle (s₀ : State Γ w θ H δ₀ M t C R p X D F₀ B T i a s v K₀ L G F E z)
    (mid : Stage Γ g τ V) (high : Stage Γ g δ₀ M)
    (lt : Pf Γ (.mem τ δ₀) 0) (co : Pf Γ (coordinateF τ) 0)
    (test : Pf Γ (Order.Compose.test g z τ b) 0)
    (left : Active Γ g C w.carrier θ E τ b j c q x)
    (right : Active Γ g C w.carrier θ E τ b j c' q' x')
    (no : Pf Γ ((HF.Formula.eq c c').imp .bot) 0) :
    Pf Γ .bot (limit+2^224) := by
  let P := HF.Formula.mem θ τ
  refine pad (accept (e:=limit+2^223) left.later (of_decide_eq_true rfl) ?_)
    (by unfold limit; omega)
  intro k early
  refine pad ((mid.map k).lower (Q:=.bot) (d:=limit+2^222)
    (η:=θ) (pad (Order.extra P s₀.query.zone.lo.reg) (by decide)) (pad early (by decide))
    (of_decide_eq_true rfl) ?_) (by omega)
  intro m Δ f e Y lo st
  have ke := comp k e
  have c₀ := Prepared.Bearing.Pin.existsAt lo.ground (pad lo.regular (by decide))
    (pad (mid.map ke).regular (by decide)) (pad st (by decide)) (f b)
  refine pad (withCutAt (Q:=.bot) (d:=limit+181000) c₀ (of_decide_eq_true rfl) ?_) (by omega)
  intro o Ξ u b' r sl
  have all := comp ke b'
  have co' := carry all co
  have test' := carry all test
  rw [renCoord] at co'
  rw [Order.Compose.renTest] at test'
  have st' := carry b' st
  exact withTest (s₀.map all) (lo.map b') (mid.map all) (high.map all)
    st' (carry all lt) co' sl test' (left.map all) (right.map all) (carry all no)

theorem agreementAt : AgreementAt := by
  intro n Γ w θ H δ₀ M t C R p X D F₀ B T i a s v K₀ L G F E z h
    g τ b high lt co test j c c' q x q' x' left right
  let N := (HF.Formula.eq c c').imp .bot
  have k := Force.addContext Γ N
  have out : Pf (N :: Γ) .bot (limit+2^224+4000) := by
    refine (high.map k).lower (Q:=.bot) (η:=τ) (d:=limit+2^224)
      (pad (Order.extra N (regularAt co)) (by decide))
      (pad (Order.extra N lt) (by decide)) (of_decide_eq_true rfl) ?_
    intro m Δ f r V mid time
    have all := comp k r
    have s := carry all co
    have t' := carry all test
    rw [renCoord] at s
    rw [Order.Compose.renTest] at t'
    exact atMiddle (h.map all) mid (high.map all) time s t'
      (left.map all) (right.map all) (get (r _ List.mem_cons_self))
  exact out.impI.classical.enlarge (of_decide_eq_true rfl) (by unfold limit; omega)

open GraphKit.Orders (dep_relation)
open Order.Compose (renRaw renIn)
open private Order.spec from Hub.CodeSetOrderPairs
attribute [local irreducible] Order.history Order.Compose.raw

private theorem atRecord
    (h : State Γ w θ H δ₀ M t C R p X D F₀ B T i a s v K₀ L G F E z)
    (old : Pf Γ (Order.Compose.raw z) 0) (rank : Pf Γ (inLevelF z δ₀) 0)
    (rec₀ : Hit Γ (Order.record g δ₀ t t) 0) :
    Pf Γ (Force.valid w z) (limit+2^243) := by
  exact pad (with_facts j keep [reg := h.query.zone.hi.reg, lev := h.query.zone.hi.lev,
      hist := rec₀.left.pf] => by
    have top : Stage _ g δ₀ M :=
      ⟨h.query.zone.env.ground.map j, get reg, get lev, get hist⟩
    have st := h.map j
    have data : MixedHistory.Projected.Meeting _ θ H δ₀ M C w.carrier v E z limit :=
      ⟨st.query.zone.lo,st.query.zone.env,st.query.zone.lt,pad st.query.base.carrier (by decide),
        st.query.zone.change,st.live,st.spec,st.cut,fun k => agreementAt (st.map k)⟩
    have step := data.step top (keep old) (keep rank)
    have result := Order.introduce (top.history.andI step (Order.recordFits g δ₀ z z))
    have sz : depth carrierF ≤ 420 := (dep_relation 1 0 0).trans (by decide)
    have get' := (Order.spec st.query.zone.upper.carrier z sz).2
    rw [Order.renameCarrier] at get'
    exact ap get' result) (by decide)

/-- Synchronize the mixed set with a history for the ambient order and
use its diagonal step to read membership in the high carrier. -/
theorem State.consistent (h : State Γ w θ H δ₀ M t C R p X D F₀ B T i a s v K₀ L G F E z)
    (old : Pf Γ (Order.Compose.raw z) 0) (rank : Pf Γ (inLevelF z δ₀) 0) :
    Pf Γ (Force.valid w z) (limit+2^244) := by
  have q := h.query.zone.upper.diagonal h.query.live
  have j := Union.opening q
  have v' := carry j old
  have r' := carry j rank
  rw [renRaw] at v'
  rw [renIn] at r'
  refine pad (q.elim (p:=Force.valid w z) (e:=limit+2^243)
    ?_ (of_decide_eq_true rfl)) (by decide)
  exact done (atRecord (g:=0) (h.map j) v' r' q.opened)

private theorem compareFixed (h : Input Γ w θ H δ₀ M t C R p D)
    (desc : Pf Γ (spec z M v C w.carrier θ E) 0)
    (vq : Pf Γ (.mem q C) 0) (vx : Pf Γ (Force.valid w x) 0)
    (hit : Pf Γ (entry E q x) 0) (cut : Pf Γ (cutF x θ b) 0)
    (qb : Pf Γ (relationF δ₀ q b) 0) :
    Pf Γ (covers w z q x) (2^238+500) := by
  let W := w.map Fin.succ
  let Δ := edge W 0 q.succ :: edge W 0 z.succ :: Force.valid W 0 :: Γ.map (rename Fin.succ)
  have i : Force.extend Fin.succ Γ Δ := fun _ h =>
    .tail _ (.tail _ (.tail _ (List.mem_map_of_mem h)))
  have d := carry i desc
  have c := carry i cut
  have e := carry i qb
  rw [specMap] at d
  rw [Order.Compose.renCut] at c
  rw [Order.renameRelation] at e
  have u := h.map i
  have a := generalFire (r:=0) (q:=q.succ) (x:=x.succ) (E:=E.succ)
    u.zone u.zone.change (pad u.base.carrier (by decide)) u.base.limit
    d (carry i vq) (carryValid i vx) (carry i hit) c
    (get (.tail _ (.tail _ List.mem_cons_self))) (get (.tail _ List.mem_cons_self))
    (get List.mem_cons_self) e
  exact pad ((done a).imp.imp.imp.all ((coversSize ..).trans (by decide))) (by decide)

private theorem compareAdmitted (h : Input Γ w θ H δ₀ M t C R p D)
    (desc : Pf Γ (spec z M v C w.carrier θ E) 0)
    (vq : Pf Γ (.mem q C) 512) (vx : Pf Γ (Force.valid w x) 512)
    (hit : Pf Γ (entry E q x) (2^240+900))
    (allowed : Admits Γ ⟨C,R,w.names⟩ θ q x 512) :
    Pf Γ (covers w z q x) (2^240+2^239) := by
  obtain ⟨b,cut,vb,link⟩ := allowed
  have rel := h.raiseRelation vq vb link
  exact pad (with_facts i keep [left := vq, right := vx, row := hit, bound := cut, link := rel] =>
    compareFixed (x:=x) (q:=q) (b:=b) (h.map i) (keep desc)
      (get left) (get right) (get row) (get bound) (get link)) (by decide)

theorem State.coversAll (h : State Γ w θ H δ₀ M t C R p X D F₀ B T i a s v K₀ L G F E z) :
    Secures Γ w C E z := by
  intro m Δ f j q x vq vx hit
  let P := covers (w.map f) (f z) q x
  let N := P.imp .bot
  have k := Force.addContext Δ N
  have hn : Pf (N :: Δ) N 0 := get List.mem_cons_self
  have no : Pf (N :: Δ) .bot (max (2^240+900) (2^240+2^239+1) + 2^240) := by
    refine (h.map (comp j k)).admitsAt (q:=q) (x:=x) (Order.extra N hit) ?_
    intro l Ξ g e admissible
    have b := comp k e
    have a := h.map (comp j b)
    have u := carry b hit
    rw [Order.renameEntry] at u
    have ok := compareAdmitted (q:=g q) (x:=g x) a.query a.spec
      (carry b vq) (carryValid b vx) u admissible
    have p := carry e hn
    unfold N P at p
    rw [rename,coversMap] at p
    exact ap p ok
  have sm : depth P ≤ 90 := coversSize ..
  refine no.impI.classical.enlarge ?_ (by decide)
  simp only [N,price,depth,K]
  omega

end GeneralMix

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Power.Recode.Common
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeInitialHistoryGroundCompare

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeInitialHistoryGroundKeys
section




/-! # Bounded keys at the head stage

Both components of an old key are already below θ. The first belongs
to an actual earlier index, the second to the carrier at θ. This allows
the mixing lemmas for ordinary support to run in the upper order. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Power.Recode.Common
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open Order.Compose (Hit inOfMem memOfIn ordOfReg level)
open Force (Pf Site get pad carry comp)
open GraphKit.Orders (carrierF regularF inLevelF)
open Prepared.Bearing.HeadSite.PinBuild (rawOfMember)
open GroundRules (Ready)
open MixedHistory
open MixedHistory.Projected (supportRules)

variable {n : Nat} {Γ : List (HF.Formula n)}
  {w : Site n} {M x p j q a H s t r v θ : Fin n}
  {z i C R X D B T Y δ₀ F₀ G E L K₀ F k J : Fin n}
local notation "op" => VonNeumannArithmetic.ordered

namespace GeneralMix

open private Prepared.Bearing.HeadSite.Five.inRank
  from Hub.CodeSiteChooseFire
open private MixedHistory.Records.smallPair
  from Hub.CodeSitePowerShortCandidate
open Prepared.Bearing.HeadSite.Five.Mixing (Keyed commonOfKeys SupportData mixedRawAt mixedRank)

private theorem State.keyRank (h : State Γ w θ H δ₀ M t C R p X D F₀ B T i a s v K₀ L G F E z)
    (f : Hit Γ (Records.fields ⟨C,R,θ,w,θ,θ,θ⟩ i v s r j q k x J Y) 0) :
    Pf Γ (inLevelF k θ) (2^140) := by
  unfold Records.fields at f
  have atI : Pf Γ (.mem j i) 72 := f.right.right.left.pf
  have lo := h.query.zone.lo
  have jθ := Order.Compose.trans (ordOfReg lo.reg) h.length atI
  have mj := memOfIn lo.layer.unif lo.lev (lo.layer.contains jθ)
  let P := HF.Formula.mem q C
  have hq : Pf Γ P 96 := f.right.right.right.left.pf
  have rank := Prepared.Bearing.HeadSite.Five.inRank (D:=C) (s:=θ) (y:=q)
    (pad (Order.extra P h.query.base.carrier) (by decide)) (get List.mem_cons_self)
  have mq := memOfIn lo.layer.unif lo.lev (rank.inlineProof hq)
  have pair : Pf Γ (op j q k) 24 := f.left.pf
  have mk : Pf Γ (.mem k H) (2^125+48) := by
    refine Atoms.Equation.openOne (q:=.mem k H) (e:=2^125) h.query.rules.zero
      (of_decide_eq_true rfl) (of_decide_eq_true rfl) ?_
    intro Δ l e
    have po : Pf Δ (op j.succ q.succ k.succ) 24 := carry l pair
    exact MixedHistory.Records.smallPair (lo.map l) (Decide.Graph.carryPair l h.query.zone.pair) e
      (pad (carry l mj) (by decide)) (pad (carry l mq) (by decide)) (pad po (by decide))
  exact pad (inOfMem lo.lev mk) (by decide)

theorem State.keyed (h : State Γ w θ H δ₀ M t C R p X D F₀ B T i a s v K₀ L G F E z) :
    Keyed Γ θ G E t := by
  intro m Δ f j q x tag d first past
  have eq := h.query.zone.env.ground.equality.map j
  refine pad ((h.image.map j).split (d:=d+17000) eq tag ?_ ?_) (by omega)
  · intro l Ξ g a _ same
    exact pad (first a same) (by omega)
  intro l Ξ g a n' k _ row
  have e := comp j a
  refine pad ((h.table.map e).entryAt (e:=d) (eq.map a)
    (k:=k) (x:=g x) (pad row (by decide)) ?_) (by omega)
  intro o Λ b r y' z' q' w' h' law
  have c := comp e r
  have rank := (h.map c).keyRank law
  have val : Pf Λ (entry (b (g (f G))) (b k) (b (g x))) 0 := carry r row
  exact past (comp a r) (b k) (pad rank (by decide)) (pad val (by decide))

theorem State.rawAt (h : State Γ w θ H δ₀ M t C R p X D F₀ B T i a s v K₀ L G F E z)
    (paid : Ready Γ supportRules) :
    Pf Γ (Order.Compose.raw z) (2^247+2^245) := by
  have fn := h.table.functional h.query.rules h.query.same h.live h.history
  have keys : Keyed Γ θ G E t := h.keyed
  exact pad (with_facts e keep [upper := h.query.zone.upper.carrier, live := h.query.live,
      member := h.live, func := fn] =>
    let u := h.map e
    let k : SupportData _ C w.carrier θ θ δ₀ :=
      ⟨u.query.zone.env,pad u.query.base.carrier (by decide),get upper,.inr rfl⟩
    let c : Prepared.Bearing.HeadSite.Five.Mixing.Common _ C w.carrier θ E :=
      commonOfKeys (G:=G) (t:=t) (paid.map e) k u.query.zone.pair
        (get func) (get live) (Keyed.map keys e)
    let old := rawOfMember (p:=v) k.source (get member)
    with_facts j put [prior := old.pf] =>
      let k' := k.map j
      mixedRawAt k'.laws k'.source k'.target (put (keep h.spec))
        ⟨get prior,old.size⟩ (c.map j))
    (by decide)

theorem State.rankAt (h : State Γ w θ H δ₀ M t C R p X D F₀ B T i a s v K₀ L G F E z)
    (old : Pf Γ (Order.Compose.raw z) 0) : Pf Γ (inLevelF z δ₀) (2^110) := by
  exact pad (with_facts i keep [reg := h.query.zone.hi.reg, lev := h.query.zone.hi.lev] =>
    mixedRank (δ:=δ₀) (V:=M) (h.query.zone.env.ground.map i)
      (get reg) (get lev) (keep h.spec) (keep old)) (by decide)

end GeneralMix

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Power.Recode.Common
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeInitialHistoryGroundKeys

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeInitialHistoryMixEarlierPost
section





/-! # Writing the comparisons of a mixed lower bound

An arc for a covered entry is witnessed by the mixed lower bound itself.
The arc to the starting condition follows by transitivity. -/
set_option pp.maxSteps 2500
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Power.Recode.Common.GeneralMix
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename two three)
open GraphKit (depth depth_rename)
open Force (Pf K Site get pad ap carry comp checkAt edge carryEdge carryValid)
open Atoms.EqLogic (eqAt memAt carryEq)
open Foundation (carryMem)
open GraphCollect.Assemble.Gap.Early.Index.DC.First
open Decide (carryCheck)
open GraphKit.Orders (cutF)
open HeadForcing HeadForcing.Dependent HeadForcing.Dependent.Transition
open Short (Admits Arc Earlier belowLink carryLink)
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {w : Site n} {f : Fin n → Fin m} {A : QuotientRows.Args n}
  {p q z s i x j J X Y Z R B F T t b y a r v u : Fin n}

attribute [local irreducible] Q5Bounds.Choice.SetForcing.Atomic.translate checkAt

open private Line.rename_comp from Hub.ClassCost
open Short (Rules Posts)

/-- Retain room for equality transport after publishing the ground pair. -/
private theorem linkAt (post : Posts Γ w p R x y) (C : Rules Γ w)
    (vp : Pf Γ (Force.valid w p) 512) (ca : Pf Γ (checkAt a x) 512)
    (cb : Pf Γ (checkAt b y) 512) : Pf Γ (Link w p R a b) ((2^248+2^247+2^241)) := by
  have sz : depth (Link w p R a b) ≤ 256 :=
    (Source.Forcing.Realize.Critical.forceDepth (entry (0:Fin 3) 1 2) p
      w.carrier w.order (three R a b)).trans (by decide +kernel)
  refine pad (Atoms.Equation.openOne (e:=(2^248+2^247+2^241)-48) (Order.makePairs C.pair x y)
    (of_decide_eq_true rfl) sz ?_) (by decide)
  intro Δ j pr
  refine pad (withCheck (d:=(2^248+2^247+2^241)-96) (C.checks.map j) 0
    (Order.room ((depth_rename ..).le.trans (sz.trans (by decide)))) ?_) (by decide)
  intro l Θ g k c cc
  rw [Line.rename_comp]
  unfold Link tr
  rw [Hierarchy.FirstHead.renameAtomic,SetArithmetic.three_map]
  have jk := comp j k
  have v := carryValid jk vp
  have pair : Pf Θ (VonNeumannArithmetic.ordered (g x.succ) (g y.succ) (g 0)) 0 := carry k pr
  have u := post jk (g 0) c pair cc
  have D := C.map jk
  have checked := Short.Inject.checkPair D.A D.E D.O D.pair D.zero D.uniq v
    (carryCheck jk ca) (carryCheck jk cb) (pad cc (by decide)) (pad pair (by decide))
  exact pad (HeadForcing.Dependent.Transition.link D.A D.O v checked (Decide.childMember D.A v u)) (by decide)

theorem startLink (C : Short.Rules Γ A.head) (high : Force.Preorder Γ A.w)
    (write : Short.Write Γ A.head A.w F A.θ B) (cone : Short.Cone Γ A.w y F)
    (vy : Pf Γ (Force.valid A.w y) 512) (vp : Pf Γ (Force.valid A.head p) 512)
    (cy : Pf Γ (cutF y A.θ p) 512) (ct : Pf Γ (checkAt t y) 512)
    (vq : Pf Γ (Force.valid A.head q) 512)
    (qp : Pf Γ (edge A.head q p) (2^239+18))
    (vz : Pf Γ (Force.valid A.w z) 512) (zf : Pf Γ (.mem z F) 512)
    (zy : Pf Γ (edge A.w z y) (2^244))
    (cz : Pf Γ (cutF z A.θ q) 512) (chk : Pf Γ (checkAt Z z) 512) :
    Pf Γ (Link A.head q B Z t) (2^249) := by
  let P : HF.Formula n := .mem y F
  have k := Force.addContext Γ P
  have arc : Arc (P::Γ) A.head A.w F A.θ q z y (2^248+1000000) := by
    refine ⟨Order.extra P zf, get List.mem_cons_self,
      ⟨q,Order.extra P cz,Order.extra P vq,Order.extra P (pad (ap (C.O.refl q) vq) (by decide))⟩,
      ⟨p,Order.extra P cy,Order.extra P vp,Order.extra P (pad qp (by decide))⟩,?_⟩
    intro m Δ f j r vr rz _
    have kj := comp k j
    exact pad (chainJoin (high.map kj) (carryValid kj vy) (carryValid kj vz)
      vr rz (carryEdge kj zy)) (by decide)
  have post : Posts (P::Γ) A.head q B z y := write k q z y (Order.extra P vq) arc
  have h := linkAt post (C.map k) (Order.extra P vq) (Order.extra P chk) (Order.extra P ct)
  exact pad (h.inlineProof (cone.start high vy)) (by decide)

theorem coveredLink (C : Short.Rules Γ A.head)
    (write : Short.Write Γ A.head A.w F A.θ B)
    (vq : Pf Γ (Force.valid A.head q) 512)
    (vr : Pf Γ (Force.valid A.head r) 512)
    (rq : Pf Γ (edge A.head r q) (2^240))
    (zf : Pf Γ (.mem z F) 512) (cz : Pf Γ (cutF z A.θ q) 512)
    (chk : Pf Γ (checkAt Z z) 512)
    (hx : Pf Γ (.mem x F) 512) (cx : Pf Γ (checkAt Y x) 512)
    (other : Admits Γ A.head A.θ r x (2^239))
    (eq : Pf Γ (eqAt A.head r b Y) 512)
    (cov : Pf Γ (covers A.w z r x) (2^244)) :
    Pf Γ (Link A.head r B Z b) (2^248+2^247+2^241+32) := by
  obtain ⟨p,c,v,l⟩ := other
  have arc : Arc Γ A.head A.w F A.θ r z x (2^248+1000000) := by
    refine ⟨zf,hx,⟨q,cz,vq,pad rq (by decide)⟩,⟨p,c,v,pad l (by decide)⟩,?_⟩
    intro m Δ f k t vt tz tr
    let P := covers (A.w.map f) (f z) (f r) (f x)
    have u := useCover (w:=A.w.map f) (q:=f z) (a:=f r) (s:=f x)
      (get (Γ:=P :: Δ) List.mem_cons_self) (Order.extra P vt)
      (Order.extra P tz) (Order.extra P tr)
    exact pad (u.inlineProof (carry k cov)) (by decide)
  have post : Posts Γ A.head r B z x := write (Force.sameContext Γ) r z x vr arc
  exact pad (MixedHistory.replace C.A vr (pad (ap (C.A.here.refl r Z) vr) (by decide))
    (pad (C.A.symmetry vr eq) (by decide)) (linkAt post C vr chk cx)) (by decide)

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Power.Recode.Common.GeneralMix
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeInitialHistoryMixEarlierPost

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeInitialHistoryMixEarlier
section


/-! # Earlier entries of a mixed history

Read the comparison to the starting condition recorded in the step.
Its ground row identifies an admissible value. The protected history
therefore covers that value, which allows the reverse comparison to
be written at the same refinement. -/
set_option pp.maxSteps 2500
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Power.Recode.Common.GeneralMix
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename two three)
open GraphKit (depth depth_rename)
open Force (Pf K Site get pad ap carry comp checkAt edge carryEdge carryValid)
open Atoms.EqLogic (eqAt memAt carryEq)
open Foundation (carryMem)
open GraphCollect.Assemble.Gap.Early.Index.DC.First
open Decide (carryCheck)
open GraphKit.Orders (cutF)
open HeadForcing HeadForcing.Dependent HeadForcing.Dependent.Transition
open Short (Admits Arc Earlier belowLink carryLink)
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {w : Site n} {f : Fin n → Fin m} {A : QuotientRows.Args n}
  {p q z s i x j J X Y Z R B F T t b y a r v u : Fin n}

attribute [local irreducible] Q5Bounds.Choice.SetForcing.Atomic.translate checkAt

open private MixedHistory.Deny MixedHistory.refute MixedHistory.viaDeny
  from Hub.CodeSitePowerShortEarlier
open private lower from Hub.CodeSiteBuildRows

private theorem linkSize (w : Site n) (p B x y : Fin n) : depth (Link w p B x y) ≤ 1000 :=
  (Source.Forcing.Realize.Critical.forceDepth (entry (0:Fin 3) 1 2) p
    w.carrier w.order (three B x y)).trans (by decide +kernel)

private theorem checked {x' Y' : Fin n}
    (C : Short.Rules Γ A.head) (cone : Short.Cone Γ A.w y F)
    (write : Short.Write Γ A.head A.w F A.θ B)
    (vq : Pf Γ (Force.valid A.head q) 512)
    (vr : Pf Γ (Force.valid A.head r) 512)
    (rq : Pf Γ (edge A.head r q) (2^240))
    (zf : Pf Γ (.mem z F) 512) (cz : Pf Γ (cutF z A.θ q) 512)
    (chk : Pf Γ (checkAt Z z) 512)
    (cover : MixedHistory.Protect Γ A i q s z)
    (hj : Pf Γ (.mem j i) 24) (cj : Pf Γ (checkAt J j) 24)
    (entryAt : Pf Γ (Link A.head r s J b) (2^247))
    (row : Short.Row Γ A.head A.w F A.θ r b t x x' Y Y') :
    Pf Γ (Link A.head r B Z b) (2^248+2^247+2^241+100) := by
  obtain ⟨p,c,v,l⟩ := row.laws.first
  let P := edge A.head r p
  let Q := eqAt A.head r b Y
  let V := Force.valid A.w x
  let Δ := Q :: P :: V :: Γ
  have k : Force.extend id Γ Δ := Atoms.EqLogic.keep fun _ h => .tail _ (.tail _ (.tail _ h))
  have eq : Pf Δ (eqAt A.head r b Y) 512 := get List.mem_cons_self
  have adm : Admits Δ A.head A.θ r x (2^239) :=
    ⟨p,Order.extra Q (Order.extra P (Order.extra V c)),carryValid k v,
      get (.tail _ List.mem_cons_self)⟩
  have v₀ : Pf Δ (Force.valid A.head r) 512 := carryValid k vr
  have h := MixedHistory.replace (C.A.map k) v₀
    (pad (ap ((C.A.map k).here.refl r J) v₀) (by decide)) (pad eq (by decide))
    (carryLink k entryAt)
  let H := Link A.head r s J Y
  have a₀ := Force.addContext Δ H
  have all := comp k a₀
  have cp := Order.extra H (Order.extra Q (Order.extra P (Order.extra V cz)))
  have cv := cover all j J r x Y (carry all hj) (carryCheck all cj)
    (carryValid all vr) (carryEdge all rq) (get (.tail _ (.tail _ (.tail _ List.mem_cons_self))))
    (pad (carryCheck all row.ca) (by decide)) (adm.map a₀) (get List.mem_cons_self)
  have h' := coveredLink (A:=A) (B:=B) (C.map all) (fun j => write (comp all j))
    (carryValid all vq) (carryValid all vr) (carryEdge all rq) (carry all zf) cp
    (carryCheck all chk) (carry all row.laws.left) (carryCheck all row.ca) (adm.map a₀)
    (Order.extra H eq) cv
  have sz := linkSize A.head r B Z b
  have h₀ := Greatest.Permutation.cite h (linkSize A.head r s J Y) sz h'
  have h₁ := Greatest.Permutation.cite (Order.extra P (Order.extra V row.left))
    ((Atoms.EqLogic.eqDepth ..).trans (by decide)) sz h₀
  have h₂ := Greatest.Permutation.cite (Order.extra V l) (of_decide_eq_true rfl) sz h₁
  exact pad (Greatest.Permutation.cite (cone.valid row.laws.left) (of_decide_eq_true rfl)
    sz h₂) (by decide)

private theorem action (C : Short.Rules Γ A.head)
    (route : Short.Preserves Γ A.head A.w)
    (read : Short.Read Γ A.head A.w F A.θ B)
    (vp : Pf Γ (Force.valid A.head p) 512)
    (yes : Pf Γ (StepAt A.head p j s b X B T t) d)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ q x x' Y Y', Pf Δ (Force.valid (A.head.map f) q) 512 →
        Pf Δ (edge (A.head.map f) q (f p)) (2^239+20) →
        Short.Row Δ (A.head.map f) (A.w.map f) (f F) (f A.θ) q
          (f b) (f t) x x' Y Y' → Pf Δ .bot e) :
    Pf Γ .bot (max d (max e (2^248))+2^243+100) := by
  unfold StepAt validStep HeadForcing.Dependent.Transition.next at yes
  refine pad (HeadForcing.Normal.takeRight (e:=max e (2^248)+2^243+40)
    C.O vp (by decide +kernel) yes ?_) (by omega)
  intro m Δ f k r vr rp body
  have vr' := pad vr (by decide : 0 ≤ 512)
  refine pad (HeadForcing.Dependent.openBoth (a:=entry (4:Fin 7) 0 6)
    (e:=max e (2^248)+2^243) (C.O.map k) vr' .arrow
    (by decide +kernel) body ?_) (by omega)
  intro o Ξ g l q vq qr link _
  have kl := comp k l
  have vq' := pad vq (by decide : 0 ≤ 512)
  erw [Short.linkSlots (w:=A.head.map (g ∘ f))] at link
  refine pad (Short.Read.decode (e:=e) (Short.Read.map read kl)
    (C.map kl) (Short.Preserves.map route kl) vq' link ?_) (by omega)
  intro n' Θ h a u x x' Y Y' vu uq row
  have w := comp kl a
  have vq'' := carryValid a vq'
  have vp' := carryValid w vp
  have O := C.O.map w
  have vr'' := carryValid (comp l a) vr'
  have rp' := carryEdge (comp l a) rp
  have qr' := carryEdge a qr
  have qp := chainJoin O vp' vr'' vq'' qr' rp'
  have up := chainJoin O vp' vq'' vu uq qp
  exact go w u x x' Y Y' vu (pad up (by decide)) row

attribute [local irreducible] eqAt memAt

private theorem rejects (C : Short.Rules Γ A.head)
    (route : Short.Preserves Γ A.head A.w)
    (cone : Short.Cone Γ A.w y F)
    (read : Short.Read Γ A.head A.w F A.θ B) (write : Short.Write Γ A.head A.w F A.θ B)
    (vq : Pf Γ (Force.valid A.head q) 512)
    (ca : Pf Γ (checkAt a i) 24)
    (ok : Pf Γ (GoodAt A.head q a s X B T t) (2^247))
    (zf : Pf Γ (.mem z F) 512)
    (cz : Pf Γ (cutF z A.θ q) 512) (chk : Pf Γ (checkAt Z z) 512)
    (cover : MixedHistory.Protect Γ A i q s z)
    (vr : Pf Γ (Force.valid A.head r) 512)
    (rq : Pf Γ (edge A.head r q) (2^238+18))
    (hi : Pf Γ (memAt A.head r j a) (2^245+4))
    (entryAt : Pf Γ (Link A.head r s j b) (2^245))
    (no : Pf Γ (MixedHistory.Deny A.head r B Z b) 0) :
    Pf Γ .bot (2^248+2^247+2^245) := by
  refine pad (HeadForcing.Normal.readMember (e:=2^248+2^247+2^244)
    C.E C.O vr (pad ca (by decide)) hi ?_) (by decide)
  intro m Δ f k h j' J vh hr hj cj eq
  have R := C.map k
  have vq' := carryValid k vq
  have vr' := carryValid k vr
  have hq := chainJoin R.O vq' vr' vh hr (carryEdge k rq)
  have idx := lower R.A vr' vh hr (carryMem k hi)
  have value := belowLink R.O vr' vh (pad hr (by decide)) (carryLink k entryAt)
  have good := refinePrefix R.O vq' vh (pad hq (by decide)) (carryPrefix k ok)
  have law := MixedHistory.step R.O vh good (pad idx (by decide)) (pad value (by decide))
  have ground := MixedHistory.replace R.A vh (pad eq (by decide))
    (pad (ap (R.A.here.refl h (f b)) vh) (by decide)) value
  refine pad (action (A:=A.map f) (e:=2^248+2^247+2^242) R
    (Short.Preserves.map route k) (Short.Read.map read k) vh law ?_) (by decide)
  intro l Ξ g u p x x' Y Y' vp ph row
  have ku := comp k u
  have D := C.map ku
  have vh' := carryValid u vh
  have pr := chainJoin D.O (carryValid ku vr) vh' vp ph (carryEdge u hr)
  have pq := chainJoin D.O (carryValid ku vq) vh' vp ph (carryEdge u hq)
  have atP := MixedHistory.descendLink D.O vh' vp ph (carryLink u ground)
  have cut := carry ku cz
  rw [Order.Compose.renCut] at cut
  have pos := checked (A:=A.map (g ∘ f)) (B:=g (f B)) D (cone.map ku)
    (fun j => write (comp ku j)) (carryValid ku vq) vp (pad pq (by decide))
    (carry ku zf) cut (carryCheck ku chk) (cover.map ku)
    (carry u hj) (carryCheck u cj) (pad atP (by decide)) row
  exact pad (MixedHistory.refute ku C.O vr vp (pad pr (by decide)) no pos) (by decide)

/-- Both the comparison to the start and all earlier comparisons,
for the protected lower bound and its literal check. -/
theorem earlier (rules : Short.Rules Γ A.head) (high : Force.Preorder Γ A.w)
    (route : Short.Preserves Γ A.head A.w)
    (_same : Pf Γ (Same.allChecks A.head) (2^246+31))
    (cone : Short.Cone Γ A.w y F)
    (read : Short.Read Γ A.head A.w F A.θ B) (write : Short.Write Γ A.head A.w F A.θ B)
    (vy : Pf Γ (Force.valid A.w y) 512) (vp : Pf Γ (Force.valid A.head p) 512)
    (cy : Pf Γ (cutF y A.θ p) 512) (ct : Pf Γ (checkAt t y) 512)
    (_cx : Pf Γ (checkAt X F) 512)
    (vq : Pf Γ (Force.valid A.head q) 512)
    (qp : Pf Γ (edge A.head q p) (2^239+18))
    (ca : Pf Γ (checkAt a i) 24)
    (_hist : Pf Γ (History A.head q a X s) (2^247))
    (ok : Pf Γ (GoodAt A.head q a s X B T t) (2^247))
    (vz : Pf Γ (Force.valid A.w z) 512) (zf : Pf Γ (.mem z F) 512)
    (zy : Pf Γ (edge A.w z y) (2^244))
    (cz : Pf Γ (cutF z A.θ q) 512) (chk : Pf Γ (checkAt Z z) 512)
    (cover : MixedHistory.Protect Γ A i q s z) :
    Pf Γ (Link A.head q B Z t) (2^249) ∧ Short.Earlier Γ A.head q a s B Z (2^249) (2^238+12) := by
  refine ⟨startLink (A:=A) rules high write cone vy vp cy ct vq qp vz zf zy cz chk,?_⟩
  intro m Δ f k u j b vu uq hi entryAt
  refine pad (MixedHistory.viaDeny (w:=A.head.map f) (p:=u) (B:=f B)
    (x:=f Z) (y:=b) (e:=2^248+2^247+2^245) ?_) (by decide)
  intro o Ξ g l r vr ru no
  have kl := comp k l
  have D := rules.map kl
  have vu' := carryValid l vu
  have vq' := carryValid kl vq
  have rq := chainJoin D.O vq' vu' vr ru (carryEdge l uq)
  have idx := lower D.A vu' vr ru (carryMem l hi)
  have row := belowLink D.O vu' vr (pad ru (by decide)) (carryLink l entryAt)
  have cut := carry kl cz
  rw [Order.Compose.renCut] at cut
  have ca' := carryCheck kl ca
  have ok' := carryPrefix kl ok
  have chk' := carryCheck kl chk
  exact rejects (A:=A.map (g ∘ f)) (j:=g j) (b:=g b) (r:=r)
    D (Short.Preserves.map route kl) (cone.map kl) (Short.Read.map read kl)
    (fun j => write (comp kl j)) vq' ca' ok' (carry kl zf) cut chk' (cover.map kl)
    vr rq (pad idx (by decide)) (pad row (by decide)) no

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Power.Recode.Common.GeneralMix
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeInitialHistoryMixEarlier

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeInitialHistoryContainsRoute
section




/-! Later refinements preserve comparisons of earlier conditions. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion.PathName.Enumeration
open Q5Bounds.Q5 Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open Force (pad ap)
open HeadForcing.Dependent.Transition
variable {n : Nat} {Γ : List (HF.Formula n)} {α : Fin 7 → Fin n}
  {p t η r x C B T C' B' r' x' q : Fin n}

theorem Scope.route (s : Scope Γ α p t η r x C B T C' B' r' x' q) :
    Short.Preserves Γ ⟨C,B,q⟩ ⟨C',B',q⟩ := by
  intro m Δ f i a b va vb ba z vz zb
  have k := s.map i
  have step := k.edgeAt (u:=b) (v:=a) vb va ba
  have tr := k.later.O.trans a b z
  have h := ap (ap tr (k.validLater (u:=a) va)) (k.validLater (u:=b) vb)
  exact pad (ap (ap (ap h vz) zb) step) (by decide)

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion.PathName.Enumeration
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeInitialHistoryContainsRoute

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeInitialHistoryGround
section








/-! # Mixing a short history at the two orders of a local failure

The record table collects the checked history before the chosen length.
Its projection includes the starting condition and supplies the selectors
used to mix. Once the candidate has been checked against both orders,
every recorded comparison can be read at the same head.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open Force (Pf Site get ap pad carry comp edge carryEdge carryValid checkAt)
open Decide (carryCheck)
open SetArithmetic (rename)
open GraphKit.Orders (cutF inLevelF dep_cut dep_in)
open Greatest.Permutation (cite)
open GroundRules (Ready)
open HeadForcing.Dependent (Link History)
open HeadForcing.Dependent.Transition (GoodAt carryHistory carryPrefix)
open HeadForcing.Dependent.Transition.Short (Read Write Cone Preserves Earlier)
open Hierarchy.FirstHead (powerLaw)
open Search.Reflection.Operation.Forward.Joint
open Search.Reflection.Operation.Forward.Joint.Lookup.Listing
open Power.Recode.Common
open Power.Recode.Common.MixedHistory
open Power.Recode.Common.MixedHistory.Projected (supportRules allFees)
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {w : Site n} {f : Fin n → Fin m}
    {θ H δ₀ M t C R p X D F₀ B T i a s v K₀ L G F E z : Fin n}

namespace Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Power.Recode.Common.GeneralMix

attribute [local irreducible] checkAt Q5Bounds.Choice.SetForcing.Atomic.translate

theorem State.valid (h : State Γ w θ H δ₀ M t C R p X D F₀ B T i a s v K₀ L G F E z)
    (paid : Ready Γ supportRules) : Pf Γ (Force.valid w z) (limit+2^245) := by
  have r := h.rawAt paid
  let P := Order.Compose.raw z
  let Q := inLevelF z δ₀
  have j := Force.addContext Γ P
  have k := Force.addContext (P :: Γ) Q
  have l := h.map j
  have rank := l.rankAt (get List.mem_cons_self)
  have out := (l.map k).consistent (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
  have m := cite (Q:=Force.valid w z) rank ((dep_in ..).trans (by decide))
    (of_decide_eq_true rfl) out
  exact pad (cite r ((Order.Compose.depthRaw z).trans (by decide))
    (of_decide_eq_true rfl) m) (by decide)

structure Supply (Γ : List (HF.Formula n)) (w : Site n)
    (θ t C R X F₀ B : Fin n) : Prop where
  route : Preserves Γ ⟨C,R,w.names⟩ w
  cone : Cone Γ w t F₀
  checked : Pf Γ (checkAt X F₀) 512
  write : Write Γ ⟨C,R,w.names⟩ w F₀ θ B
  paid : Ready Γ allFees
  power : Order.closed n powerLaw ∈ Γ

theorem Supply.map (u : Supply Γ w θ t C R X F₀ B) (j : Force.extend f Γ Δ) :
    Supply Δ (w.map f) (f θ) (f t) (f C) (f R) (f X) (f F₀) (f B) :=
  ⟨Preserves.map u.route j,u.cone.map j,carryCheck j u.checked,
    fun k => u.write (comp j k),u.paid.map j,DecoderArithmetic.Values.closedMap j u.power⟩

def Receive (Γ : List (HF.Formula n)) (w : Site n)
    (θ v a s F₀ B D : Fin n) (e : Nat) : Prop :=
  ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ z Z, Pf Δ (.mem z (f F₀)) 512 → Pf Δ (cutF z (f θ) (f v)) 512 →
      Pf Δ (checkAt Z z) 512 → Pf Δ (Link (w.map f) (f v) (f B) Z (f D)) (2^249) →
      Earlier Δ (w.map f) (f v) (f a) (f s) (f B) Z (2^249) (2^238+12) →
      Pf Δ .bot e

private theorem deliver (h : State Γ w θ H δ₀ M t C R p X D F₀ B T i a s v K₀ L G F E z)
    (u : Supply Γ w θ t C R X F₀ B)
    (vz : Pf Γ (Force.valid w z) 512) (zf : Pf Γ (.mem z F₀) 512)
    (go : Receive Γ ⟨C,R,w.names⟩ θ v a s F₀ B D e) :
    Pf Γ .bot (max 2 e + 48) := by
  refine HeadForcing.withCheck (Q:=.bot) (d:=e) h.query.rules.checks z
    (of_decide_eq_true rfl) ?_
  intro m Δ f j Z ck
  have k := h.map j
  have l := u.map j
  have b := k.query
  have O : Force.Preorder Δ (w.map f) := b.zone.table.pre (f w.names)
  have valid := carryValid j vz
  have zy := GeneralMix.first k.image b.zone b.cut O k.live b.live valid k.cut k.coversAll
  have ans := earlier (A:=(⟨C,R,θ,w,θ,θ,θ⟩ : QuotientRows.Args n).map f)
    b.rules O l.route b.same l.cone k.read l.write b.live b.low
    (pad b.cut.desc.pf (by decide)) b.point l.checked k.live k.start k.checked k.history k.good
    valid (carry j zf) zy (pad k.cut (by decide)) (pad ck (by decide))
    (k.table.protect b.zone.pair (k.image.covered b.zone.pair k.coversAll))
  exact go j (f z) Z (carry j zf) (pad k.cut (by decide)) (pad ck (by decide)) ans.1 ans.2

private theorem finish (h : State Γ w θ H δ₀ M t C R p X D F₀ B T i a s v K₀ L G F E z)
    (u : Supply Γ w θ t C R X F₀ B)
    (go : Receive Γ ⟨C,R,w.names⟩ θ v a s F₀ B D e) :
    Pf Γ .bot (max (2^249) e + 100) := by
  have pay : Ready Γ supportRules := u.paid.restrict
    (fun _ i => .tail _ (List.mem_append_right _ i))
  let P := Force.valid w z
  let Q := HF.Formula.mem z F₀
  have j := Force.addContext Γ P
  have k := Force.addContext (P :: Γ) Q
  have st := h.map j
  have r := st.query
  have O : Force.Preorder (P :: Γ) w := r.zone.table.pre w.names
  have vz : Pf (P :: Γ) (Force.valid w z) 512 := get List.mem_cons_self
  have zy := GeneralMix.first st.image r.zone r.cut O st.live r.live vz st.cut st.coversAll
  have zf := (u.map j).cone.put vz zy
  have l := comp j k
  have out := deliver (e:=e) (h.map l) (u.map l)
    (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self) (fun i => go (comp l i))
  have res := cite (Q:=.bot) zf (of_decide_eq_true rfl) (of_decide_eq_true rfl) out
  exact pad (cite (h.valid pay) (of_decide_eq_true rfl) (of_decide_eq_true rfl) res)
    (by unfold limit; omega)

theorem allocate (h : Input Γ w θ H δ₀ M t C R p D)
    (u : Supply Γ w θ t C R X F₀ B)
    (read : Read Γ ⟨C,R,w.names⟩ w F₀ θ B)
    (hi : Pf Γ (.mem i θ) 24) (ci : Pf Γ (checkAt a i) 24)
    (vv : Pf Γ (.mem v C) 512) (vp : Pf Γ (entry R v p) (2^239+18))
    (hist : Pf Γ (History ⟨C,R,w.names⟩ v a X s) (2^247))
    (good : Pf Γ (GoodAt ⟨C,R,w.names⟩ v a s X B T D) (2^247))
    (go : Receive Γ ⟨C,R,w.names⟩ θ v a s F₀ B D e) :
    Pf Γ .bot (max (2^249) e + 1200) := by
  let A : QuotientRows.Args n := ⟨C,R,θ,w,θ,θ,θ⟩
  refine pad (Records.withTable (d:=max (2^249) e + 650) (A:=A) u.paid (.head _)
    h.rules h.zone.un u.power i v s ?_) (by omega)
  intro m Δ f j K₀ L G tab
  have u₁ := u.map j
  refine pad (GeneralMix.withImage (d:=max (2^249) e + 300) u₁.paid (.tail _ (.head _))
    (h.map j).zone u₁.power (f C) G (f v) (f t) ?_) (by omega)
  intro o Ξ g k F E img
  have jk := comp j k
  have r := h.map jk
  refine pad (GeneralMix.withCandidate (d:=max (2^249) e + 100) (u.map jk).paid
    (.tail _ (.tail _ (.head _))) r.zone r.base (carry jk vv) E ?_) (by omega)
  intro l Λ b d z desc cz
  have all := comp jk d
  have ci' := carryCheck all ci
  have hist' := carryHistory all hist
  have good' := carryPrefix all good
  have st : State Λ (w.map (b ∘ g ∘ f)) (b (g (f θ))) (b (g (f H))) (b (g (f δ₀))) (b (g (f M)))
      (b (g (f t))) (b (g (f C))) (b (g (f R))) (b (g (f p))) (b (g (f X))) (b (g (f D)))
      (b (g (f F₀))) (b (g (f B))) (b (g (f T))) (b (g (f i))) (b (g (f a))) (b (g (f s)))
      (b (g (f v))) (b (g K₀)) (b (g L)) (b (g G)) (b F) (b E) z :=
    ⟨h.map all,Read.map read all,carry all hi,ci',carry all vv,carry all vp,
      hist',good',tab.map (comp k d),img.map d,desc,cz⟩
  exact finish st (u.map all) (fun l => go (comp all l))

end Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Power.Recode.Common.GeneralMix

namespace GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion.PathName.Enumeration

variable {α : Fin 7 → Fin n} {η r x C' B' r' x' q : Fin n}

/-- Mix at each requested length in the earlier order, using the
common comparison table on the cone of the later order. -/
theorem Scope.general (c : Scope Γ α p t η r x C B T C' B' r' x' q)
    (paid : Ready Γ (lowRule :: allFees))
    (decisionPaid : Ready Γ decisionRules) :
    General Γ ⟨C,B,q⟩ ⟨C',B',q⟩ (α 5) := by
  intro m Δ f j z p' X F R U D vz vp cut cone cx ct read write
    o Ξ g k i a seq v hi ci vv step hist good e go
  let P := cutF (g z) (g (f (α 5))) (g p')
  have lk := Force.addContext Ξ P
  have jk := comp j k
  have jkl := comp jk lk
  have p₀ : Ready (P :: Ξ) [lowRule] := by
    intro r hr
    obtain rfl := List.mem_singleton.mp hr
    exact (paid.map jkl) _ (.head _)
  have hz := carry k cut
  rw [Order.Compose.renCut] at hz
  refine pad (cite (Q:=.bot) hz ((dep_cut ..).trans (by decide)) (of_decide_eq_true rfl)
    ((c.map jkl).withMixRegion (d:=max (2^249) e + 1200) p₀ ?_)) (by omega)
  intro l Λ b d H M zone incl
  have ld := comp lk d
  have kd := comp k ld
  have all := comp j kd
  have s := c.map all
  have zcut : Order.Compose.Hit Λ (cutF (b (g z)) (b (g (f (α 5)))) (b (g p'))) 24 :=
    (show Order.Compose.Hit (P :: Ξ) P 24 from
      ⟨get List.mem_cons_self,Order.Compose.small (dep_cut ..)⟩).shiftCut d
  let W : Site l := ⟨b (g (f C')),b (g (f B')),b (g (f q))⟩
  have ct' := carryCheck kd ct
  have cx' := carryCheck kd cx
  have h : GeneralMix.Input Λ W (b (g (f (α 5)))) H (b (g (f (α 6)))) M
      (b (g z)) (b (g (f C))) (b (g (f B))) (b (g p')) (b (g D)) :=
    ⟨zone,s.low,s.early,decisionSame s.early s.laws (decisionPaid.map all),
      carryValid kd vz,carryValid kd vp,⟨zone.lo,zcut,incl⟩,ct'⟩
  have u : GeneralMix.Supply Λ W (b (g (f (α 5)))) (b (g z))
      (b (g (f C))) (b (g (f B))) (b (g X)) (b (g F)) (b (g R)) :=
    ⟨s.route,cone.map kd,cx',fun i => write (comp kd i),
      (paid.map all).restrict (fun _ i => .tail _ i),PathName.pwr s.laws⟩
  exact GeneralMix.allocate h u (Read.map read kd) (carry ld hi) (carryCheck ld ci)
    (carryValid ld vv) (carryEdge ld step) (carryHistory ld hist) (carryPrefix ld good)
    (fun i => go (comp ld i))

end GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion.PathName.Enumeration
end Q5Bounds.Frontend.SetProof
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeInitialHistoryGround
