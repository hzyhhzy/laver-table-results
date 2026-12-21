import Hub.CodeOwnerNames
import Hub.CodeSetOrderPairs
import Hub.CodeSiteSelectorStageAssignment
import Hub.ForcingJointGuardedRowRank
import Hub.ForcingCheckLowRules
import Hub.CodeSiteChooseCollectVacant
import Hub.CodeHeadBoundsSubset
import Hub.CodeSiteRankPairLive
import Hub.CodeSitePowerCommonRead
import Hub.ForcingCrossStep

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSetFacts
section



/-! Simultaneously use earlier proofs as local hypotheses, paying their maximum height once. -/
namespace Q5Bounds.Frontend.SetProof.Force
open LaverWA0
open private renameId from Hub.CodeSetBlock
variable {n d e : Nat} {Γ Δ : List (HF.Formula n)} {p : HF.Formula n}

structure Facts (Γ Δ : List (HF.Formula n)) (d : Nat) : Prop where
  keep : ∀ p ∈ Γ, p ∈ Δ
  supply : ∀ p ∈ Δ, Pf Γ p d

theorem Facts.base (Γ : List (HF.Formula n)) : Facts Γ Γ 0 :=
  ⟨fun _ i => i, fun _ i => get i⟩

theorem Facts.add (a : Facts Γ Δ d) (h : Pf Γ p e) : Facts Γ (p :: Δ) (max d e) := by
  refine ⟨fun _ i => .tail _ (a.keep _ i), ?_⟩
  intro q i
  rcases List.mem_cons.mp i with rfl | j
  · exact pad h (le_max_right ..)
  · exact pad (a.supply _ j) (le_max_left ..)

theorem Facts.run (a : Facts Γ Δ d)
    (body : extend id Γ Δ → (∀ {q h}, Pf Γ q h → Pf Δ q h) → Pf Δ p e) :
    Pf Γ p (d + e) := by
  have j : extend id Γ Δ := fun q i => by rw [renameId]; exact a.keep q i
  exact (body j (fun h => h.weaken a.keep)).supplyAll le_rfl a.supply

theorem Facts.memberOf (_ : extend id Γ Δ) (i : p ∈ Δ) : p ∈ Δ := i

/-- `with_facts j keep [x := a, y := b] => ...` gives a context extension `j`,
weakening `keep`, and memberships `x`, `y` suitable for `get` at any height. -/
syntax "with_facts " ident ident "[" (ident " := " term),+ "]" " => " term : term
macro_rules
  | `(with_facts $j $keep [$[$xs := $hs],*] => $body) => do
    let mut pack ← `(Facts.base _)
    for h in hs do
      pack ← `(Facts.add $pack $h)
    let mut term := body
    let mut proof ← `(List.mem_cons_self)
    for x in xs.reverse do
      term ← `(let $x := Facts.memberOf $j $proof; $term)
      proof ← `(List.Mem.tail _ $proof)
    `(Facts.run $pack (fun $j $keep => $term))

end Q5Bounds.Frontend.SetProof.Force
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSetFacts

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSitePowerCommonFire
section




/-! A row with an empty guard fires at the cut of any lower condition.
Use the very history on which the condition is reflexive. -/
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
open Q5Bounds.Frontend.SetProof.Order (extra)
variable {C R κ N X D B T : Fin n}

open GraphKit.Orders (stepF regularF dep_cut dep_step dep_con dep_fire coordinateF)
open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open Q5Bounds.Choice.SetForcing.Term (hasF)
open private Q5Bounds.Choice.SetForcing.Term.fireF from Q5Bounds.Choice.TermTest
local notation "fires" => Q5Bounds.Choice.SetForcing.Term.fireF
open Q5Bounds.Frontend.SetProof.Order
open Order.Compose
open Greatest.Permutation.Mixed (carryLaw)
open Prepared.Bearing.HeadSite.Five.HistoryTable (atOrdinal)
variable {k : Fin n}

open private Prepared.Bearing.HeadSite.Five.Mixing.guardRank
  from Hub.ForcingJointGuardedRowRank
open private Hierarchy.FirstHead.CheckLow.Build.emptySub
  from Hub.ForcingCheckLowRules

private theorem vacantFire (G : Ground Γ) (hs : Pf Γ (history g b) 0)
    (lt : Pf Γ (.mem σ b) 0) (co : Pf Γ (coordinateF σ) 0)
    (low : Pf Γ (stepF g σ t t) 0)
    (em : Pf Γ (empty z) 24) (hh : Pf Γ (hasF u σ i j z) 24) :
    Pf Γ (fires g u σ t i j) (2^121) := by
  have inc := Hierarchy.FirstHead.CheckLow.Build.emptySub em t
  have rank := Prepared.Bearing.HeadSite.Five.Mixing.guardRank G (pad (ordOfReg (regularAt co)) (by decide))
    (pad (unpack low).right.left.pf (by decide)) (pad inc (by decide))
  have smallStep := Order.Compose.Joint.shrink (pad low (by decide)) (pad inc (by decide)) rank
  have triple := ((Order.Compose.Joint.historyRow hs lt t z).right.ap smallStep).pf
  apply pad (d:=2^120+124) _ (by decide)
  refine Goal.witness (P:=andF (hasF u.succ σ.succ i.succ j.succ 0)
      (tripleF g.succ σ.succ t.succ 0)) (d:=2^120+112) z ?_ (small (dep_fire ..))
  rw [Line.rename_and,renHas,renTriple]
  exact ((done hh).leftRight (done triple)).raise (by decide)

private theorem fromEmpty (G : Ground Γ) (hs : Pf Γ (history g b) 0)
    (lt : Pf Γ (.mem σ b) 0) (co : Pf Γ (coordinateF σ) 0)
    (low : Pf Γ (stepF g σ t t) 0)
    (h : Hit Γ (ex (andF (empty 0) (hasF u.succ σ.succ i.succ j.succ 0))) 48) :
    Pf Γ (fires g u σ t i j) (2^121+48) := by
  have l := Union.opening h
  have h' := carry l hs
  have c' := carry l co
  rw [Order.renameHistory] at h'
  rw [renCoord] at c'
  refine h.elim (e:=2^121) ?_ (small (dep_fire ..))
  rw [renFire]
  exact done (vacantFire (G.map l) h' (carry l lt) c' (stepCarry l low)
    h.opened.left.pf h.opened.right.pf)

theorem assignedFire (Z : Region Γ w θ H b M)
    (law : Order.closed n Order.Change.law ∈ Γ)
    (hs : Pf Γ (history g b) 0)
    (lt : Pf Γ (.mem σ b) 0) (co : Pf Γ (coordinateF σ) 0)
    (low : Pf Γ (stepF g σ t t) 0)
    (test : Pf Γ (Order.Compose.test g r σ t) (2^101))
    (a : Pf Γ (assigned w σ r i j) (2^245+512)) :
    Pf Γ (fires g r σ t i j) (2^245+560) := by
  have v := Hit.mk a (small (assignedSize ..))
  unfold assigned at v
  have l := Union.opening v
  have h' := carry l hs
  have c' := carry l co
  have tt := carry l test
  rw [Order.renameHistory] at h'
  rw [renCoord] at c'
  rw [Order.Compose.renTest] at tt
  have G := (Z.map l).env.ground
  have read := LowTag.Cut.readEdge (w:=w.map Fin.succ) G.equality (Z.map l).table
    (q:=r.succ) (s:=0) (pad v.opened.right.left.pf (by decide))
  have edge := atOrdinal (carryLaw l law) (pad (ordOfReg (Z.map l).hi.reg) (by decide))
    (pad h' (by decide)) (pad read (by decide))
  have active := fromEmpty (u:=0) (i:=i.succ) (j:=j.succ) G h' (carry l lt) c'
    (stepCarry l low) v.opened.right.right
  have moved := Order.Compose.Joint.retain (evalAt edge (carry l lt) c' tt) active
  refine v.elim (e:=2^245+512) ?_ (small (dep_fire ..))
  rw [renFire]
  exact done (pad moved (by decide))

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Power.Recode.Common
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSitePowerCommonFire

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSitePowerFullAtom
section




/-! Read the actual fields of a singleton row. -/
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
open Q5Bounds.Frontend.SetProof.Order (extra)
variable {C R κ N X D B T : Fin n}

open GraphKit.Orders (stepF regularF dep_cut dep_step dep_con dep_fire coordinateF)
open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open Q5Bounds.Choice.SetForcing.Term (hasF)
open private Q5Bounds.Choice.SetForcing.Term.fireF from Q5Bounds.Choice.TermTest
local notation "fires" => Q5Bounds.Choice.SetForcing.Term.fireF
open Q5Bounds.Frontend.SetProof.Order
open Order.Compose
open Greatest.Permutation.Mixed (carryLaw)
open Prepared.Bearing.HeadSite.Five.HistoryTable (atOrdinal)
variable {k : Fin n}
open GraphKit.Orders (inLevelF dep_in)
open Q5Bounds.Choice.SetForcing.Term (rowF consistentF)
open Prepared.Bearing.HeadSite.Five.Mixing (supportLayer supportLimit typedSize packageType)
open Greatest.Permutation (Row openRow)
namespace Insert
variable {τ τ' ξ i' j₁ j₂ k₁ k₂ : Fin n} {Q P : HF.Formula n}

theorem moveRow (E : EqEnv Γ) (sng : Pf Γ (doubleton z z s) 0)
    (row : Pf Γ (rowF z σ i y a) 0)
    (m : Pf Γ (.mem x s) 24) : Pf Γ (rowF x σ i y a) 6000 := by
  have eq := E.symm (Order.singletonOut (pad sng (by decide)) m)
  let g (z : Fin n) : Fin 5 → Fin n := Fin.cases z (Fin.cases σ (three i y a))
  have t : ∀ j, Pf Γ (.eq (g z j) (g x j)) 120 :=
    Fin.cases (pad eq (by decide)) (fun j => pad (E.refl _) (by decide))
  have sz : depth (rowF (0 : Fin 5) 1 2 3 4) ≤ 64 := of_decide_eq_true rfl
  have k := E.substitute _ (sz.trans (by decide)) (g z) (g x) t
  rw [renRow,renRow] at k
  exact pad (ap k row) (by omega)

theorem compareRow (E : EqEnv Γ) (sng : Pf Γ (doubleton z z s) 0)
    (row : Pf Γ (rowF z σ i y a) 0)
    (m : Pf Γ (.mem x s) 24) (r : Pf Γ (rowF x τ j u b) 24)
    (sz : depth Q ≤ 430)
    (go : ∀ {k} {Ξ : List (HF.Formula k)} {g : Fin n → Fin k}, Force.extend g Γ Ξ →
      Pf Ξ (.eq (g τ) (g σ)) 2048 → Pf Ξ (.eq (g j) (g i)) 2048 →
      Pf Ξ (.eq (g u) (g y)) 2048 → Pf Ξ (rename g Q) d) :
    Pf Γ Q (max d 6000 + 192) := by
  refine pad (openRow (Q:=Q) (e:=max d 6000+96) r (sz.trans (by decide)) ?_) (by omega)
  intro m' Δ f v _ _ src
  have w := moveRow E sng row m
  have wr : Pf Δ (rowF (f x) (f σ) (f i) (f y) (f a)) 6000 := carry v w
  refine pad (openRow (Q:=rename f Q) (e:=d) wr ((depth_rename f Q).le.trans (sz.trans (by decide))) ?_) (by omega)
  intro k' Ξ g l _ _ dst
  have t := Force.comp v l
  obtain ⟨et,ei,ey,_⟩ := (src.map l).compare dst (E.map t)
  rw [Line.rename_comp]
  exact go t et ei ey

end Insert

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Power.Recode.Common
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSitePowerFullAtom

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSitePowerCommonAgreement
section




/-! Assignment agreement below a high condition uses its actual cut.
The two rows may come from arbitrary, distinct witnesses above it. -/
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
open Q5Bounds.Frontend.SetProof.Order (extra)
variable {C R κ N X D B T : Fin n}

open GraphKit.Orders (stepF regularF dep_cut dep_step dep_con dep_fire coordinateF)
open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open Q5Bounds.Choice.SetForcing.Term (hasF)
open private Q5Bounds.Choice.SetForcing.Term.fireF from Q5Bounds.Choice.TermTest
local notation "fires" => Q5Bounds.Choice.SetForcing.Term.fireF
open Q5Bounds.Frontend.SetProof.Order
open Order.Compose
open Greatest.Permutation.Mixed (carryLaw)
open Prepared.Bearing.HeadSite.Five.HistoryTable (atOrdinal)
variable {k : Fin n}

open private Order.Compose.introduceTest from Hub.CodeUnionQuotient
open private Common.diagonal from Hub.CodeSiteRankPairLive

private theorem equalAtCut (Z : Region Γ w θ H b M)
    (law : Order.closed n Order.Change.law ∈ Γ)
    (hs : Pf Γ (history g b) 0) (step : Pf Γ (stepF g b r r) 0)
    (lt : Pf Γ (.mem σ b) 0) (co : Pf Γ (coordinateF σ) 0)
    (sl : Pf Γ (cutF r σ t) 0)
    (a : Pf Γ (assigned w σ r i j) (2^245+512))
    (a' : Pf Γ (assigned w σ r i k) (2^245+512)) :
    Pf Γ (.eq j k) (2^245+2^102) := by
  have low := Prepared.Bearing.HeadSite.PinBuild.stepCut Z.env.ground
    (pad (regularAt co) (by decide)) (pad Z.hi.reg (by decide)) lt step
    ⟨pad sl (by decide),small (dep_cut ..)⟩
  let P := stepF g σ t t
  have e := Force.addContext Γ P
  have triple := ((Order.Compose.Joint.historyRow hs lt t t).right.ap low).pf
  have ts : Pf Γ (Order.Compose.test g r σ t) (2^101) :=
    pad (Order.Compose.introduceTest sl triple) (by decide)
  have act (j' : Fin n) := assignedFire (r:=r) (σ:=σ) (g:=g) (b:=b) (i:=i) (j:=j')
    (w:=w) (Z.map e) (carryLaw e law) (Order.extra P hs) (Order.extra P lt)
    (Order.extra P co) (t:=t) (get List.mem_cons_self) (Order.extra P ts)
  have u := act j (Order.extra P a)
  have v := act k (Order.extra P a')
  have con := evalAt step lt co ts
  have w' := ((Hit.mk (Order.extra P con) (small (dep_con ..))).atSlot i).atSlot j
  exact pad ((((w'.left.ap u).atSlot k).ap v).pf.inlineProof low) (by decide)

private theorem equalAtStep (Z : Region Γ w θ H b M)
    (law : Order.closed n Order.Change.law ∈ Γ)
    (hs : Pf Γ (history g b) 0) (step : Pf Γ (stepF g b r r) 0)
    (lt : Pf Γ (.mem σ b) 0) (co : Pf Γ (coordinateF σ) 0)
    (a : Pf Γ (assigned w σ r i j) (2^245+512))
    (a' : Pf Γ (assigned w σ r i k) (2^245+512)) :
    Pf Γ (.eq j k) (2^245+2^102+48) := by
  have sl := Order.Compose.cut Z.env.ground (unpack step).left.pf lt co r
  have h := Hit.mk sl (by rw [depth_ex]; have := dep_cut r.succ σ.succ 0; omega)
  have l := Union.opening h
  have h' := carry l hs
  have c' := carry l co
  rw [Order.renameHistory] at h'
  rw [renCoord] at c'
  refine h.elim (p:=.eq j k) (e:=2^245+2^102) ?_ (of_decide_eq_true rfl)
  exact done (equalAtCut (i:=i.succ) (j:=j.succ) (k:=k.succ) (Z.map l) (carryLaw l law)
    h' (stepCarry l step) (carry l lt) c' h.opened.pf (carry l a) (carry l a'))

private theorem equalInHistory (Z : Region Γ w θ H b M)
    (law : Order.closed n Order.Change.law ∈ Γ)
    (state : Hit Γ (Order.record g b r r) 0)
    (lt : Pf Γ (.mem σ b) 78) (co : Pf Γ (coordinateF σ) 0)
    (a : Pf Γ (assigned w σ r i j) (2^245+512))
    (a' : Pf Γ (assigned w σ r i k) (2^245+512)) :
    Pf Γ (.eq j k) (2^245+2^103) := by
  let A := history g b
  let B := stepF g b r r
  let C := HF.Formula.mem σ b
  have e : Force.extend id Γ (C :: B :: A :: Γ) := comp (Force.addContext Γ A)
    (comp (Force.addContext _ B) (Force.addContext _ C))
  have out := equalAtStep (r:=r) (g:=g) (i:=i) (j:=j) (k:=k) (σ:=σ) (w:=w)
    (Z.map e) (carryLaw e law) (get (.tail _ (.tail _ List.mem_cons_self)))
    (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
    (Order.extra C (Order.extra B (Order.extra A co)))
    (Order.extra C (Order.extra B (Order.extra A a)))
    (Order.extra C (Order.extra B (Order.extra A a')))
  exact pad (((out.inlineProof (Order.extra B (Order.extra A lt))).inlineProof
    (Order.extra A state.right.pf)).inlineProof state.left.pf) (by decide)

theorem Region.agreement (Z : Region Γ w θ H b M)
    (law : Order.closed n Order.Change.law ∈ Γ)
    (lt : Pf Γ (.mem σ θ) 0) (co : Pf Γ (coordinateF σ) 0) :
    Agreement Γ w σ := by
  intro m Δ f e r i j k vr _ a a'
  have h := Common.diagonal (Z.map e) vr
  have l := Union.opening h
  have c' := carry (comp e l) co
  rw [renCoord] at c'
  have below := Order.Compose.trans (ordOfReg Z.hi.reg) Z.lt lt
  apply pad (d:=2^245+2^103+48) _ (by decide)
  refine h.elim (p:=.eq j k) (e:=2^245+2^103) ?_ (of_decide_eq_true rfl)
  exact done (equalInHistory (g:=0) (r:=r.succ) (i:=i.succ) (j:=j.succ) (k:=k.succ)
    (Z.map (comp e l)) (carryLaw (comp e l) law) h.opened (carry (comp e l) below)
    c' (carry l a) (carry l a'))

theorem Query.agreement (h : Query Ω Γ α θ H u β M t y σ C R κ p X D) :
    Agreement Γ (targetSite α) σ :=
  h.zone.agreement h.law h.slice.below h.slice.coord

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Power.Recode.Common
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSitePowerCommonAgreement

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSitePowerFullHead
section








/-! Read a head edge on the high order by changing its history. -/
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
open Q5Bounds.Frontend.SetProof.Order (extra)
variable {C R κ N X D B T : Fin n}

open GraphKit.Orders (stepF regularF dep_cut dep_step dep_con dep_fire coordinateF)
open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open Q5Bounds.Choice.SetForcing.Term (hasF)
open private Q5Bounds.Choice.SetForcing.Term.fireF from Q5Bounds.Choice.TermTest
local notation "fires" => Q5Bounds.Choice.SetForcing.Term.fireF
open Q5Bounds.Frontend.SetProof.Order
open Order.Compose
open Greatest.Permutation.Mixed (carryLaw)
open Prepared.Bearing.HeadSite.Five.HistoryTable (atOrdinal)
variable {k : Fin n}
open GraphKit.Orders (inLevelF dep_in dep_relation dep_edge)
open Q5Bounds.Choice.SetForcing.Term (rowF consistentF)

open private LowTag.Cut.identity from Hub.CodeJointLowCut
open private Common.diagonal from Hub.CodeSiteRankPairLive
open private Order.spec from Hub.CodeSetOrderPairs
open Order.Compose.Joint (crossBounds stepUp highLevel)
variable {τ τ' ξ i' j₁ j₂ k₁ k₂ : Fin n} {Q P : HF.Formula n}

open private LowTag.Cut.decode from Hub.CodeJointLowCut

private theorem lowRelation (e : EqEnv Γ) (S : Slice Γ θ β σ C R κ)
    (h : Pf Γ (entry R q s) 512) :
    Pf Γ (relationF θ q s) 5318 := by
  let P := andF (VonNeumannArithmetic.ordered q.succ s.succ 0) (.mem 0 R.succ)
  let Q := Order.body θ.succ 0
  have hit : Hit Γ (ex P) 512 := ⟨h,of_decide_eq_true rfl⟩
  have t := (Order.spec (P:=edgeF) (C:=R.succ) (s:=θ.succ)
    (pad (S.map (added P Γ)).choice.edges (by decide)) 0 dep_edge).1
  rw [renameEdge] at t
  have r : Hit (P :: Γ.map (rename Fin.succ)) (ex (ex Q)) 155 :=
    ⟨ap t hit.opened.right.pf,(bodyDepth ..).trans (by decide)⟩
  have f := comp (added (ex Q) (P :: Γ.map (rename Fin.succ))) (added Q _)
  have ord := carry f hit.opened.left.pf
  rw [renameOrdered] at ord
  have l := r.opened.opened
  have u := LowTag.Cut.decode ((e.next P).map f) (b:=θ.succ.succ.succ)
    ord l.left.pf l.right.left.pf
  refine hit.elim (e:=5270) ?_ (small (dep_relation ..))
  rw [renameRelation]
  refine r.elim (e:=5222) ?_
  rw [renameRelation]
  refine r.opened.elim (e:=5174) ?_
  rw [renameRelation]
  exact done u

theorem headSmall (lo : CheckRank.Frame Γ θ H)
    (carrier : Pf Γ (Order.describes carrierF C θ) 24)
    (va : Pf Γ (.mem a C) 512) : Pf Γ (.mem a H) (2^102) := by
  have r := ap (readCarrier (s:=θ) (B:=C) (pad carrier (by decide)) a).1 va
  have h := Hit.mk (show Pf Γ (ex (Order.witness θ a a)) 513 from r)
    (small (dep_relation ..))
  have j := Union.opening h
  have k := lo.map j
  have l := memOfIn (k.ground.uniformAt (ordOfReg k.reg)) k.lev
    (unpack h.opened.right.pf).left.pf
  refine pad (h.elim (p:=.mem a H) (e:=2^101) (done (pad l (by decide)))
    (of_decide_eq_true rfl)) (by decide)

private theorem raiseStep (lo : CheckRank.Frame Γ θ H) (hi : CheckRank.Frame Γ b M)
    (env : Order.Compose.Joint.Ordinals.Inputs Γ) (lt : Pf Γ (.mem θ b) 0)
    (hist : Pf Γ (history g b) 0) (diag : Pf Γ (stepF g b t t) 0)
    (early : Pf Γ (stepF g θ a a) 0) (old : Pf Γ (stepF g θ v v) 0)
    (link : Pf Γ (stepF g θ a v) 0) (cut : Pf Γ (cutF a θ a) 0) :
    Pf Γ (relationF b a v) (2^202) := by
  have rev : Order.Compose.Joint.Reverse Γ θ := env.reverse (pad (ordOfReg lo.reg) (by decide))
  have lim := crossBounds env.ground rev lo.reg diag early
  have top := lim.liftStep early (highLevel env.ground hi.reg lt diag early)
  let P := stepF g b a a
  have j := Force.addContext Γ P
  have k := stepUp (env.map j).ground ((env.map j).reverse
    (pad (ordOfReg (lo.map j).reg) (by decide)))
    (Order.extra P lo.reg) (Order.extra P hi.reg) (Order.extra P lt) (Order.extra P hist)
    (x:=a) (get List.mem_cons_self) (Order.extra P old)
    ⟨pad (Order.extra P cut) (by decide),small (dep_cut ..)⟩ (Order.extra P link)
  have z := Order.Compose.Joint.Ordinals.asRelation (pad (Order.extra P hist) (by decide))
    (pad k (by decide))
  exact pad (z.inlineProof top) (by decide)

private theorem lowStep (lo : CheckRank.Frame Γ θ H) (hi : CheckRank.Frame Γ b M)
    (law : Order.closed n Order.Change.law ∈ Γ)
    (lt : Pf Γ (.mem θ b) 0) (hist : Pf Γ (history g b) 24)
    (link : Pf Γ (relationF θ a v) 5318) : Pf Γ (stepF g θ a v) (2^226) := by
  let P := history g θ
  have l := Prepared.Bearing.HeadSite.PinBuild.historyCut (pad hi.reg (by decide)) lt hist
  have j := Force.addContext Γ P
  have hh : Pf (P :: Γ) P 512 := get List.mem_cons_self
  have p := atOrdinal (carryLaw j law)
    (pad (ordOfReg (Order.extra P lo.reg)) (by decide)) (g:=g) hh
    (pad (Order.extra P link) (by decide))
  exact pad (p.inlineProof l) (by decide)

/-- Raise a head relation using just the two rank frames and the order laws. -/
theorem raiseAt (lo : CheckRank.Frame Γ θ H) (hi : CheckRank.Frame Γ b M)
    (env : Order.Compose.Joint.Ordinals.Inputs Γ) (lt : Pf Γ (.mem θ b) 24)
    (law : Order.closed n Order.Change.law ∈ Γ)
    (state : Hit Γ (Order.record g b t t) 0) (diag : Pf Γ (relationF θ a a) 5318)
    (old : Pf Γ (relationF θ v v) 5318) (link : Pf Γ (relationF θ a v) 5318)
    (cut : Pf Γ (cutF a θ a) (2^104)) : Pf Γ (relationF b a v) (2^229) := by
  exact pad (with_facts j keep [asc := lt] =>
    let m (x y : Fin n) (u : Pf Γ (relationF θ x y) 5318) :=
      lowStep (lo.map j) (hi.map j) (carryLaw j law) (get asc) (keep state.left.pf) (keep u)
    with_facts k carry [av := m a v link, aa := m a a diag, vv := m v v old,
        hist := keep state.left.pf, top := keep state.right.pf, below := keep cut] =>
      let ext := comp j k
      raiseStep (a:=a) (v:=v) (g:=g) (t:=t) (lo.map ext) (hi.map ext) (env.map ext)
        (carry (get asc)) (get hist) (get top) (get aa) (get vv) (get av) (get below))
    (by decide)

theorem Query.raiseRelation (h : Query Ω Γ α θ H u β M t y σ C R κ p X D)
    (va : Pf Γ (.mem a C) 512) (vv : Pf Γ (.mem v C) 512)
    (link : Pf Γ (entry R a v) 512) : Pf Γ (relationF (α 11) a v) (2^229+48) := by
  have st := Common.diagonal h.zone h.live
  have l := Union.opening st
  have k := h.map l
  have q := k.slice.choice
  have desc (x : Fin n) (e : Pf Γ (.mem x C) 512) :=
    pad (ap (readCarrier (s:=θ.succ) (B:=C.succ) (pad q.carrier (by decide)) x.succ).1
      (carry l e)) (show 513 ≤ 5318 by decide)
  have lo := headSmall k.zone.lo k.slice.choice.carrier (carry l va)
  let P := HF.Formula.mem a.succ H.succ
  have cut := LowTag.Cut.identity (s:=a.succ) (k.start.cut.map (Force.addContext _ P))
    (get List.mem_cons_self)
  refine st.elim (e:=2^229) ?_ (small (dep_relation ..))
  rw [renameRelation]
  exact done (raiseAt (g:=0) (t:=t.succ) k.zone.lo k.zone.hi k.zone.env k.zone.lt
    k.law st.opened
    (desc a va) (desc v vv) (lowRelation k.zone.env.ground.equality k.slice (carry l link))
    (pad (cut.inlineProof lo) (by decide)))

open private Common.validLow from Hub.CodeSiteSelectorStageAssignment
open private Order.Compose.Joint.GuardRow.put from Hub.ForcingJointGuardedRowRank
open Order.Compose.Joint.GuardRow (cutHere)
open HeadForcing.Dependent.Transition.Short (Earlier)
attribute [local irreducible] ready covers

theorem Query.liftHead (h : Query Ω Γ α θ H u β M t y σ C R κ p X D)
    (va : Pf Γ (.mem a C) 512) (vv : Pf Γ (.mem v C) 512)
    (link : Pf Γ (entry R a v) 512) :
    Pf Γ (Force.valid (targetSite α) a) (2^239) ∧
    Pf Γ (edge (targetSite α) a v) (2^239) := by
  have diag (x : Fin n) (l : Pf Γ (.mem x C) 512) :
      Pf Γ (relationF (α 11) x x) (2^238+2^230) := by
    let P := entry R x x
    have j := Force.addContext Γ P
    have e := (h.map j).raiseRelation (Order.extra P l) (Order.extra P l) (get List.mem_cons_self)
    exact pad (e.inlineProof (ap (h.order.refl x) l)) (by decide)
  have ans := h.raiseRelation va vv link
  have bound : depth carrierF ≤ 420 := (dep_relation 1 0 0).trans (by decide)
  have k := (Order.spec h.zone.table.carrier a bound).2
  rw [Order.renameCarrier] at k
  exact ⟨pad (ap k (diag a va)) (by decide),
    pad (h.zone.table.write h.zone.pair (pad ans (by decide)) (diag v vv)) (by decide)⟩

theorem Query.headInput (h : Query Ω Γ α θ H u β M t y σ C R κ p X D)
    (vv : Pf Γ (.mem v C) 512)
    (smallA : Pf Γ (.mem a H) 48) (va : Pf Γ (Force.valid (targetSite α) a) 512)
    (smallV : Pf Γ (.mem v H) (2^102)) (lv : Pf Γ (Force.valid (targetSite α) v) 512)
    (av : Pf Γ (edge (targetSite α) a v) (2^241+1)) :
    Pf Γ (.mem a C) (2^103) ∧ Pf Γ (entry R a v) (2^242) := by
  have ca := LowTag.Cut.identity h.start.cut (pad smallA (by decide))
  let V := HF.Formula.mem v H
  have cv := (LowTag.Cut.identity (s:=v) (h.start.cut.map (Force.addContext _ V))
    (get List.mem_cons_self)).inlineProof smallV
  let A := cutF a θ a
  let B := cutF v θ v
  let L := edge (targetSite α) a v
  have i := Force.addContext Γ A
  have c : LowTag.Cut (A :: Γ) a θ H a :=
    ⟨(h.map i).zone.lo,⟨get List.mem_cons_self,small (dep_cut ..)⟩,(h.map i).start.cut.incl⟩
  have ma := Common.validLow (h.map i).zone (h.map i).slice (carryValid i va) c
  have j := comp i (comp (Force.addContext _ B) (Force.addContext _ L))
  have k := h.map j
  have e := k.zone.projectEdge (v:=v) (y:=v) (q:=a) (x:=a) k.slice (carryValid j lv)
    (carry j vv) (get (.tail _ (.tail _ List.mem_cons_self)))
    (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
  have z := cutHere (Order.extra B (Order.extra A av)) (of_decide_eq_true rfl) (of_decide_eq_true rfl) e
  exact ⟨pad (ma.inlineProof ca) (by decide),
    pad ((z.inlineProof (Order.extra A cv)).inlineProof ca) (by decide)⟩

theorem Query.indexed (h : Query Ω Γ α θ H u β M t y σ C R κ p X D)
    (vv : Pf Γ (.mem v C) 512) (lv : Pf Γ (Force.valid (targetSite α) v) 512)
    (past : DensePast Γ ⟨C,R,α 16⟩ (targetSite α) u σ y σ q v) :
    Indexed Γ (targetSite α) u H σ y q v := by
  intro m d Δ f e x j js mx vx xv go
  have he := h.map e
  have mv := headSmall he.zone.lo he.slice.choice.carrier (carry e vv)
  obtain ⟨xc,b⟩ := he.headInput (carry e vv) mx vx mv (carryValid e lv) xv
  let A := HF.Formula.mem x (f C)
  let L := entry (f R) x (f v)
  have ext := comp (Force.addContext Δ A) (Force.addContext _ L)
  let d' := d+2^240
  have out : Pf (L :: A :: Δ) .bot (max d' moveBudget + 2^243) := by
    refine past (comp e ext) x j (carry ext js)
      (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self) ?_
    intro k Ξ g j' a s ma ax vs rd cov
    have e' := comp ext j'
    have hj := h.map (comp e e')
    have m' : Pf Ξ (.mem (g x) (g (f C))) 512 :=
      carry j' (get (.tail _ List.mem_cons_self))
    have smallA := headSmall hj.zone.lo hj.slice.choice.carrier ma
    obtain ⟨validA,edgeA⟩ := hj.liftHead ma m' ax
    let P := HF.Formula.mem a (g (f H))
    let V := Force.valid (targetSite (g ∘ f ∘ α)) a
    let E := edge (targetSite (g ∘ f ∘ α)) a (g x)
    have z : Force.extend id Ξ (E :: V :: P :: Ξ) := Atoms.EqLogic.keep fun _ h =>
      .tail _ (.tail _ (.tail _ h))
    have r := go (comp e' z) a s (get (.tail _ (.tail _ List.mem_cons_self)))
      (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self) (carryValid z vs)
      (Order.extra E (Order.extra V (Order.extra P rd))) (Order.extra E (Order.extra V (Order.extra P cov)))
    have r₁ := cutHere (Order.extra V (Order.extra P edgeA)) (of_decide_eq_true rfl)
      (of_decide_eq_true rfl) r
    have r₂ := cutHere (Order.extra P validA) (of_decide_eq_true rfl) (of_decide_eq_true rfl) r₁
    exact pad (r₂.inlineProof smallA) (by unfold d'; omega)
  have a := cutHere (Order.extra A b) (of_decide_eq_true rfl) (of_decide_eq_true rfl) out
  exact pad (a.inlineProof xc) (by unfold d' moveBudget; omega)
open Prepared.Bearing.HeadSite.Five.Mixing (supportLayer supportLimit typedSize packageType)
open Greatest.Permutation (Row openRow)
namespace Insert
variable {τ τ' ξ i' j₁ j₂ k₁ k₂ : Fin n} {Q P : HF.Formula n}
open Order.Compose.Joint (cover push shrinkCons)
open Order.Compose.Joint.Ordinals (Inputs coverAt)

structure Fresh (Γ : List (HF.Formula n)) (p s q z σ i y a : Fin n) : Prop where
  laws : Order.Compose.Joint.Ordinals.Inputs Γ
  one : Pf Γ (doubleton z z s) 0
  row : Pf Γ (rowF z σ i y a) 0
  split : Pf Γ (Order.Compose.Joint.cover p s q) 256
  incl : Pf Γ (sub p q) 256
  idx : Pf Γ (Order.Compose.idx p σ i) 24
  coord : Pf Γ (coordinateF σ) 0
  index : Pf Γ (.mem i σ) 0

theorem Fresh.map (h : Fresh Γ p s q z σ i y a) (e : Force.extend f Γ Δ) :
    Fresh Δ (f p) (f s) (f q) (f z) (f σ) (f i) (f y) (f a) := by
  have c := carry e h.coord
  rw [renCoord] at c
  exact ⟨h.laws.map e,carry e h.one,carry e h.row,carry e h.split,carry e h.incl,
    carry e h.idx,c,carry e h.index⟩

private theorem Fresh.cases (h : Fresh Γ p s q z σ i y a)
    (v : Pf Γ (fires g q τ t j x) 0) (sz : depth Q ≤ 430)
    (old : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      Pf Δ (fires (f g) (f p) (f τ) (f t) (f j) (f x)) 96 → Pf Δ (rename f Q) d)
    (new : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      Pf Δ (.eq (f τ) (f σ)) 2048 → Pf Δ (.eq (f j) (f i)) 2048 →
      Pf Δ (.eq (f x) (f y)) 2048 → Pf Δ (rename f Q) d) :
    Pf Γ Q (max d 6000+400) := by
  let P := andF (hasF q.succ τ.succ j.succ x.succ 0)
    (tripleF g.succ τ.succ t.succ 0)
  let R := andF (.mem 0 q.succ.succ) (rowF 0 τ.succ.succ j.succ.succ x.succ.succ 1)
  have j₁ := added P Γ
  have j₂ := added R (P :: Γ.map (rename Fin.succ))
  have l := comp j₁ j₂
  let f := Fin.succ ∘ (Fin.succ : Fin n → Fin (n+1))
  let Θ := R :: (P :: Γ.map (rename Fin.succ)).map (rename Fin.succ)
  let L := HF.Formula.mem 0 (f p)
  let M := HF.Formula.mem 0 (f s)
  have z := Hit.mk v (small (dep_fire ..))
  have o := z.opened.left.opened
  have u := (h.map l)
  have lhs := comp l (Force.addContext Θ L)
  have rhs := comp l (Force.addContext Θ M)

  have trig : Pf Θ (tripleF (f g) (f τ) (f t) 1) 24 := carry j₂ z.opened.right.pf
  have fire := Order.Compose.Joint.makeFire (x:=f p) (w:=0) (i:=f j) (u:=f x)
    (get (d:=0) (Γ:=L :: Θ) List.mem_cons_self) (Order.extra L o.right.pf)
    (Order.extra L trig)
  have right : Pf (M :: Θ) (rename f Q) (max d 6000+192) := by
    have u := h.map rhs
    refine compareRow (d:=d) (x:=0) (τ:=f τ) (j:=f j) (u:=f x) (b:=1)
      u.laws.ground.equality u.one u.row (get List.mem_cons_self)
      (Order.extra M o.right.pf) ((depth_rename ..).le.trans sz) ?_
    intro k Ξ ρ ext
    rw [Line.rename_comp]
    exact new (comp rhs ext)
  have left : Pf (L :: Θ) (rename f Q) (max d 6000+192) :=
    pad (old lhs fire) (by omega)
  have step := Decide.Graph.casesOr (Order.Compose.Joint.Ordinals.coverAt u.split o.left.pf)
    ((depth_rename f Q).le.trans sz) left right
  apply pad (d:=max 0 (max 24 (max 2 (max d 6000 + 192)+40)+48)+48) _ (by omega)
  refine z.elim (p:=Q) ?_ sz
  refine z.opened.left.elim (p:=rename Fin.succ Q) ?_
  rw [Line.rename_comp]
  exact (done step).raise (by omega)

private theorem Fresh.exclude (h : Fresh Γ p s q z σ i y a)
    (v : Pf Γ (fires g p τ t j x) 96)
    (ct : Pf Γ (.eq τ σ) 2048) (ji : Pf Γ (.eq j i) 2048) (sz : depth Q ≤ 430) :
    Pf Γ Q (2^111) := by
  have E := h.laws.ground.equality
  have id : ∀ l, Pf Γ (.eq (three p σ i l) (three p τ i l)) 2100 :=
    Fin.cases (pad (E.refl _) (by decide)) (Fin.cases (pad (E.symm ct) (by decide))
      (Fin.cases (pad (E.refl _) (by decide)) (fun k => k.elim0)))
  have ds : depth (Order.Compose.idx (0 : Fin 3) 1 2) ≤ 100 := of_decide_eq_true rfl
  have u := E.substitute _ (ds.trans (by decide)) _ _ id
  rw [renIdx,renIdx] at u
  have k : Hit Γ (Order.Compose.idx p τ i) 6000 :=
    ⟨pad (ap u h.idx) (by omega),of_decide_eq_true rfl⟩
  have l := Hit.mk v (small (dep_fire ..))
  have y := ((k.atSlot j).atSlot x).fresh
  have r : Pf Γ (.mem j i) 6200 := by
    refine pad (l.elim (p:=.mem j i) (e:=6100) ?_ (of_decide_eq_true rfl)) (by decide)
    exact (done ((y.under _).ap l.opened.left.pf).pf).raise (by decide)
  have no := (h.laws.atOrdinal (pad (ordinalDown (ordOfReg (regularAt h.coord)) h.index)
    (by decide))).left
  have bad := ap no.pf (ap (E.mem ji (E.refl _)) r)
  apply (Order.extra (Force.N Q) bad).impI.classical.enlarge _ (by decide)
  simp only [price,K,depth]; omega

private theorem Fresh.same (h : Fresh Γ p s q z σ i y a)
    (old : Pf Γ (consistentF g p p τ t) (2^145))
    (l : Pf Γ (fires g q τ t j x) 0)
    (r : Pf Γ (fires g q τ t j v) 0) :
    Pf Γ (.eq x v) (2^147) := by
  have sm : depth (HF.Formula.eq x v) ≤ 430 := of_decide_eq_true rfl
  refine pad (h.cases (d:=2^146) l sm ?_ ?_) (by decide)
  · intro m Δ f e left
    refine pad ((h.map e).cases (d:=2^145+200) (g:=f g) (τ:=f τ)
      (t:=f t) (j:=f j) (x:=f v) (carry e r) ((depth_rename ..).le.trans sm) ?_ ?_) (by decide)
    · intro o Ξ ρ k right
      have b := comp e k
      have eq := carry b old
      rw [renCons] at eq
      have w := ((Hit.mk eq (small (dep_con ..))).atSlot (ρ (f j))).atSlot (ρ (f x))
      exact pad (((w.left.ap (carry k left)).atSlot (ρ (f v))).ap right).pf (by decide)
    · intro o Ξ ρ k ct ji _
      exact pad ((h.map (comp e k)).exclude (g:=ρ (f g)) (t:=ρ (f t)) (x:=ρ (f x))
        (carry k left) ct ji (of_decide_eq_true rfl)) (by decide)

  · intro m Δ f e ct ji left
    refine pad ((h.map e).cases (d:=2^145+200) (g:=f g) (τ:=f τ)
      (t:=f t) (j:=f j) (x:=f v) (carry e r) ((depth_rename ..).le.trans sm) ?_ ?_) (by decide)
    · intro o Ξ ρ k right
      exact pad ((h.map (comp e k)).exclude right (carry k ct) (carry k ji)
        (of_decide_eq_true rfl)) (by decide)
    · intro o Ξ ρ k _ _ right
      have E := (h.laws.map (comp e k)).ground.equality
      exact pad (E.trans (carry k left) (E.symm right)) (by decide)

theorem Fresh.consistent (h : Fresh Γ p s q z σ i y a)
    (old : Pf Γ (consistentF g p p τ t) (2^145)) :
    Pf Γ (consistentF g q q τ t) (2^148) := by
  let P := fires g.succ.succ q.succ.succ τ.succ.succ t.succ.succ 1 0
  let R := fires g.succ.succ.succ q.succ.succ.succ τ.succ.succ.succ t.succ.succ.succ 2 0
  let Θ := (Γ.map (rename Fin.succ)).map (rename Fin.succ)
  have v := Force.comp (up Γ) (up _)
  have k := Force.comp (Force.comp v (Force.addContext Θ P)) (added R (P :: Θ))
  have c := carry k old
  rw [renCons] at c
  have p : Pf (P :: Θ) P 0 := get List.mem_cons_self
  have r := (h.map k).same c (j:=2) (x:=1) (v:=0)
    (carry (added R (P :: Θ)) p) (get List.mem_cons_self)
  exact pad (((done r).imp.all.imp.leftRight (done p).imp).all.all
    (small (dep_con g q q τ t))) (by decide)

theorem Fresh.refineStep (h : Fresh Γ p s q z σ i y a)
    (hist : Pf Γ (history g b) 0) (step : Pf Γ (stepF g b p p) 0)
    (iq : Pf Γ (inLevelF q b) (2^120)) (rq : Pf Γ (Order.Compose.raw q) (2^121)) :
    Pf Γ (stepF g b q p) (2^150) := by
  apply pad (d:=2^149+86) _ (by decide)
  refine Order.Compose.build (d:=2^149) (pad iq (by decide))
    (pad (unpack step).left.pf (by decide)) (pad rq (by decide)) ?_
  intro m Δ f j τ t lt co test
  have start := stepCarry j step
  have hi := carry j hist
  rw [Order.renameHistory] at hi
  have u := h.map j
  have req := Order.Compose.Joint.trigger u.laws.ground hi (unpack start).left.pf lt co
    (unpack start).right.right.left u.incl test
  have same := u.consistent (pad (evalAt start lt co req) (by decide))
  exact pad (shrinkCons u.incl same) (by decide)

end Insert

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Power.Recode.Common
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSitePowerFullHead
