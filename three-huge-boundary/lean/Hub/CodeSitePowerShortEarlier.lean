import Hub.CodeSitePowerCommonRead
import Hub.CodeHeadBoundsSubset
import Hub.ForcingGraphGapOne
import Hub.CodeInitialExclusionTablesScope
import Hub.CodeInitialRawSection
import Hub.CodeInitialExclusionLocal
import Hub.CodeSiteRankListing
import Hub.ForcingCheckLowRules
import Hub.ForcingGraphFirstFrame
import Hub.CodeHeadSpace
import Hub.CodeSiteRankPairReverse

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSitePowerShortEarlier
section




/-! Recover the two ground coordinates of a decision tag and its
readiness certificate within the move allowance. Then obtain every
earlier comparison from coverage of checked history readings. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.HeadForcing.Dependent.Transition.Short.Tight
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename two three)
open GraphKit (depth)
open Force (Pf K Site get pad ap carry comp checkAt edge carryEdge carryValid)
open Atoms.EqLogic (eqAt memAt carryEq)
open Foundation (carryMem)
open GraphCollect.Assemble.Gap.Early.Index.DC.First
open Inject (pairRename)
variable {n m d h e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {w : Site n} {f : Fin n → Fin m} {p q z s t b y a v u r x : Fin n}
attribute [local irreducible] Q5Bounds.Choice.SetForcing.Atomic.translate

open Search.Reflection
open Decide (carryCheck)
variable {c : Fin n}

/-- A forced pair with three checked names has the given ground
coordinates. We can continue in a further extension with both equalities. -/
theorem coordinates (C : Rules Γ w) (same : Pf Γ (Same.allChecks w) (2^246+31))
    (vp : Pf Γ (Force.valid w p) 512)
    (cs : Pf Γ (checkAt s x) 2000) (ct : Pf Γ (checkAt t y) 2000)
    (cc : Pf Γ (checkAt c z) 2000)
    (pr : Pf Γ (ordered a b z) 24) (act : Pf Γ (pairAt w p s t c) (2^246))
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      Pf Δ (.eq (f a) (f x)) (2^247+1) →
      Pf Δ (.eq (f b) (f y)) (2^247+1) → Pf Δ .bot e) :
    Pf Γ .bot (max e (2^247+2^246+2^245)+28000) := by
  let d := max e (2^247+2^246+2^245)
  refine pad (withCheck (Q:=.bot) (d:=d+27900) C.checks a (of_decide_eq_true rfl) ?_)
    (by unfold d; omega)
  intro m Δ f k u cu
  refine pad (withCheck (Q:=.bot) (d:=d+27800) (C.checks.map k) (f b)
    (of_decide_eq_true rfl) ?_) (by omega)
  intro o Θ g l v cv
  have kl := comp k l
  let P := checkAt (g (f c)) (g (f z))
  have add := Force.addContext Θ P
  have j := comp kl add
  have D := C.map j
  have q := carryValid j vp
  have left := pad (Inject.checkPairTight D.A D.E D.O D.pair D.zero D.uniq q
    (pad (carryCheck (comp l add) cu) (by decide)) (pad (carryCheck add cv) (by decide))
    (get List.mem_cons_self) (carry j pr))
    (show _ ≤ 2^247+2^246+2^245+26600 by decide)
  have right := carry j act
  rw [pairRename] at right
  have cmp : Pf (P :: Θ) .bot (d+27700) := by
    refine pad (Inject.injectLow (e:=e) D.A D.O q left right ?_) (by unfold d; omega)
    intro m' Ξ h i r vr _ eq1 eq2
    have all := comp j i
    have sa := sameMap all same
    have vr' := pad vr (by decide : 512 ≤ Force.T)
    have ca := carryCheck (comp (comp l add) i) cu
    have cb := carryCheck (comp add i) cv
    have one := Same.toGround sa vr' (pad ca (by decide)) (pad (carryCheck all cs) (by decide))
    have two := Same.toGround sa vr' (pad cb (by decide)) (pad (carryCheck all ct) (by decide))
    exact go all (pad (ap one eq1) (by decide)) (pad (ap two eq2) (by decide))
  exact pad (Greatest.Permutation.cite (Q:=.bot) (carryCheck kl cc)
    ((Decide.checkDepth ..).trans (by decide)) (of_decide_eq_true rfl) cmp) (by omega)

end Q5Bounds.Frontend.SetProof.HeadForcing.Dependent.Transition.Short.Tight
end

/-! The decision component of a history step, read back at a
ground index and a ground value. -/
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

open GraphCollect.Assemble.Gap.Early.Index.DC.First
open HeadForcing.Dependent.Transition (validStep validPrefix prefixArgs carryPrefix refinePrefix)
open HeadForcing.Dependent.Transition.Short (belowLink carryLink)
open private lower from Hub.CodeSiteBuildRows
open private Union.single from Hub.CodeSiteRankPowerEntry
variable {A : QuotientRows.Args n} {J I F : Fin n}
attribute [local irreducible] checkAt

open HeadForcing.Dependent.Transition (pairAt)
open HeadForcing.Dependent.Transition.Short (Rules sameMap)
open HeadForcing.Dependent.Transition.Short.Tight (coordinates)
open HeadForcing.Dependent.Transition.Short.Inject (pairRename)
namespace MixedHistory

private theorem transferReady (E : Order.EqEnv Γ)
    (hj : Pf Γ (.eq j a) (2^247+1)) (hx : Pf Γ (.eq x b) (2^247+1))
    (r : Pf Γ (ready w u σ y j x) 72) : Pf Γ (ready w u σ y a b) (2^247+12300) := by
  let P : HF.Formula 8 := ready ⟨2,3,4⟩ 5 6 7 0 1
  let τ : Fin 6 → Fin n :=
    Fin.cases w.carrier (Fin.cases w.order (Fin.cases w.names (three u σ y)))
  have sz : depth P ≤ 1000 := (readySize _ _ _ _ _ _).trans (by decide)
  have q : Pf Γ (rename (Fin.cases j (Fin.cases x τ)) P) 72 := by
    unfold P
    rw [readyMap]
    exact r
  have v := Greatest.Permutation.changeTwo E P sz τ hj hx q
  unfold P at v
  rw [readyMap] at v
  exact pad v (by decide)

private abbrev budget := 2^247+2^246+2^245

private theorem fromDecision (R : Rules Γ A.head)
    (same : Pf Γ (Same.allChecks A.head) (2^246+31)) (vp : Pf Γ (Force.valid A.head p) 512)
    (cj : Pf Γ (checkAt J j) 2000) (cx : Pf Γ (checkAt Y x) 2000)
    (cc : Pf Γ (checkAt c z) 2000)
    (dec : Pf Γ (QuotientRows.payload .decides A q z) 72)
    (act : Pf Γ (pairAt A.head p J Y c) (2^246))
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      Pf Δ (ready (A.w.map f) (f A.u) (f A.σ) (f A.y) (f j) (f x)) 512 → Pf Δ .bot e) :
    Pf Γ .bot (max e budget+28400) := by
  have t := Hit.mk dec (QuotientRows.payloadSize .decides A q z)
  unfold QuotientRows.payload at t
  refine pad (Union.single (Q:=.bot) (d:=max e budget+28300) t
    (of_decide_eq_true rfl) ?_) (by unfold budget; omega)
  intro Δ₁ i k _
  refine pad (Union.single (Q:=.bot) (d:=max e budget+28200) k
    (of_decide_eq_true rfl) ?_) (by unfold budget; omega)
  intro Δ₂ l h _
  have il := comp i l
  have act' := carry il act
  rw [pairRename] at act'
  unfold QuotientRows.decidesAt at h
  refine pad (coordinates (e:=max e budget+40) (R.map il) (sameMap il same)
    (carryValid il vp) (carryCheck il cj) (carryCheck il cx) (carryCheck il cc)
    h.left.pf act' ?_) (by unfold budget; omega)
  intro m Δ f r he hf
  have ir := comp il r
  have poss := carry r h.right.right.right.pf
  rw [readyMap] at poss
  have g := transferReady (R.E.map ir) he hf poss
  refine pad (Greatest.Permutation.cite (Q:=.bot) (e:=e) g
    ((readySize ..).trans (by decide)) (of_decide_eq_true rfl) ?_) (by unfold budget; omega)
  exact go (comp ir (Force.addContext Δ
    (ready (A.w.map (f ∘ Fin.succ ∘ Fin.succ)) (f A.u.succ.succ)
      (f A.σ.succ.succ) (f A.y.succ.succ) (f j.succ.succ) (f x.succ.succ))))
    (get List.mem_cons_self)

private theorem fromTag (R : Rules Γ A.head) (N : Names Γ A X U B T)
    (same : Pf Γ (Same.allChecks A.head) (2^246+31)) (vp : Pf Γ (Force.valid A.head p) 512)
    (cj : Pf Γ (checkAt J j) 2000) (cx : Pf Γ (checkAt Y x) 2000)
    (tag : Pf Γ (Link A.head p T J Y) (2^240))
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      Pf Δ (ready (A.w.map f) (f A.u) (f A.σ) (f A.y) (f j) (f x)) 512 → Pf Δ .bot e) :
    Pf Γ .bot (max e budget+29400) := by
  refine pad (HeadForcing.Dependent.Transition.Short.openLink
    (e:=max e budget+29100) R vp tag ?_) (by unfold budget; omega)
  intro m Δ f k q c vq _ act pair
  obtain ⟨_,_,_,_,_,tab⟩ := (N.map k).decisions
  refine pad (QuotientRows.decode (A:=A.map f) (Q:=.bot) (d:=max e budget+28400)
    tab (R.E.map k) act (of_decide_eq_true rfl) ?_) (by unfold budget; omega)
  intro r Ξ g l y z _ _ cc law
  have kl := comp k l
  have hit := carry l pair
  rw [pairRename] at hit
  exact fromDecision (A:=A.map (g ∘ f)) (e:=e) (R.map kl) (sameMap kl same)
    (carryValid l vq) (carryCheck kl cj) (carryCheck kl cx) cc law hit
    (fun i => go (comp kl i))

theorem stepReady (R : Rules Γ A.head) (N : Names Γ A X U B T)
    (same : Pf Γ (Same.allChecks A.head) (2^246+31)) (vp : Pf Γ (Force.valid A.head p) 512)
    (cj : Pf Γ (checkAt J j) 2000) (cx : Pf Γ (checkAt Y x) 2000)
    (yes : Pf Γ (StepAt A.head p J s Y U B T D) d)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      Pf Δ (ready (A.w.map f) (f A.u) (f A.σ) (f A.y) (f j) (f x)) 512 → Pf Δ .bot e) :
    Pf Γ .bot (max d (max e budget)+29700) := by
  unfold StepAt validStep HeadForcing.Dependent.Transition.next at yes
  refine pad (HeadForcing.Normal.takeRight (e:=max e budget+29600)
    R.O vp (by decide +kernel) yes ?_) (by unfold budget; omega)
  intro m Δ f k r vr _ body
  refine pad (HeadForcing.Normal.takeRight (e:=max e budget+29500)
    (R.O.map k) (pad vr (by decide)) (by decide +kernel) body ?_) (by unfold budget; omega)
  intro o Ξ g l q vq _ tail
  have kl := comp k l
  refine pad (HeadForcing.Dependent.openBoth (a:=entry (5:Fin 7) 1 0)
    (e:=max e budget+29400) (R.O.map kl) (pad vq (by decide)) .arrow
    (by decide +kernel) tail ?_) (by unfold budget; omega)
  intro b Θ h i a va _ link _
  have all := comp kl i
  erw [HeadForcing.Dependent.Transition.Short.linkSlots (w:=A.head.map (h ∘ g ∘ f))] at link
  exact fromTag (A:=A.map (h ∘ g ∘ f)) (e:=e) (R.map all) (N.map all) (sameMap all same) (pad va (by decide))
    (carryCheck all cj) (carryCheck all cx) link (fun j => go (comp all j))

end MixedHistory

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Power.Recode.Common
end

/-! Reading an entry of a good history produces a ground condition and a
stronger head below its projection. Both checks are retained at that head. -/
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

open GraphCollect.Assemble.Gap.Early.Index.DC.First
open HeadForcing.Dependent.Transition (validStep validPrefix prefixArgs carryPrefix refinePrefix)
open HeadForcing.Dependent.Transition.Short (belowLink carryLink)
open private lower from Hub.CodeSiteBuildRows
open private Union.single from Hub.CodeSiteRankPowerEntry
variable {A : QuotientRows.Args n} {J I F : Fin n}
attribute [local irreducible] checkAt

namespace MixedHistory

theorem step (O : Force.Preorder Γ w) (vp : Pf Γ (Force.valid w p) 512)
    (ok : Pf Γ (GoodAt w p a s U B T D) d)
    (hi : Pf Γ (memAt w p j a) (2^246))
    (read : Pf Γ (Link w p s j y) (2^246)) :
    Pf Γ (StepAt w p j s y U B T D) (max d (2^246) + 14) := by
  unfold GoodAt validPrefix HeadForcing.Dependent.Transition.good at ok
  have b := everyAt (by decide +kernel) ok j
  have pp := ap (O.refl p) vp
  have m : Pf Γ (tr p w.carrier w.order (Fin.cases j (prefixArgs a s U B T D))
      (.mem 0 1)) (2^246) := hi
  have h := everyAt (by decide +kernel) (applyAt (by decide +kernel) b vp pp m) y
  let ρ : Fin 8 → Fin n := Fin.cases y (Fin.cases j (prefixArgs a s U B T D))
  have r : Pf Γ (tr p w.carrier w.order ρ (entry 3 1 0)) (2^246) := by
    rw [HeadForcing.Dependent.Transition.Short.linkSlots (w:=w)]
    exact read
  have u := applyAt (by decide +kernel) h vp pp r
  let g : Fin 7 → Fin 8 := Fin.cases 0 (Fin.cases 1 (Fin.cases 3 (Fin.cases 4 (three 5 6 7))))
  change Pf Γ (tr p w.carrier w.order ρ (rename g validStep)) _ at u
  rw [reindex] at u
  have v : ρ ∘ g = Fin.cases y (prefixArgs j s U B T D) := by
    funext k
    exact Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl
      (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun i => i.elim0))))))) k
  rw [v] at u
  exact pad u (by omega)

theorem replace (A : Foundation.Data Γ w) (vp : Pf Γ (Force.valid w p) 512)
    (hi : Pf Γ (eqAt w p j J) (2^245)) (hy : Pf Γ (eqAt w p y Y) (2^245))
    (read : Pf Γ (Link w p s j y) d) :
    Pf Γ (Link w p s J Y) (max d (2^246) + 1) := by
  have refl := pad (ap (A.here.refl p s) vp) (show _ ≤ 2^245+4 by decide)
  have eq : EqualAt Γ w p (three s j y) (three s J Y) (2^245+4) :=
    ⟨Fin.cases refl (Fin.cases (pad hi (by decide))
      (Fin.cases (pad hy (by decide)) (fun i => i.elim0))),
     Fin.cases refl (Fin.cases (HeadForcing.Dependent.Transition.Short.Inject.flipEq A vp hi)
      (Fin.cases (HeadForcing.Dependent.Transition.Short.Inject.flipEq A vp hy)
        (fun i => i.elim0)))⟩
  have sm : depth (entry (0:Fin 3) 1 2) ≤ 140 := by decide +kernel
  exact pad (ap (eq.transfer A vp (by decide) sm) read) (by omega)

theorem admitted (O : Force.Preorder Γ A.head)
    (vp : Pf Γ (Force.valid A.head p) 512) (vq : Pf Γ (Force.valid A.head q) 48)
    (pq : Pf Γ (edge A.head p q) 4096)
    (yes : Pf Γ (QuotientRows.payload .member A q x) 72)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      Pf Δ (Force.valid (A.w.map f) (f x)) 512 →
      Admits Δ (A.head.map f) (f A.θ) (f p) (f x) (2^239) → Pf Δ .bot d) :
    Pf Γ .bot (max 96 d + 48) := by
  have a := Hit.mk yes (QuotientRows.payloadSize .member A q x)
  change Hit Γ (QuotientRows.activeAt A q x) 72 at a
  unfold QuotientRows.activeAt QuotientRows.feeds at a
  refine Union.single (Q:=.bot) (d:=d) a.right (of_decide_eq_true rfl) ?_
  intro Δ j b _
  have z : Pf Δ (Force.valid (A.head.map Fin.succ) 0) 512 := pad b.right.left.pf (by decide)
  have h := chainJoin (O.map j) z (pad (carryValid j vq) (by decide))
    (carryValid j vp) (carryEdge j pq) b.right.right.pf
  exact go j (pad (carryValid j a.left.pf) (by decide))
    ⟨0,pad b.left.pf (by decide),z,pad h (by decide)⟩

private theorem selected (N : Names Γ A X U B T) (E : Order.EqEnv Γ)
    (O : Force.Preorder Γ A.head)
    (vq : Pf Γ (Force.valid A.head q) 512) (qp : Pf Γ (edge A.head q p) (2^239+6))
    (act : Pf Γ (Atoms.EqLogic.active A.head q Y U) 512)
    (eq : Pf Γ (eqAt A.head q y Y) 512)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ q x Y, Pf Δ (Force.valid (A.head.map f) q) 512 →
        Pf Δ (edge (A.head.map f) q (f p)) (2^239+6) →
        Pf Δ (Force.valid (A.w.map f) x) 512 →
        Admits Δ (A.head.map f) (f A.θ) q x (2^239) →
        Pf Δ (checkAt Y x) 2000 → Pf Δ (eqAt (A.head.map f) q (f y) Y) 512 →
        Pf Δ .bot e) : Pf Γ .bot (max (2^245) e+800) := by
  obtain ⟨_,_,tab⟩ := N.domain
  refine pad (QuotientRows.decode (Q:=.bot) (d:=max 96 e+48) tab E
    act (of_decide_eq_true rfl) ?_) (by omega)
  intro m Δ f k r x vl ql cx law
  refine admitted (A:=A.map f) (d:=e) (p:=f q) (q:=r) (x:=x)
    (O.map k) (carryValid k vq) vl ql law ?_
  intro l Ξ g j vx below
  have all := comp k j
  exact go all (g (f q)) (g x) (g (f Y)) (carryValid all vq) (carryEdge all qp)
    vx below (carryCheck j cx) (carryEq all eq)

section
attribute [local irreducible] Q5Bounds.Choice.SetForcing.Atomic.translate memAt eqAt

theorem value (N : Names Γ A X U B T) (E : Order.EqEnv Γ)
    (O : Force.Preorder Γ A.head) (D : Foundation.Data Γ A.head)
    (vp : Pf Γ (Force.valid A.head p) 512)
    (yes : Pf Γ (StepAt A.head p j s y U B T t) d)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ q x Y, Pf Δ (Force.valid (A.head.map f) q) 512 →
        Pf Δ (edge (A.head.map f) q (f p)) (2^239+6) →
        Pf Δ (Force.valid (A.w.map f) x) 512 →
        Admits Δ (A.head.map f) (f A.θ) q x (2^239) →
        Pf Δ (checkAt Y x) 2000 → Pf Δ (eqAt (A.head.map f) q (f y) Y) 512 →
        Pf Δ .bot e) : Pf Γ .bot (max (max d (2^245)) e+1200) := by
  unfold StepAt validStep HeadForcing.Dependent.Transition.next at yes
  refine pad (HeadForcing.Normal.takeMember (e:=max (2^245) e+1100) (j:=0) (u:=3)
    D O vp (by decide +kernel) yes ?_) (by omega)
  intro m Δ f k r vr rp mem _
  have v : Pf Δ (Force.valid (A.head.map f) r) 512 := pad vr (by decide)
  have t := O.map k
  refine pad (Foundation.witness (q:=r) (k:=max (2^245) e+800)
    (w:=A.head.map f) (x:=f y) (y:=f U) mem (pad v (by decide))
    (pad (ap (t.refl r) v) (by decide : _ ≤ 2^239)) ?_) (by omega)
  intro o Ξ g l q Y vq qr act eq
  have kl := comp k l
  have up := carryValid kl vp
  have ur := carryValid l v
  have rp' := carry l rp
  have qp := chainJoin (O.map kl) up ur vq qr rp'
  refine selected (e:=e) (p:=g (f p)) (q:=q) (y:=g (f y)) (Y:=Y)
    (N.map kl) (E.map kl) (O.map kl) vq (pad qp (by decide)) act eq ?_
  intro m' Δ' f' j
  exact go (comp kl j)

end

section
attribute [local irreducible] Q5Bounds.Choice.SetForcing.Atomic.translate

/-- Every ground row whose selector witnesses this checked history entry
is covered at that selector. The comparison is required only on the
actual interval of indices of the history. -/
def Protect (Γ : List (HF.Formula n)) (A : QuotientRows.Args n) (i v s z : Fin n) : Prop :=
  ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ j J q x Y, Pf Δ (.mem j (f i)) 24 → Pf Δ (checkAt J j) 24 →
      Pf Δ (Force.valid (A.head.map f) q) 512 →
      Pf Δ (edge (A.head.map f) q (f v)) (2^240) →
      Pf Δ (Force.valid (A.w.map f) x) 512 → Pf Δ (checkAt Y x) 2000 →
      Admits Δ (A.head.map f) (f A.θ) q x (2^239) →
      Pf Δ (Link (A.head.map f) q (f s) J Y) 512 →
      Pf Δ (covers (A.w.map f) (f z) q x) (2^244)

theorem Protect.map (h : Protect Γ A i v s z) (k : Force.extend f Γ Δ) :
    Protect Δ (A.map f) (f i) (f v) (f s) (f z) := fun j => h (comp k j)

theorem descendLink (O : Force.Preorder Γ w)
    (vp : Pf Γ (Force.valid w p) 512) (vq : Pf Γ (Force.valid w q) 512)
    (qp : Pf Γ (edge w q p) d) (l : Pf Γ (Link w p B x y) e) :
    Pf Γ (Link w q B x y) (max d (max e (2^239)) + 1503) := by
  let P := edge w q p
  have k := Force.addContext Γ P
  have h := belowLink (O.map k) (carryValid k vp) (carryValid k vq)
    (get List.mem_cons_self) (carryLink k l)
  have sz : depth (Link w q B x y) ≤ 256 :=
    (Source.Forcing.Realize.Critical.forceDepth (entry (0:Fin 3) 1 2) q
      w.carrier w.order (three B x y)).trans (by decide +kernel)
  exact pad (Greatest.Permutation.cite qp (of_decide_eq_true rfl) (sz.trans (by decide)) h)
    (by omega)

private theorem Protect.useAt (L : Protect Γ A i v s z)
    (hj : Pf Γ (.mem j i) 24) (cj : Pf Γ (checkAt J j) 24)
    (vq : Pf Γ (Force.valid A.head q) 512)
    (qv : Pf Γ (edge A.head q v) (2^240))
    (vx : Pf Γ (Force.valid A.w x) 512) (cx : Pf Γ (checkAt Y x) 2000)
    (below : Admits Γ A.head A.θ q x (2^239))
    (link : Pf Γ (Link A.head q s J Y) (2^247))
    (go : ∀ {Δ : List (HF.Formula n)}, Force.extend id Γ Δ →
      Pf Δ (covers A.w z q x) (2^244) → Pf Δ .bot e) :
    Pf Γ .bot (max e (2^247)+100) := by
  let P := Link A.head q s J Y
  have k := Force.addContext Γ P
  have cv := L k j J q x Y (Order.extra P hj) (Order.extra P cj)
    (Order.extra P vq) (Order.extra P qv) (Order.extra P vx) (Order.extra P cx)
    (below.map k) (get List.mem_cons_self)
  have sz : depth P ≤ 256 :=
    (Source.Forcing.Realize.Critical.forceDepth (entry (0:Fin 3) 1 2) q
      A.C A.R (three s J Y)).trans (by decide +kernel)
  exact pad (Greatest.Permutation.cite (Q:=.bot) link (sz.trans (by decide))
    (of_decide_eq_true rfl) (go k cv)) (by omega)

theorem Protect.actual (L : Protect Γ A i v s z) (N : Names Γ A X U B T)
    (E : Order.EqEnv Γ) (O : Force.Preorder Γ A.head) (D : Foundation.Data Γ A.head)
    (vv : Pf Γ (Force.valid A.head v) 512)
    (vp : Pf Γ (Force.valid A.head p) 512) (pv : Pf Γ (edge A.head p v) (2^239))
    (ca : Pf Γ (checkAt a i) 24) (ok : Pf Γ (GoodAt A.head v a s U B T t) (2^247))
    (hi : Pf Γ (memAt A.head p j a) (2^245+4))
    (read : Pf Γ (Link A.head p s j y) (2^245))
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ q x Y, Pf Δ (Force.valid (A.head.map f) q) 512 →
        Pf Δ (edge (A.head.map f) q (f p)) (2^240) →
        Pf Δ (Force.valid (A.w.map f) x) 512 →
        Admits Δ (A.head.map f) (f A.θ) q x (2^239) →
        Pf Δ (checkAt Y x) 2000 → Pf Δ (eqAt (A.head.map f) q (f y) Y) 512 →
        Pf Δ (covers (A.w.map f) (f z) q x) (2^244) → Pf Δ .bot e) :
    Pf Γ .bot (max e (2^247)+5000) := by
  have law := step O vp (refinePrefix O vv vp pv ok) (pad hi (by decide)) (pad read (by decide))
  refine pad (HeadForcing.Normal.readMember (e:=max e (2^247)+4600)
    E O vp (pad ca (by decide)) hi ?_) (by omega)
  intro m Δ f k r j' J vr rp mem cj eq
  have b := O.map k
  have sz : depth validStep ≤ 140 := by decide +kernel
  have act := carryAt (a:=validStep) k law
  have m₀ : f ∘ Fin.cases y (prefixArgs j s U B T t) =
      Fin.cases (f y) (prefixArgs (f j) (f s) (f U) (f B) (f T) (f t)) := by
    rw [← HeadForcing.Dependent.Transition.prefixMap]
    exact funext (Fin.cases rfl (fun _ => rfl))
  rw [m₀] at act
  have act' := descend (a:=validStep) b .arrow sz (carryValid k vp) vr (pad rp (by decide)) act
  refine pad (value (e:=max e (2^247)+100) (j:=f j) (s:=f s) (y:=f y) (t:=f t)
    (N.map k) (E.map k) b (D.map k) vr act' ?_) (by omega)
  intro o Ξ g l q x Y vq qr vx below cx eq'
  have kl := comp k l
  have a₀ := O.map kl
  have h := D.map kl
  have vp' := carryValid kl vp
  have vr' := carryValid l vr
  have rp' := carryEdge l rp
  have qp := chainJoin a₀ vp' vr' vq qr rp'
  have qv := chainJoin a₀ (carryValid kl vv) vp' vq qp (carryEdge kl pv)
  have eq₀ := carryEq l eq
  have ix := h.lowerEq vr' vq qr eq₀
  have atQ := descendLink a₀ vp' vq qp (carryLink kl read)
  have ground := replace h vq (pad ix (by decide)) (pad eq' (by decide)) atQ
  have ix' := carry l mem
  have cj' := carryCheck l cj
  refine Protect.useAt (e:=e) (L.map kl) ix' cj' vq (pad qv (by decide))
    vx cx below (pad ground (by decide)) ?_
  intro Λ add cv
  have all := comp kl add
  have vq' := carryValid add vq
  have vx' := carryValid add vx
  have cx' := carryCheck add cx
  have below' := below.map add
  have eq'' := carryEq add eq'
  have qp' := carry add qp
  exact go all q x Y vq' (pad qp' (by decide)) vx' below' cx' eq'' cv

end

private def reject : HF.Formula 3 :=
  .all ((andF (op 2 3 0) (.mem 0 1)).imp .bot)

private abbrev Deny (w : Site n) (p B x y : Fin n) :=
  tr p w.carrier w.order (three B x y) reject

private theorem refute (k : Force.extend f Γ Δ) (O : Force.Preorder Γ w)
    (vp : Pf Γ (Force.valid w p) 512) {q : Fin m}
    (vq : Pf Δ (Force.valid (w.map f) q) 512)
    (qp : Pf Δ (edge (w.map f) q (f p)) (2^240)) (no : Pf Γ (Deny w p B x y) 0)
    (yes : Pf Δ (Link (w.map f) q (f B) (f x) (f y)) d) :
    Pf Δ .bot (max d (2^241) + 12) := by
  let P := edge (w.map f) q (f p)
  have j := Force.addContext Δ P
  have h := comp k j
  have v := carryValid j vq
  have a := carryAt h no
  rw [SetArithmetic.three_map] at a
  have sz : depth reject ≤ 140 := by decide +kernel
  have neg := descend (a:=reject) (O.map h) (.every .arrow) sz (carryValid h vp) v
    (get List.mem_cons_self) a
  have pos := carryLink j yes
  change Pf (P :: Δ) (tr q (f w.carrier) (f w.order) (three (f B) (f x) (f y))
    (reject.imp .bot)) _ at pos
  have r := applyAt (by decide +kernel) pos v (ap ((O.map h).refl q) v) neg
  exact pad (Greatest.Permutation.cite qp (of_decide_eq_true rfl)
    (Q:=.bot) (of_decide_eq_true rfl) r) (by omega)

private theorem post (N : Names Γ A X U B T) (paid : Receipt Γ)
    (O : Force.Preorder Γ A.head) (D : Foundation.Data Γ A.head)
    (high : Force.Preorder Γ A.w) (vp : Pf Γ (Force.valid A.head p) 512)
    (vx : Pf Γ (Force.valid A.w x) 512) (vz : Pf Γ (Force.valid A.w z) 512)
    (xz : Pf Γ (edge A.w x z) (2^239)) (cx : Pf Γ (checkAt c x) 0)
    (active : Admits Γ A.head A.θ p x (2^245))
    (vy : Pf Γ (Force.valid A.w y) 512) (cy : Pf Γ (checkAt Y y) 2000)
    (other : Admits Γ A.head A.θ p y (2^239))
    (eq : Pf Γ (eqAt A.head p b Y) 512) (cov : Pf Γ (covers A.w z p y) (2^244)) :
    Pf Γ (Link A.head p B c b) (2^247+2^246+2^245+35000) := by
  obtain ⟨l,cl,vl,pl⟩ := active
  obtain ⟨r,cr,vr,pr⟩ := other
  have arc : Arc Γ A.head A.w A.w.carrier A.θ p x y (2^246) := by
    refine ⟨vx,vy,⟨l,cl,vl,pad pl (by decide)⟩,⟨r,cr,vr,pad pr (by decide)⟩,?_⟩
    intro m Δ f k t vt tx tp
    have tz := chainJoin (high.map k) (carryValid k vz) (carryValid k vx)
      vt tx (carryEdge k xz)
    let P := covers (A.w.map f) (f z) (f p) (f y)
    have v := useCover (w:=A.w.map f) (q:=f z) (a:=f p) (s:=f y)
      (get (Γ:=P :: Δ) List.mem_cons_self) (Order.extra P vt)
      (Order.extra P tz) (Order.extra P tp)
    exact pad (v.inlineProof (carry k cov)) (by decide)
  let P := checkAt Y y
  have k := Force.addContext Γ P
  have pos := (N.map k).below.publish (d:=max (2^246) 512+180) (paid.map k)
    (O.map k) (D.map k) (carryValid k vp) (carryValid k vx) (carryValid k vy)
    (pad (carryCheck k cx) (by decide)) (get List.mem_cons_self)
    (by
      intro m Δ f j l o
      exact QuotientRows.arcPayload (A:=A.map f) (arc.map (comp k j)) o)
  have h := pos.inlineProof cy
  exact pad (replace D vp (pad (ap (D.here.refl p c) vp) (by decide))
    (pad (D.symmetry vp eq) (by decide)) h) (by decide)

section
attribute [local irreducible] Q5Bounds.Choice.SetForcing.Atomic.translate

private theorem finish (L : Protect Γ A i v s z) (N : Names Γ A X U B T)
    (paid : Receipt Γ) (O : Force.Preorder Γ A.head) (D : Foundation.Data Γ A.head)
    (high : Force.Preorder Γ A.w) (vv : Pf Γ (Force.valid A.head v) 512)
    (ca : Pf Γ (checkAt a i) 24) (ok : Pf Γ (GoodAt A.head v a s U B T Y) (2^247))
    (vz : Pf Γ (Force.valid A.w z) 512) (vq : Pf Γ (Force.valid A.head q) 512)
    (vx : Pf Γ (Force.valid A.w x) 512) (cut : Pf Γ (cutF x A.θ q) 512)
    (xz : Pf Γ (edge A.w x z) (2^239)) (cx : Pf Γ (checkAt c x) 0)
    (vp : Pf Γ (Force.valid A.head p) 512)
    (pq : Pf Γ (edge A.head p q) (2^239)) (pv : Pf Γ (edge A.head p v) (2^239))
    (idx : Pf Γ (memAt A.head p u a) (2^245+4))
    (link : Pf Γ (Link A.head p s u b) (2^245))
    (no : Pf Γ (Deny A.head p B c b) 0) :
    Pf Γ .bot (2^247+2^246+2^245+50000) := by
  refine pad (Protect.actual L (e:=2^247+2^246+2^245+36000) N
    paid.basis.ords.ground.equality O D vv vp pv ca ok idx link ?_) (by decide)
  intro m Δ f k t y Y' vt tp vy live cy eq cv
  have tq := chainJoin (O.map k) (carryValid k vq) (carryValid k vp) vt tp (carryEdge k pq)
  have ct := carry k cut
  rw [Order.Compose.renCut] at ct
  have yes := post (N.map k) (paid.map k) (O.map k) (D.map k)
    (high.map k) vt (carryValid k vx) (carryValid k vz)
    (carryEdge k xz) (carryCheck k cx)
    ⟨_,ct,carryValid k vq,pad tq (by decide)⟩ vy cy live eq cv
  exact pad (refute k O vp vt tp no yes) (by decide)

end

private theorem viaDeny
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ q, Pf Δ (Force.valid (w.map f) q) 512 →
        Pf Δ (edge (w.map f) q (f p)) 512 →
        Pf Δ (Deny (w.map f) q (f B) (f x) (f y)) 0 → Pf Δ .bot e) :
    Pf Γ (Link w p B x y) (e+10) := by
  change Pf Γ (tr p w.carrier w.order (three B x y) (reject.imp .bot)) _
  apply introAt _ (by decide +kernel)
  intro m Δ f k q vq qp no
  rw [SetArithmetic.three_map] at no
  exact go k q (pad vq (by decide)) (pad qp (by decide)) no

section
attribute [local irreducible] Q5Bounds.Choice.SetForcing.Atomic.translate memAt eqAt

theorem Protect.asLower (L : Protect Γ A i v s z) (N : Names Γ A X U B T)
    (paid : Receipt Γ) (O : Force.Preorder Γ A.head) (D : Foundation.Data Γ A.head)
    (high : Force.Preorder Γ A.w) (vv : Pf Γ (Force.valid A.head v) 512)
    (ca : Pf Γ (checkAt a i) 24) (ok : Pf Γ (GoodAt A.head v a s U B T Y) (2^247))
    (vz : Pf Γ (Force.valid A.w z) 512) (cz : Pf Γ (cutF z A.θ v) 512)
    (zt : Pf Γ (edge A.w z t) (2^244)) :
    Lower Γ A.head A.w A.θ v a s t B z := by
  refine ⟨vz,cz,zt,?_⟩
  intro m Δ f k q x X' vq qv vx cut xz cx l Ξ g j r u b vr rq hi read
  refine pad (viaDeny (w:=A.head.map (g ∘ f)) (p:=r) (B:=g (f B))
    (x:=g X') (y:=b) (e:=2^247+2^246+2^245+50000) ?_) (by decide)
  intro o Θ c a' p vp' pr no
  have kj := comp k j
  have ja := comp j a'
  have all := comp kj a'
  have o₁ := O.map all
  have d₁ := D.map all
  have vr' := carryValid a' vr
  have vq' := carryValid ja vq
  have vv' := carryValid all vv
  have rq' := carryEdge a' rq
  have qv' := carryEdge ja qv
  have hi' := carryMem a' hi
  have read' := carryLink a' read
  have pq := chainJoin o₁ vq' vr' vp' pr rq'
  have pv := chainJoin o₁ vv' vq' vp' pq qv'
  have idx := lower d₁ vr' vp' pr hi'
  have link := belowLink o₁ vr' vp' (pad pr (by decide)) read'
  have vx' := carryValid ja vx
  have xz' := carryEdge ja xz
  have cx' := carryCheck ja cx
  have ct := carry ja cut
  rw [Order.Compose.renCut] at ct
  exact finish (L.map all) (N.map all) (paid.map all) o₁ d₁ (high.map all) vv'
    (carryCheck all ca) (carryPrefix all ok) (carryValid all vz) vq'
    vx' ct xz' cx' vp'
    (pad pq (by decide)) (pad pv (by decide)) (pad idx (by decide)) (pad link (by decide)) no

end

/-- The only ground obligation for the short case. -/
def Mixing (Ω : List (HF.Formula 1)) : Prop :=
  ∀ {n} {Γ : List (HF.Formula n)} {α : Fin 19 → Fin n}
    {θ H u β M t y σ C R κ p X D U B T},
    Query Ω Γ α θ H u β M t y σ C R κ p X D →
    Names Γ ⟨C,R,θ,targetSite α,u,σ,y⟩ X U B T →
    ∀ i a s v, (Pf Γ (.mem i σ) 24 ∨ i = σ) → Pf Γ (checkAt a i) 24 →
      Pf Γ (.mem v C) 512 → Pf Γ (entry R v p) (2^239+18) →
      Pf Γ (History ⟨C,R,α 16⟩ v a X s) (2^247) →
      Pf Γ (GoodAt ⟨C,R,α 16⟩ v a s U B T D) (2^247) →
    ∀ {e : Nat}, (∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m},
      Force.extend f Γ Δ → ∀ z,
        Pf Δ (Force.valid (targetSite (f ∘ α)) z) 512 →
        Pf Δ (cutF z (f θ) (f v)) 512 →
        Pf Δ (edge (targetSite (f ∘ α)) z (f t)) (2^244) →
        Protect Δ ⟨f C,f R,f θ,targetSite (f ∘ α),f u,f σ,f y⟩
          (f i) (f v) (f s) z → Pf Δ .bot e) →
      Pf Γ .bot (max moveBudget e + 2^244)

theorem Mixing.short (k : Mixing Ω) : ShortClosure Ω := by
  intro n Γ α θ H u β M t y σ C R κ p X D U B T h names i a s v hi ca vv vp hist ok e go
  refine k h names i a s v (.inl hi) ca vv vp hist ok ?_
  intro m Δ f j z vz cz zt bound
  have u := h.map j
  exact go j z (Protect.asLower bound (names.map j) u.paid u.order u.data
    (Union.preorderAt u.scope) (carry j vv) (carryCheck j ca)
    (carryPrefix j ok) vz cz zt)

end MixedHistory

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Power.Recode.Common
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSitePowerShortEarlier

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeInitialExclusionFour
section


/-! # Reading a forced first failure at one condition

Conjunction is negatively encoded. Each opening can refine the head,
so carry the earlier components to the final head by persistence.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion
open Q5Bounds.Q5 Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open GraphKit (depth depth_and)
open SetArithmetic (three)
open Force (Pf pad carry comp Site carryValid carryEdge)
open DC.First (tr previous nonemptyF descend chainJoin carryAt)
open Q5Bounds.Choice (solution)
open private Q5Bounds.Choice.total from Q5Bounds.Choice.Dependent
open HeadForcing.Dependent (openBoth)
variable {n m d k : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {w : Site n} {f : Fin n → Fin m}
  {C D N p r x t W κ η T q : Fin n} {σ : Fin 3 → Fin n}

theorem readFour {A B J Q : HF.Formula 3}
    (g : First.Guarded A) (jB : First.Guarded B) (jJ : First.Guarded J)
    (h : depth (andF A (andF B (andF J Q))) ≤ 140)
    (o : Force.Preorder Γ w) (vp : Pf Γ (Force.valid w p) 512)
    (s : Pf Γ (tr p w.carrier w.order σ (andF A (andF B (andF J Q)))) 120)
    (body : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ q, Pf Δ (.mem q (f w.carrier)) 0 → Pf Δ (entry (f w.order) q (f p)) (2^239+32) →
        Pf Δ (tr q (f w.carrier) (f w.order) (f ∘ σ) A) (2^241) →
        Pf Δ (tr q (f w.carrier) (f w.order) (f ∘ σ) B) (2^241) →
        Pf Δ (tr q (f w.carrier) (f w.order) (f ∘ σ) J) (2^241) →
        Pf Δ (tr q (f w.carrier) (f w.order) (f ∘ σ) Q) (2^241) →
        Pf Δ .bot d) :
    Pf Γ .bot (max d (2^240)+100) := by
  have h₁ : depth (andF B (andF J Q)) ≤ 140 := by rw [depth_and] at h; omega
  have h₂ : depth (andF J Q) ≤ 140 := by rw [depth_and] at h₁; omega
  have hp : depth A ≤ 140 := by rw [depth_and] at h; omega
  have hn : depth B ≤ 140 := by rw [depth_and] at h₁; omega
  refine pad (openBoth (σ:=σ) (e:=max d (2^239)+50) o vp g h s ?_) (by omega)
  intro m Δ f i u vu up early rest
  refine pad (openBoth (σ:=f ∘ σ)
    (e:=max d (2^239)+25) (o.map i) (pad vu (by decide)) jB h₁ rest ?_) (by omega)
  intro a Ξ r j v vv vu' inh last
  have early' := keep (k:=0) g hp (o.map i) vu j vv vu' early
  have ij := comp i j
  have v' := pad vv (by decide : 0 ≤ 512)
  have vp' := carryValid ij vp
  have vp₁ := chainJoin (o.map ij) vp' (pad (carryValid (w:=w.map f) (f:=r) j vu) (by decide)) v' vu'
    (carryEdge (w:=w.map f) (f:=r) j up)
  refine pad (openBoth (σ:=r ∘ f ∘ σ) (e:=d) (o.map ij) v' jJ h₂ last ?_) (by omega)
  intro b Ω l k q vq qv tot deny
  have e := comp ij k
  have qp := chainJoin (o.map e) (carryValid e vp) (carryValid (w:=w.map (r ∘ f)) (f:=l) k v') (pad vq (by decide))
    qv (carryEdge k (f:=l) (w:=w.map (r ∘ f)) vp₁)
  have first := keep (k:=1500) g hp (o.map ij) vv k vq qv early'
  have second := keep (k:=0) jB hn (o.map ij) vv k vq qv inh
  exact body e q vq (pad qp (by decide)) (pad first (by decide)) (pad second (by decide))
    (pad tot (by decide)) (pad deny (by decide))

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeInitialExclusionFour

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeInitialExclusionRead
section


/-! # Reading the four pieces of a local failure at a common refinement -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion
open Q5Bounds.Q5 Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open GraphKit (depth depth_and depth_ex depth_rename)
open SetArithmetic (three)
open Force (Pf pad)
open DC.First (previous nonemptyF)
open Q5Bounds.Choice (solution)
open private Q5Bounds.Choice.total from Q5Bounds.Choice.Dependent

variable {n d : Nat} {Γ : List (HF.Formula n)} {C D N p r x t W κ η T : Fin n}

theorem LocalFailure.read (s : LocalFailure Γ W κ p t η r x C D T)
    (o : Force.Preorder Γ ⟨C,D,N⟩)
    (body : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ q, Pf Δ (.mem q (f C)) 0 → Pf Δ (entry (f D) q (f p)) (2^239+32) →
        Pieces Δ q (f C) (f D) (f r) (f x) (f t) → Pf Δ .bot d) :
    Pf Γ .bot (max d (2^240)+100) := by
  have sz : depth (andF previous (andF nonemptyF
      (andF Q5Bounds.Choice.total (.imp solution .bot)))) ≤ 140 := by
    simp only [previous,nonemptyF,depth_and,depth,depth_rename,depth_ex]
    decide +kernel
  refine readFour (A:=previous) (B:=nonemptyF) (J:=Q5Bounds.Choice.total) (Q:=.imp solution .bot)
    (σ:=three r x t) (.every .arrow) .arrow (.every .arrow)
    sz o (pad s.valid (by decide)) s.failure ?_
  intro a Ξ y j b v e h₁ h₂ h₃ h₄
  rw [SetArithmetic.three_map] at h₁ h₂ h₃ h₄
  exact body j b v e ⟨h₁,h₂,h₃,h₄⟩

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeInitialExclusionRead

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeInitialExclusionMove
section


/-! # Applying a registered move to the two actual tuples

Specialize both blocks in their original slot order. Repetitions in the
tuples are allowed, including the two fixed parameters of the last test.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open GraphKit
open Force (Pf get ap pad)
open Measure.Pinned (registered emptyProof)
open SetArithmetic (rename)
open private Clause.keep Clause.slot Clause.block Clause.depth_block Clause.each
  Clause.depth_each Clause.extend Clause.at_keep Clause.at_slot Clause.moveLaw
  from Hub.LogicCost
open private Line.rename_comp Line.rename_and from Hub.ClassCost
open private Line.Ground.renameEntry from Q5Bounds.Q5.Lower.Frontend.CodeForceMP
variable {n k r d : Nat} {Γ : List (HF.Formula n)} {E : Fin n}

private theorem useBlock {f : Fin r → Fin n} {P : HF.Formula (r+k)}
    (h : Pf Γ (rename f (Clause.block k P)) d)
    (sz : depth P + k ≤ 1000) (σ : Fin k → Fin n) :
    Pf Γ (rename (Clause.extend f k σ) P) (d+2*k) := by
  induction k with
  | zero => exact h
  | succ k ih =>
    rw [Clause.block] at h
    have prev := ih (P:=.all P) h (by rw [depth]; omega) (σ ∘ Fin.succ)
    rw [Clause.extend]
    exact pad (prev.specialise (σ 0) (capGap (by rw [depth]; omega))) (by omega)

private theorem pack {f : Fin r → Fin n} {F : Fin k → HF.Formula r}
    (sz : depth (Clause.each F) ≤ 1000)
    (rows : ∀ i, Pf Γ (rename f (F i)) d) :
    Pf Γ (rename f (Clause.each F)) (d+2+24*k) := by
  induction k with
  | zero => exact pad (emptyProof Γ) (by omega)
  | succ k ih =>
    have b := capGap (p:=rename f (Clause.each F)) (by rwa [depth_rename])
    rw [Clause.each,Line.rename_and] at b ⊢
    rw [Clause.each,depth_and] at sz
    have tail := ih (F:=F ∘ Fin.succ) (by omega) (fun i => rows i.succ)
    exact pad ((rows 0).andI tail b) (by omega)

theorem tuple {P : HF.Formula k} {x y : Fin k → Fin n}
    (size : depth P ≤ 580) (arity : k ≤ 6)
    (law : Pf Γ (registered E (.move P)) 0)
    (edges : ∀ i, Pf Γ (entry E (x i) (y i)) d)
    (h : Pf Γ (rename x P) d) : Pf Γ (rename y P) (d+200) := by
  let e := Clause.keep (k:=1+k) k (Clause.keep (k:=1) k 0)
  let l := Clause.keep (k:=1+k) k ∘ Clause.slot (k:=1) k
  let r := Clause.slot (k:=1+k) k
  let F := fun i => entry e (l i) (r i)
  let Q := andF ((rename l P).imp (rename r P)) ((rename r P).imp (rename l P))
  let B := (Clause.each F).imp Q
  let g := Clause.extend (fun _ : Fin 1 => E) k x
  let u := Clause.extend g k y
  have z : depth (Clause.block (k:=1) k (Clause.block k B)) ≤ 650 :=
    (Clause.depth_law (.move P)).trans (show depth P + 5*k + 40 ≤ 650 by omega)
  rw [Clause.depth_block] at z
  have first := useBlock (P:=Clause.block k B) (f:=fun _ : Fin 1 => E)
    law (by omega) x
  rw [Clause.depth_block] at z
  have both := useBlock (P:=B) first (by omega) y
  have a : u ∘ l = x := by
    funext i
    simp only [u,l,g,Function.comp_apply,Clause.at_keep,Clause.at_slot]
  have b : u ∘ r = y := funext (Clause.at_slot g y)
  have key : u e = E := by simp only [u,g,e,Clause.at_keep]
  have depthB : depth (Clause.each F) ≤ 1000 := by
    unfold B at z
    rw [depth] at z
    omega
  have inputs := pack (Γ:=Γ) (f:=u) (d:=d) depthB (by
    intro i
    unfold F
    rw [Line.Ground.renameEntry,key,← Function.comp_apply (f:=u) (g:=l),
      ← Function.comp_apply (f:=u) (g:=r),a,b]
    exact edges i)
  change Pf Γ (rename u B) _ at both
  unfold B Q at both
  rw [rename,Line.rename_and,rename,rename,Line.rename_comp,Line.rename_comp,a,b] at both
  have out := (ap both inputs).left (capGap (by
    simp only [depth_and,depth,depth_rename]; omega))
  exact pad (ap out h) (by omega)

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeInitialExclusionMove

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeInitialExclusionTransfer
section



/-! # Moving a three-argument assertion in the forcing language

The six raw graph edges are for the head, the two parts of its order,
and the three free arguments of the assertion, in that order.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion
open Q5Bounds.Q5 Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open GraphKit (depth)
open SetArithmetic (three rename)
open Force (Pf pad)
open Measure.Pinned (registered)
open Q5Bounds.Choice.SetForcing
open Q5Bounds.Choice (solution)
open Source.Forcing.Realize
variable {n d : Nat} {Γ : List (HF.Formula n)}
  {E C D p r x t C' D' p' r' x' t' : Fin n}

private def args (p C D r x t : Fin n) : Fin 6 → Fin n :=
  Fin.cases p (Fin.cases C (Fin.cases D (three r x t)))

private theorem moveSlots (a : HF.Formula 3) (p C D r x t : Fin n) :
    rename (args p C D r x t) (atomic.translate a 0 1 2 Atomic.slots) =
      First.tr p C D (three r x t) a := by
  rw [Hierarchy.FirstHead.renameAtomic]
  have s : args p C D r x t ∘ Atomic.slots = three r x t := by
    funext i
    rfl
  rw [s]
  rfl

theorem transfer {P : HF.Formula 3} (sz : depth P ≤ 120)
    (law : Pf Γ (registered E (.move (atomic.translate P 0 1 2 Atomic.slots))) 0)
    (ep : Pf Γ (entry E p p') d) (ec : Pf Γ (entry E C C') d)
    (ed : Pf Γ (entry E D D') d) (er : Pf Γ (entry E r r') d)
    (ex : Pf Γ (entry E x x') d) (et : Pf Γ (entry E t t') d)
    (h : Pf Γ (First.tr p C D (three r x t) P) d) :
    Pf Γ (First.tr p' C' D' (three r' x' t') P) (d+200) := by
  rw [← moveSlots] at h ⊢
  have size : depth (atomic.translate P 0 1 2 Atomic.slots) ≤ 580 :=
    (Critical.forceDepth P _ _ _ _).trans (by omega)
  apply tuple size (by decide) law _ h
  exact Fin.cases ep (Fin.cases ec (Fin.cases ed
    (Fin.cases er (Fin.cases ex (Fin.cases et fun i => i.elim0)))))

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeInitialExclusionTransfer

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeInitialExclusionReject
section



/-! # The final clash in the larger order

One uses a registered move on the whole denial. The solution obtained
at the later condition need not be the image of a small name.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion
open Q5Bounds.Q5 Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open GraphKit (depth)
open SetArithmetic (three)
open Force (Pf pad)
open Measure.Pinned (registered)
open Q5Bounds.Choice (solution)
variable {n d h : Nat} {Γ : List (HF.Formula n)}
  {E C D p r x t C' D' p' r' x' t' v : Fin n}

theorem Pieces.reject (s : Pieces Γ p C D r x t)
    (law : Pf Γ (registered E (.move rejection)) 0)
    (ep : Pf Γ (entry E p p') (2^248)) (ec : Pf Γ (entry E C C') (2^248))
    (ed : Pf Γ (entry E D D') (2^248)) (er : Pf Γ (entry E r r') (2^248))
    (ex : Pf Γ (entry E x x') (2^248)) (et : Pf Γ (entry E t t') (2^248))
    (valid : Pf Γ (.mem v C') h) (edge : Pf Γ (entry D' v p') h)
    (yes : Pf Γ (First.tr v C' D' (three r' x' t') solution) d) :
    Pf Γ .bot (max (max (2^248+200) h) d + 5) := by
  have sz : depth (.imp solution .bot) ≤ 120 := by decide +kernel
  have denied := transfer sz law ep ec ed er ex et (pad s.denied (by decide))
  have clash := First.applyAt (sz.trans (by decide)) denied valid edge yes
  exact pad clash (by omega)

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeInitialExclusionReject

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeInitialCheapSeven
section


/-! # The seven live names need no graph movement

The graph and its domain were hereditary at the original declaration.
Lift those two proofs directly, without paying for all the section laws.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open CodeInduction CodeInduction.Quot
open Proof
open RawUnion (Idx)
open Graph (up)
open Stored (H)
open private Stored.grow from Hub.ForcingGraphEntrySet
open private Assemble.graphLive from Hub.ForcingGraphDownBase
open private Gap.regionLive from Hub.ForcingGraphGapDomain
open private shortY from Hub.CodeInitialRawSection

private theorem retain {x : Idx before} (h : H opened x 100) :
    H Early.scope (up (up x)) 200 :=
  Stored.grow ((((h.lift .raw).weaken first).lift .raw).weaken second)

private theorem atRanksGuard {x : Idx env} (h : H Early.scope x 200) :
    H scope (arrive x) 1000000 :=
  Stored.grow (((((h.lift .raw).weaken Third.law).lift .raw).weaken (ranked (up L))).lift .raw
    |>.weaken (ranked (up Third.Y)))

theorem cheapSeven : ∀ i, H scope (seven i) 1000000 := by
  have hk := ((readRank (P:=Third.scope) (up L)).1.lift .raw).weaken (ranked (up Third.Y))
  have ht := (readRank (P:=leftCtx) (up Third.Y)).1
  exact Fin.cases (atRanksGuard (retain Assemble.graphLive)) (Fin.cases (atRanksGuard liveW) <|
    Fin.cases (atRanksGuard (retain Gap.regionLive)) <| Fin.cases (atRanksGuard liveL) <|
    Fin.cases (Stored.grow shortY) <| Fin.cases (Stored.grow hk) <|
    Fin.cases (Stored.grow ht) fun i => i.elim0)

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeInitialCheapSeven

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeInitialBridge
section




/-! # Pay for the graph laws once before entering the exclusion argument -/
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

open Source.Forcing.Realize.Critical
open GraphKit.Orders (carrierF edgeF)
open Hierarchy.FirstHead (bad)

private def rejection : HF.Formula 1 := (VonNeumannArithmetic.ex container).imp .bot

private theorem readFailureAux {n} {F : Ctx} (x : Fin n) (ρ : Fin n → Raw F) (p : HF.Formula 1) :
    ambient ((rename (fun _ => x) p).imp .bot) ρ = ambient (p.imp .bot) (fun _ => ρ x) := by
  rw [ambient,Local.ambientRename]
  rfl

private theorem readFailure {n} {F : Ctx} (x : Fin n) (ρ : Fin n → Raw F) :
    ambient ((bad x).imp .bot) ρ = ambient rejection (fun _ => ρ x) :=
  readFailureAux x ρ (VonNeumannArithmetic.ex container)

private theorem finishUp {d : Nat} (b : D scope (atGraph kappa rejection) d)
    (bd : d + 4 ≤ ceiling) : Exclusion := by
  have u := (liftAtGraph ((liftAtGraph b).weaken (recordAt edgeF kappa))).weaken
    (recordAt carrierF (up kappa))
  rw [Exclusion,readFailure]
  exact u.enlarge le_rfl bd

private theorem arithmetic {n : Nat} (l : n ≤ 2^240) :
    max (2^253+2^243) (1000000 + 2^252) + 3*n + 4 ≤ ceiling := by
  unfold ceiling
  omega

private theorem smallGoalAux (p : HF.Formula 7) (b : GraphKit.depth p ≤ 623) :
    price (p.imp .bot) ≤ K := by
  rw [price,GraphKit.depth,GraphKit.depth]
  unfold K
  omega

private theorem smallGoal : price ((bad (5 : Fin 7)).imp .bot) ≤ K :=
  smallGoalAux _ (Hierarchy.FirstHead.badDepth _)

private theorem applyBound {d : Nat} (a : D scope
    (Line.read ((bad 5).imp .bot) (nm ∘ seven)) d) (l : d + 4 ≤ ceiling) : Exclusion := by
  rw [Line.read_ambient,readFailure] at a
  exact finishUp a l

private theorem moveUp {Θ : List (HF.Formula 7)}
    (s : Shared Θ) (cost : ∀ p ∈ Θ, price p ≤ K) (len : Θ.length ≤ 2^240)
    (h : Pf Θ ((bad 5).imp .bot) (2^252)) : Exclusion :=
  applyBound (h.transportShared le_rfl s cheapSeven cost smallGoal) (arithmetic len)

/-- A local refutation in the world containing the eight actual witnesses
suffices. The earlier carrier and relation names play no role in this step. -/
theorem Exclusion.ofChallenge {Φ : List (HF.Formula 7)}
    (s : Shared Φ) (cost : ∀ p ∈ Φ, price p ≤ K) (len : Φ.length ≤ 2^239)
    (stable : Exclusion.Stable Φ) (challenge : Exclusion.Challenge Φ) : Exclusion := by
  obtain ⟨Θ,n,h,t,c⟩ := assembleBounded
  refine moveUp (Shared.append (Shared.append Exclusion.paid s) t) ?_ ?_ (Exclusion.pure c stable challenge)
  · intro p hp
    rcases List.mem_append.mp hp with h'|h'
    · exact (List.mem_append.mp h').elim (Exclusion.priceTests 0 p) (cost p)
    · exact h p h'
  · have l : (Exclusion.testsAt (0 : Fin 7)).length = 3 := rfl
    rw [List.length_append,List.length_append]
    omega

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeInitialBridge

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeInitialExclusionSolution
section





/-! # From a positive solution at a stronger condition to exclusion -/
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

open SetArithmetic (three)
open Q5Bounds.Choice (solution)

/-- A positive solution is needed only at a refinement in the higher order.
There is no requirement that the solution itself have a graph preimage. -/
def Deliver (Γ : List (HF.Formula n)) (g q t C B r x : Fin n) : Prop :=
  ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    Pf Δ (entry (f g) (f q) (f q)) (2^248) →
    Pf Δ (entry (f g) (f t) (f t)) (2^248) →
    ∀ v, Pf Δ (.mem v (f C)) (2^250) → Pf Δ (entry (f B) v (f q)) (2^250) →
    Pf Δ (First.tr v (f C) (f B) (three (f r) (f x) (f t)) solution) (2^250) →
    Pf Δ .bot (2^250+5)

theorem deliver {q C' B' r' x' : Fin n}
    (law : Pf Γ (registered E (.move rejection)) 0)
    (a : Images Γ E C B r x l C' B' r' x') (b : Pieces Γ q C B r x t) :
    Deliver Γ E q t C' B' r' x' := by
  intro m Δ f i eq et v valid edge yes
  have z := a.map i
  exact (b.map i).reject (renLaw _ i law) eq (pad z.carrier (by decide)) (pad z.order (by decide))
    (pad z.rule (by decide)) (pad z.range (by decide)) et valid edge yes

/-- All seven original names are still available at the point of invocation,
as are the two orders, their laws, and the four rows in the same graph. -/
def Solve (Φ : List (HF.Formula 7)) : Prop :=
  ∀ {n} {Γ : List (HF.Formula n)} {f : Fin 7 → Fin n}, Force.extend f Φ Γ →
    Initial.Context Γ (f 0) (f 1) (f 2) (f 3) (f 4) (f 5) (f 6) →
    Pf Γ (atIndex GraphKit.Orders.both (f 5)) (2^241) →
    ∀ p t η r x C B T C' B' r' x' q,
    LocalFailure Γ (f 1) (f 5) p t η r x C B T →
    Images Γ (f 0) C B r x (f 6) C' B' r' x' →
    SiteAt Γ C B (f 5) → SiteAt Γ C' B' (f 6) →
    Pf Γ (.mem q C) 0 → Pf Γ (entry B q p) (2^239+32) →
    Pieces Γ q C B r x t → Deliver Γ (f 0) q t C' B' r' x' →
    Pf Γ .bot (2^250+2^249)

private def assumptions (Φ : List (HF.Formula 7)) :=
  laws (0 : Fin 7) ++ (orderTheory ++ (scopeTests 0 ++ Φ))

private theorem invoke {Φ : List (HF.Formula 7)} (solve : Solve Φ) :
    Challenge (assumptions Φ) := by
  intro n Γ f h c o p t η r x C B T z
  have g : Force.extend f (scopeTests 0) Γ := fun _ i => h _ (List.mem_append_right _
    (List.mem_append_right _ (List.mem_append_left _ i)))
  have ord : Force.extend f orderTheory Γ := fun _ i =>
    h _ (List.mem_append_right _ (List.mem_append_left _ i))
  have more : Force.extend f Φ Γ := fun _ i => h _ (List.mem_append_right _
    (List.mem_append_right _ (List.mem_append_right _ i)))
  have left := h _ (List.mem_append_left _ (.head _))
  have right := h _ (List.mem_append_left _ (.tail _ (.head _)))
  rw [registered,Line.rename_comp] at left right
  have yes : Pf Γ (registered (f 0) (.move rejection)) 0 := get left
  obtain ⟨lo,hi⟩ := limits c o (get right)
  let a := 2^250 + 2^249
  refine pad (withImages (d:=a+118) c z (scopeAt g) ?_) (by unfold a; decide)
  intro m Δ ρ j C' B' r' x' im
  have z' := z.map j
  have low := carry j lo
  have high := carry j hi
  rw [renIndex] at low high
  have u := comp ord j
  refine pad (withSite (d:=a+109) u (pad z'.carrier (by decide)) (pad z'.order (by decide))
    low ?_) (by unfold a; decide)
  intro Ξ i s
  have im' := im.map i
  have hl := carry i high
  rw [renIndex] at hl
  refine pad (withSite (d:=a+100) (comp u i) im'.highCarrier im'.highOrder hl ?_) (by unfold a; decide)
  intro Ω k w
  have prior := comp (comp j i) k
  refine pad ((z.map prior).read (d:=a) ((s.map k).pre C') ?_) (by unfold a; decide)
  intro b Δ' ψ l q v below pieces
  have last := comp prior l
  have order := carry last o
  rw [renIndex] at order
  have im'' := im'.map (comp k l)
  exact solve (comp more last) (c.map last) order _ _ _ _ _ _ _ _ _ _ _ _ _ (z.map last) im''
    (s.map (comp k l)) (w.map l) v below pieces (deliver (renLaw _ last yes) im'' pieces)

theorem ofSolution {Φ : List (HF.Formula 7)}
    (s : Shared Φ) (cost : ∀ p ∈ Φ, price p ≤ K) (len : Φ.length ≤ 2^238)
    (stable : Stable Φ) (solve : Solve Φ) : Exclusion := by
  have L : Stable (laws (0 : Fin 7)) := by
    intro m f g h
    simp only [laws,List.map_cons,List.map_nil,registered,Line.rename_comp,Function.comp_def,h]
  have O : Stable orderTheory := Stable.closedMap DC.First.ordList id
  have S : Stable (scopeTests (0 : Fin 7)) := by
    intro m f g h
    rw [scopeMap,scopeMap,h]
  refine ofChallenge (Φ:=assumptions Φ)
    (Shared.append lawsPaid (Shared.append orderPaid (Shared.append scopePaid s))) ?_ ?_
      (L.append (O.append (S.append stable))) (invoke solve)
  · intro p h
    rcases List.mem_append.mp h with i|i
    · exact lawsCost _ i
    rcases List.mem_append.mp i with j|j
    · exact orderCost _ j
    exact (List.mem_append.mp j).elim (scopePrice 0 p) (cost p)
  · have lo := orderLength
    have ln : (laws (0 : Fin 7)).length = 2 := rfl
    simp only [assumptions,List.length_append,scopeLength]
    omega

end Exclusion

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeInitialExclusionSolution

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeInitialExclusionFixedAt
section



/-! # Both fixed points at the original height

Every level U computed at the rank of L satisfies U ⊆ L. This one
inclusion suffices for fixedness. For a condition, use the level witness
in its diagonal row. For a check name, take any level at the same rank
and use the check induction there.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion
open Q5Bounds.Q5 Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open GraphKit (depth)
open GraphKit.Orders (regularF inLevelF dep_in relationF dep_relation)
open GraphKit.Premise (atIndex)
open Force (Pf pad get carry)
open Order.Compose (Hit done level renLevel renIn renReg small)
open Hierarchy.FirstHead
open private Line.rename_and from Hub.ClassCost

variable {n : Nat} {Γ : List (HF.Formula n)}
  {E W R L Y κ l C B q t η U : Fin n}

private theorem fixedLevel (c : Initial.Core Γ E W R L Y κ l) (u : Pf Γ (level κ U) 0) :
    Pf Γ (CheckLow.fixed E U) 741 := by
  let i := Order.added (HF.Formula.mem 0 U.succ) Γ
  have a := c.map i
  have h := carry i u
  rw [renLevel] at h
  have v := a.upper.backward (u:=U.succ) (x:=0) a.first h (get List.mem_cons_self)
  exact (done (a.point v)).imp.all (small (CheckLow.fixedDepth ..))

private theorem diagonallyLow (s : SiteAt Γ C B κ) (v : Pf Γ (.mem q C) 0) :
    Pf Γ (inLevelF q κ) 203 := by
  have a := Order.Compose.Joint.Ordinals.diagonalAt (s:=κ) s.carrier v
  have h := Hit.mk a (small (dep_relation ..))
  rw [relationF,Q5Bounds.Choice.SetForcing.StageTest.template] at h
  refine h.elim (e:=48) ?_ (small (dep_in ..))
  rw [renIn]
  exact done (Order.Compose.unpack h.opened.right.pf).left.pf

theorem conditionFixedShort (c : Initial.Core Γ E W R L Y κ l)
    (s : SiteAt Γ C B κ) (v : Pf Γ (.mem q C) 0) :
    Pf Γ (entry E q q) 1024 := by
  have h := Hit.mk (diagonallyLow s v) (small (dep_in ..))
  let P := andF (level κ.succ 0) (.mem q.succ 0)
  change Hit Γ (ex P) 203 at h
  let j := Order.added P Γ
  have u := h.opened.left.pf
  have qU := h.opened.right.pf
  let i := Force.addContext (P::Γ.map (SetArithmetic.rename Fin.succ)) (level κ.succ 0)
  have g := fixedLevel ((c.map j).map i) (U:=0) (get List.mem_cons_self)
  have g' := (g.inlineProof u).allE q.succ
  have e : Pf _ ((HF.Formula.mem q.succ 0).imp (entry E.succ q.succ q.succ)) 767 :=
    g'.enlarge (of_decide_eq_true rfl) le_rfl
  refine pad (h.elim (p:=entry E q q) (e:=768) ?_ (of_decide_eq_true rfl)) (by decide)
  rw [Decide.Graph.entryEq]
  exact done (Force.ap e qU)

theorem conditionFixed (c : Initial.Core Γ E W R L Y κ l)
    (s : SiteAt Γ C B κ) (v : Pf Γ (.mem q C) 0) :
    Pf Γ (entry E q q) (2^248) :=
  pad (conditionFixedShort c s v) (by decide)

theorem checkFixed (c : Initial.Core Γ E W R L Y κ l)
    (s : SiteAt Γ C B κ) (rules : GroundRules.Ready Γ CheckLow.rules)
    (ηκ : Pf Γ (.mem η κ) 72) (tag : Pf Γ (Force.checkAt t η) 120) :
    Pf Γ (entry E t t) (2^248) := by
  have h := c.upper.total κ
  have m := s.limit
  rw [atIndex,GraphKit.Orders.limitStage,Line.rename_and] at m
  have a : Pf Γ (regularF κ) 24 :=
    m.left (capGap (by rw [← Line.rename_and,GraphKit.depth_rename]; decide +kernel))
  let i := Order.added (level κ.succ 0) Γ
  have b := carry i a
  have u := carry i tag
  rw [renReg] at b
  rw [Decide.renCheck] at u
  have fixed := fixedLevel (c.map i) (U:=0) h.opened.pf
  have family := CheckLow.projected (rules.map i) (pad b (by decide))
    (pad h.opened.pf (by decide)) (pad fixed (by decide))
  have e := CheckLow.atCheck family (carry i ηκ) u
  refine pad (h.elim (p:=entry E t t) (e:=Force.T+4126) ?_ (of_decide_eq_true rfl)) (by decide)
  rw [Decide.Graph.entryEq]
  exact done e

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeInitialExclusionFixedAt

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeInitialExclusionFixed
section


/-! # Eliminating the two fixed-point premises of the solution request

The caller only needs to present a positive solution at a stronger
condition in the larger order. The condition and the checked ordinal
have been fixed before that condition is chosen.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion
open Q5Bounds.Q5 Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CutoffCompactness ScopeCalculus MoveLive
open CodeInduction
open CodeInduction.Quot
open SetArithmetic (three)
open GraphKit (depth depth_rename)
open GraphKit.Premise (atIndex)
open Force (Pf K)
open Hierarchy.FirstHead
open GroundRules (Ready)
open Q5Bounds.Choice (solution)
open Source.Forcing.Realize.Critical
open private Stored.grow from Hub.ForcingGraphEntrySet

variable {n : Nat} {Γ : List (HF.Formula n)} {E q t C B r x : Fin n}

def fixedTheory : List (HF.Formula 7) :=
  CheckLow.rules.map (fun r => Order.closed 7 r.sentence)

theorem fixedPaid : Shared fixedTheory := by
  refine ⟨liveSeven,?_⟩
  intro p hp
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hp
  rw [Line.read_ambient,Order.closed,Local.ambientRename,
    show (nm ∘ seven) ∘ (Fin.elim0 : Fin 0 → Fin 7) = Fin.elim0 from funext fun i => i.elim0]
  exact Stored.grow (atRanks (CheckLow.paidAtInput z hz))

private theorem depthClose {m} (p : HF.Formula m) :
    depth (Foundation.close p) = depth p + m := by
  induction m with
  | zero => rfl
  | succ m ih => rw [Foundation.close,ih,depth]; omega

theorem fixedCost (p : HF.Formula 7) (hp : p ∈ fixedTheory) : price p ≤ K := by
  obtain ⟨z,_,rfl⟩ := List.mem_map.mp hp
  have h := z.safe
  rw [price,Order.closed,depth_rename,GroundRules.Rule.sentence,depthClose]
  unfold K
  omega

theorem fixedLength : fixedTheory.length = 15 := rfl

def Reply (Γ : List (HF.Formula n)) (q t C B r x : Fin n) : Prop :=
  ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ v, Pf Δ (.mem v (f C)) (2^250) → Pf Δ (entry (f B) v (f q)) (2^250) →
    Pf Δ (First.tr v (f C) (f B) (three (f r) (f x) (f t)) solution) (2^250) →
    Pf Δ .bot (2^250+5)

theorem Deliver.reply (a : Deliver Γ E q t C B r x)
    (eq : Pf Γ (entry E q q) (2^248)) (et : Pf Γ (entry E t t) (2^248)) :
    Reply Γ q t C B r x := by
  intro m Δ f i
  have q' := Force.carry i eq
  have t' := Force.carry i et
  rw [Decide.Graph.entryEq] at q' t'
  exact a i q' t'

def Positive (Φ : List (HF.Formula 7)) : Prop :=
  ∀ {n} {Γ : List (HF.Formula n)} {f : Fin 7 → Fin n}, Force.extend f Φ Γ →
    Initial.Context Γ (f 0) (f 1) (f 2) (f 3) (f 4) (f 5) (f 6) →
    Pf Γ (atIndex GraphKit.Orders.both (f 5)) (2^241) →
    ∀ p t η r x C B T C' B' r' x' q,
    LocalFailure Γ (f 1) (f 5) p t η r x C B T →
    Images Γ (f 0) C B r x (f 6) C' B' r' x' →
    SiteAt Γ C B (f 5) → SiteAt Γ C' B' (f 6) →
    Pf Γ (.mem q C) 0 → Pf Γ (entry B q p) (2^239+32) →
    Pieces Γ q C B r x t → Reply Γ q t C' B' r' x' →
    Pf Γ .bot (2^250+2^249)

theorem Positive.solve {Φ : List (HF.Formula 7)} (a : Positive Φ) :
    Solve (fixedTheory ++ Φ) := by
  intro n Γ f i c o p t η r x C B T C' B' r' x' q z images low high v qp parts deliver
  have paid : Ready (fixedTheory ++ Φ) CheckLow.rules := GroundRules.ready _ _
  have j : Force.extend f Φ Γ := fun _ h => i _ (List.mem_append_right _ h)
  exact a j c o p t η r x C B T C' B' r' x' q z images low high v qp parts
    (deliver.reply (conditionFixed c.toCore low v)
      (checkFixed c.toCore low (paid.map i) z.shorter z.check))

theorem ofPositive {Φ : List (HF.Formula 7)}
    (s : Shared Φ) (cost : ∀ p ∈ Φ, price p ≤ K) (len : Φ.length ≤ 2^237)
    (stable : Stable Φ) (a : Positive Φ) : Exclusion := by
  refine ofSolution (Shared.append fixedPaid s) ?_ ?_
    (by have z : Stable fixedTheory := Stable.closedMap CheckLow.rules _; exact fun {_} f g e => Stable.append z stable f g e) a.solve
  · intro p h
    exact (List.mem_append.mp h).elim (fixedCost p) (cost p)
  · rw [List.length_append,fixedLength]; omega

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeInitialExclusionFixed

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeInitialExclusionFoundation
section



/-! # Equality on arbitrary names in the larger order

The two inductions for equality use an ordinary five-slot template.
Only its carrier, order and auxiliary coordinate change at the new site.
The graph equations use the same closed inputs at every site.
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
open SetArithmetic (rename)
open Force (Pf K pad carry)
open Foundation.AtomicInduction (Predicate reflexiveTest transitiveTest instanceFor
  progressFor moveIH reflexivity transitivity)
open DC.First (graphList graphLaws graphSets schema site fitsSchema)
open Line.Ground (inductionF)
open private RawCollect.innerP RawCollect.middleP RawCollect.outerP
  RawCollect.innerEq RawCollect.middleEq RawCollect.outerEq
  from Hub.CodeUnionQuotient
open private Stored.grow from Hub.ForcingGraphEntrySet
open private Line.rename_comp from Hub.ClassCost


def foundationTheory : List (HF.Formula 7) :=
  (DC.First.add graphList).map (Order.closed 7)

private theorem shortGraph (p : HF.Formula 0) (h : p ∈ DC.First.add graphList) :
    Stored.D context (ambient p Fin.elim0) (2^253+2^240) := by
  simp only [DC.First.add,graphList,List.mem_cons] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|h
  · exact (GroundRules.inductionAt (schema reflexiveTest) (by decide) (fitsSchema _)).enlarge (by decide) (by decide)
  · exact (GroundRules.inductionAt (schema transitiveTest) (by decide) (fitsSchema _)).enlarge (by decide) (by decide)
  · rw [RawCollect.innerEq]
    exact (RawCollect.atFive (P:=RawCollect.innerP)
      ((Atoms.Equation.cellDepth ..).trans (by decide))).enlarge (by decide) (by decide)
  · rw [RawCollect.middleEq]
    exact (RawCollect.atFive (P:=RawCollect.middleP)
      ((Atoms.Equation.rowDepth ..).trans (by decide))).enlarge (by decide) (by decide)
  · rw [RawCollect.outerEq]
    exact (RawCollect.atFour (P:=RawCollect.outerP)
      ((Atoms.Equation.blockDepth ..).trans (by decide))).enlarge (by decide) (by decide)
  · exact RawSeparate.ground.enlarge (by decide) (by decide)
  · exact RawUnion.ground.enlarge (by decide) (by decide)
  · exact Pairing.ground.enlarge (by decide) (by decide)
  · exact (RawSeparate.startLaws _ h).enlarge (by decide) (by decide)

theorem foundationPaid : Shared foundationTheory := by
  refine ⟨liveSeven,?_⟩
  intro p hp
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
  rw [Line.read_ambient,Order.closed,Local.ambientRename,
    show (nm ∘ seven) ∘ (Fin.elim0 : Fin 0 → Fin 7) = Fin.elim0 from funext fun i => i.elim0]
  exact Stored.grow (atRanks (shortGraph q hq))

private theorem inductionPrice (A : Predicate) :
    price (Order.closed 7 (Foundation.close (inductionF (schema A)))) ≤ K := by
  rw [price,Order.closed,depth_rename,depthClose,Line.Ground.depth_induction]
  have h := fitsSchema A
  unfold K
  omega

theorem foundationCost (q : HF.Formula 7) (h : q ∈ foundationTheory) : price q ≤ K := by
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp h
  rcases List.mem_cons.mp hp with rfl|hp
  · exact inductionPrice _
  rcases List.mem_cons.mp hp with rfl|hp
  · exact inductionPrice _
  apply capGap
  rw [Order.closed,depth_rename]
  simp only [graphList,RawSeparate.laws,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

theorem foundationLength : foundationTheory.length = 12 := rfl

variable {n : Nat} {Γ : List (HF.Formula n)} {f : Fin 7 → Fin n}

private theorem haveLaw (j : Force.extend f foundationTheory Γ)
    (p : HF.Formula 0) (h : p ∈ DC.First.add graphList) :
    Order.closed n p ∈ Γ := by
  have a := j _ (List.mem_map_of_mem (f:=Order.closed 7) h)
  rw [Order.closed,Line.rename_comp,show f ∘ (Fin.elim0 : Fin 0 → Fin 7) =
    Fin.elim0 from funext fun i => i.elim0] at a
  exact a

private theorem closedGraph (j : Force.extend f foundationTheory Γ) :
    Atoms.Equation.Closed Γ graphLaws := by
  intro p hp
  obtain ⟨q,hq,eq⟩ := List.mem_map.mp hp
  have g := haveLaw j q (.tail _ (.tail _ hq))
  have k := congrArg (rename (fun _ : Fin 1 => f 0)) eq
  simp only [closedAtInput,Line.rename_comp,show (fun _ : Fin 1 => f 0) ∘
      (Fin.elim0 : Fin 0 → Fin 1) = Fin.elim0 from funext fun i => i.elim0] at k
  rwa [← k]

private theorem ordinary (j : Force.extend f foundationTheory Γ)
    (A : Predicate) (h : Foundation.close (inductionF (schema A)) ∈ DC.First.add graphList)
    (w : Force.Site n) : Pf Γ (instanceFor A w) (2^243) := by
  let P := Foundation.close (inductionF (schema A))
  let Θ := Order.closed 5 P :: Stored.theory 5
  have g : Pf Θ (instanceFor A site) (2^243) := by
    apply Foundation.Chain.atomicProof A ((Stored.env 5).push _)
    refine Foundation.reopen ?_ (by decide) List.mem_cons_self
    rw [Line.Ground.depth_induction]
    exact (Nat.add_le_add_right (fitsSchema A) 5).trans (by decide)
  let σ : Fin 5 → Fin n := Fin.cases w.names (Fin.cases w.names
    (Fin.cases w.carrier (Fin.cases w.order (fun _ => w.names))))
  have e : Force.extend σ Θ Γ := by
    intro p hp
    obtain ⟨q,hq,rfl⟩ : ∃ q ∈ P :: RawSeparate.laws, Order.closed 5 q = p :=
      List.mem_map.mp (show p ∈ (P :: RawSeparate.laws).map (Order.closed 5) from hp)
    rw [Order.closed,Line.rename_comp,show σ ∘ (Fin.elim0 : Fin 0 → Fin 5) =
      Fin.elim0 from funext fun i => i.elim0]
    apply haveLaw j
    rcases List.mem_cons.mp hq with rfl|hq
    · exact h
    · exact .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ hq)))))))
  have a := carry e g
  simp only [instanceFor,progressFor,rename,moveIH,A.move] at a ⊢
  exact a

theorem foundation (j : Force.extend f foundationTheory Γ) {w : Force.Site n}
    (o : Force.Preorder Γ w) : Foundation.Data Γ w := by
  have u : Atoms.EqLogic.Expansion Γ w := graphSets.expansionAt ⟨.head _, .tail _ (.head _),
    .tail _ (.tail _ (.head _))⟩ (closedGraph j) w
  refine ⟨Atoms.Equation.lawsAt o u,u,?_⟩
  intro m Δ g i
  exact ⟨reflexivity (o.map i) (u.map i) (ordinary (Force.comp j i) reflexiveTest (.head _) _),
    transitivity (o.map i) (u.map i) (ordinary (Force.comp j i) transitiveTest (.tail _ (.head _)) _)⟩

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeInitialExclusionFoundation

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeInitialExclusionRow
section



/-! # One row of a solution, at one ground index

The sequence name is shared. The prefix, value and condition witnessing
one row can vary with the index and the condition being answered.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion
open Q5Bounds.Q5 Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open CodeInduction.ForcedFinish
open SetArithmetic (rename three)
open GraphKit (depth)
open Force (Pf Site pad ap)
open DC.First
open Q5Bounds.Choice (seqFormula solution)
open HeadForcing.Dependent (History Link atIndex nextLaw runLaw)
open HeadForcing.Dependent.Transition (forceBoth forceEx)

variable {n : Nat} {Γ : List (HF.Formula n)} {w : Site n} {q t R X u i s y : Fin n}

def agrees : HF.Formula 3 :=
  .all (.imp (.mem 0 3) (.all (.imp (entry 3 1 0) (entry 2 1 0))))

structure RowAt (Γ : List (HF.Formula n)) (w : Site n) (q R X u i s y : Fin n) : Prop where
  hist : Pf Γ (History w q i X s) (2^249)
  common : Pf Γ (tr q w.carrier w.order (three u s i) agrees) (2^249)
  value : Pf Γ (Link w q u i y) (2^249)
  transition : Pf Γ (Link w q R s y) (2^249)

attribute [local irreducible] Q5Bounds.Choice.SetForcing.Atomic.translate

private theorem present {σ : Fin 7 → Fin n}
    (A : Foundation.Data Γ w) (O : Force.Preorder Γ w) (vq : Pf Γ (Force.valid w q) 512)
    (row : RowAt Γ w q (σ 4) (σ 5) (σ 3) (σ 2) (σ 1) (σ 0)) :
    Pf Γ (tr q w.carrier w.order σ atIndex) (2^249+4800) := by
  unfold atIndex
  refine forceBoth (P:=seqFormula (1:Fin 7) 2 5) (S:=andF (rename (three 3 1 2) agrees) (andF (entry 3 2 0) (entry 4 1 0)))  (d:=2^249) (e:=2^249+3200) A O vq (.inl .arrow) .arrow (by decide +kernel) ?_ ?_
  · rw [show seqFormula (1:Fin 7) 2 5 = rename (three 1 2 5) (seqFormula 0 1 2) by rfl,
      reindex,SetArithmetic.three_map]
    exact row.hist
  refine forceBoth (P:=rename (three (3:Fin 7) 1 2) agrees) (S:=andF (entry 3 2 0) (entry 4 1 0))  (d:=2^249) (e:=2^249+1600) A O vq (.inl (.every .arrow)) .arrow (by decide +kernel) ?_ ?_
  · rw [reindex,SetArithmetic.three_map]
    exact row.common
  refine forceBoth (P:=entry (3:Fin 7) 2 0) (S:=entry 4 1 0)  (d:=2^249) (e:=2^249) A O vq (.inl .arrow) .arrow (by decide +kernel) ?_ ?_
  · rw [show entry (3:Fin 7) 2 0 = rename (three 3 2 0) (entry 0 1 2) by rfl,
      reindex,SetArithmetic.three_map]
    exact row.value
  · rw [show entry (4:Fin 7) 1 0 = rename (three 4 1 0) (entry 0 1 2) by rfl,
      reindex,SetArithmetic.three_map]
    exact row.transition

theorem RowAt.emit (row : RowAt Γ w q R X u i s y) (A : Foundation.Data Γ w)
    (O : Force.Preorder Γ w) (vq : Pf Γ (Force.valid w q) 512) (t : Fin n) :
    Pf Γ (tr q w.carrier w.order (Fin.cases i (Fin.cases u (three R X t)))
      (ex (ex atIndex))) (2^249+7800) := by
  refine forceEx (φ:=ex atIndex) (d:=2^249+6300) (i:=s) O vq .arrow (by decide +kernel) ?_
  refine forceEx (φ:=atIndex) (d:=2^249+4800) (i:=y) O vq .arrow (by decide +kernel) ?_
  exact present A O vq row

theorem emitSolution (A : Foundation.Data Γ w) (O : Force.Preorder Γ w)
    (vq : Pf Γ (Force.valid w q) 512) (hist : Pf Γ (History w q t X u) (2^249))
    (rows : Pf Γ (tr q w.carrier w.order (Fin.cases u (three R X t)) nextLaw) (2^249+2^248)) :
    Pf Γ (tr q w.carrier w.order (three R X t) solution) (2^250) := by
  refine pad (forceEx (i:=u) (φ:=runLaw) (d:=2^249+2^248+1600)
    O vq .arrow (by decide +kernel) ?_) (by decide)
  refine forceBoth (d:=2^249) (P:=seqFormula (0:Fin 4) 3 2) (S:=nextLaw)
    A O vq (.inl .arrow) (.every .arrow) (by decide +kernel) ?_ rows
  rw [show seqFormula (0:Fin 4) 3 2 = rename (three 0 3 2) (seqFormula 0 1 2) by rfl,
    reindex,SetArithmetic.three_map]
  exact hist

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeInitialExclusionRow

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeInitialExclusionDeny
section



/-! # From ground rows to the quantifier over arbitrary names

To deny a row at an arbitrary index is to deny it below every stronger
condition. Decode the index once under this denial and transport the
denial to the checked representative. A row for that representative
now suffices at any further refinement.
-/
set_option pp.maxSteps 1800
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion
open Q5Bounds.Q5 Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open CodeInduction.ForcedFinish
open SetArithmetic (three)
open GraphKit (depth)
open Force (Pf Site pad ap comp carry checkAt edge carryValid carryEdge)
open DC.First
open Q5Bounds.Choice (solution)
open HeadForcing.Dependent (History atIndex nextLaw)
open Atoms.EqLogic (eqAt memAt)
open Decide (carryCheck)
open private lower from Hub.CodeSiteBuildRows

variable {n : Nat} {Γ : List (HF.Formula n)} {w : Site n} {p q t η R X u i a : Fin n}

def Dense (Γ : List (HF.Formula n)) (w : Site n) (q η R X u : Fin n) : Prop :=
  ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ v d a, Pf Δ (Force.valid (w.map f) v) 512 → Pf Δ (edge (w.map f) v (f q)) (2^239) →
      Pf Δ (.mem d (f η)) 24 → Pf Δ (checkAt a d) 24 →
      (∀ {k} {Ξ : List (HF.Formula k)} {g : Fin m → Fin k}, Force.extend g Δ Ξ →
        ∀ z s y, Pf Ξ (Force.valid (w.map (g ∘ f)) z) 512 →
          Pf Ξ (edge (w.map (g ∘ f)) z (g v)) (2^239) →
          RowAt Ξ (w.map (g ∘ f)) z (g (f R)) (g (f X)) (g (f u)) (g a) s y →
          Pf Ξ .bot (2^249+2^245)) →
      Pf Δ .bot (2^249+2^247)

private theorem forcedBot {k} {σ : Fin 5 → Fin n} (h : Pf Γ (tr q w.carrier w.order σ .bot) k) : Pf Γ .bot k := h

attribute [local irreducible] Q5Bounds.Choice.SetForcing.Atomic.translate

def denial : HF.Formula 5 := .all (.imp (ex atIndex) .bot)

theorem denyChecked {σ : Fin 4 → Fin n}
    (A : Foundation.Data Γ w) (O : Force.Preorder Γ w)
    (vp : Pf Γ (Force.valid w p) 512) (vq : Pf Γ (Force.valid w q) 512)
    (qp : Pf Γ (edge w q p) 512) (e : Pf Γ (eqAt w q i a) 512)
    (no : Pf Γ (tr p w.carrier w.order (Fin.cases i σ) denial) 0) :
    Pf Γ (tr q w.carrier w.order (Fin.cases a σ) denial) (2^246) := by
  have self (x : Fin n) : Pf Γ (eqAt w q x x) (2^245) :=
    pad (ap (A.here.refl q x) vq) (by decide)
  have same : EqualAt Γ w q (Fin.cases i σ) (Fin.cases a σ) (2^245) :=
    ⟨Fin.cases (pad e (by decide)) (fun j => self (σ j)),
     Fin.cases (pad (A.symmetry vq e) (by decide)) (fun j => self (σ j))⟩
  have sm : depth denial ≤ 140 := by decide +kernel
  have z := descend (a:=denial) O (.every .arrow) sm vp vq (pad qp (by decide)) no
  exact pad (ap (same.transfer A vq (by decide) sm) z) (by omega)

theorem conclude {s y : Fin n}
    (A : Foundation.Data Γ w) (O : Force.Preorder Γ w)
    (vp : Pf Γ (Force.valid w p) 512) (vq : Pf Γ (Force.valid w q) 512)
    (qp : Pf Γ (edge w q p) (2^239))
    (no : Pf Γ (tr p w.carrier w.order (Fin.cases i (Fin.cases u (three R X t))) denial) (2^246))
    (yes : RowAt Γ w q R X u i s y) : Pf Γ .bot (2^249+2^245) := by
  have sm : depth denial ≤ 140 := by decide +kernel
  have z := descend (a:=denial) O (.every .arrow) sm vp vq qp no
  have r := yes.emit A O vq t
  exact pad (forcedBot (w:=w) (applyAt (a:=denial) (b:=.bot) (by decide +kernel)
    r vq (ap (O.refl q) vq) z)) (by omega)

def tail (R X t u : Fin n) : Fin 4 → Fin n := Fin.cases u (three R X t)

theorem rowMap {m} (f : Fin n → Fin m) (i R X t u : Fin n) :
    f ∘ Fin.cases i (tail R X t u) = Fin.cases (f i) (tail (f R) (f X) (f t) (f u)) :=
  funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl
    (Fin.cases rfl fun j => j.elim0)))))

theorem challenge (A : Foundation.Data Γ w) (O : Force.Preorder Γ w)
    (E : Order.EqEnv Γ) (vp : Pf Γ (Force.valid w p) 512)
    (vq : Pf Γ (Force.valid w q) 512) (qp : Pf Γ (edge w q p) (2^238+6))
    (ct : Pf Γ (checkAt t η) 512) (mem : Pf Γ (memAt w q i t) (2^245))
    (no : Pf Γ (tr q w.carrier w.order (Fin.cases i (tail R X t u)) denial) 0)
    (rows : Dense Γ w p η R X u) : Pf Γ .bot (2^249+2^247+208) := by
  refine HeadForcing.Normal.readMember (e:=2^249+2^247) E O vq ct mem ?_
  intro m Δ f j v d a hv vq' hd ca eq
  have seq := chainJoin (O.map j) (carryValid j vp) (carryValid j vq) hv vq' (carryEdge j qp)
  have h := carryAt j no
  rw [rowMap] at h
  have n' := denyChecked (A.map j) (O.map j) (carryValid j vq) hv vq' eq h
  refine rows j v d a hv (pad seq (by decide)) hd ca ?_
  intro k Ξ g l z s y vz zv yes
  have h' := carryAt l n'
  rw [rowMap] at h'
  exact conclude (t:=g (f t)) (i:=g a) (p:=g v) (q:=z) (R:=g (f R)) (X:=g (f X)) (u:=g (f u))
    ((A.map j).map l) ((O.map j).map l) (carryValid l hv) vz zv h' yes

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeInitialExclusionDeny
