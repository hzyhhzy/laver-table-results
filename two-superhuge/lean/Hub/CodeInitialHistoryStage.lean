import Hub.CodeInitialHistoryEarlier
import Hub.CodeSiteRankPairLive
import Hub.CodeHeadShortDensity
import Hub.ForcingGraphIndexNewLevel
import Hub.CodeSetFacts
import Hub.CodeInitialExclusionTablesScope

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeInitialHistoryStage
section




/-! # A coordinate for literal children of the original name

The later limit stage admits a coordinate strictly above the given
rank bound. The later level and its order descriptions suffice for
insertion at this coordinate. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion.PathName.Coverage
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Search.Reflection.Operation.Forward.Joint.Lookup.Listing
open HeadForcing.Dependent.Transition
open GraphKit (depth depth_rename)
open GraphKit.Premise (atIndex)
open GraphKit.Orders (regularF limitStage coordinateF inLevelF)
open Q5Bounds.Theory (ordinalFormula)
open Force (Pf Site pad comp carry)
open GroundRules (Ready)
open Order.Compose (ordOfReg ordinalDown level mono renReg done)
open private Line.rename_and from Hub.ClassCost

variable {n d : Nat} {Γ : List (HF.Formula n)} {C' B' E W R L Y κ l β x : Fin n}

private theorem stageRegular (high : SiteAt Γ C' B' l) :
    Pf Γ (regularF l) 24 := by
  have h := high.limit
  rw [atIndex,limitStage,Line.rename_and] at h
  exact h.left (capGap (by rw [← Line.rename_and,depth_rename]; decide +kernel))

theorem atStage (c : Initial.Context Γ E W R L Y κ l) (high : SiteAt Γ C' B' l)
    (q : Fin n) (h : Ready Γ PathName.rules) (aux : Ready Γ auxiliary)
    (paid : Ready Γ [Transversal.coordinateRule])
    (lt : Pf Γ (.mem β l) 24) (ix : Pf Γ (inLevelF x β) (2^150))
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ M σ, Region Δ ((⟨C',B',q⟩ : Site n).map f) (f l) M →
      Pf Δ (coordinateF σ) 0 → Pf Δ (.mem σ (f l)) 0 →
      Pf Δ (inLevelF (f x) σ) (2^200) → Pf Δ (ordinalFormula σ) 512 → Pf Δ .bot d) :
    Pf Γ .bot (max d (2^247)+2^242) := by
  have lev := c.upper.total l
  have i := Order.added (level l.succ 0) Γ
  have r := carry i (stageRegular high)
  rw [renReg] at r
  have k := comparisonInputs high h (resources aux).2.2.2
  have S : Region _ ((⟨C',B',q⟩ : Site n).map Fin.succ) l.succ 0 :=
    ⟨⟨(Short.Projected.siteGround high).map i,r,pad lev.opened.pf (by decide)⟩,
      k.map i,(c.map i).upper.pairs,(unions h).map i,high.map i⟩
  refine pad (lev.elim (p:=.bot) (e:=d+512) ?_ (of_decide_eq_true rfl)) (by omega)
  refine done (Transversal.withCoordinate (paid.map i) (ordOfReg r)
    (high.map i).limit (carry i lt) ?_)
  intro m Δ f j σ lo hi co
  have p := comp i j
  have Z := S.map j
  have o := ordinalDown (ordOfReg Z.lo.reg) hi
  have u := mono Z.lo.ground o ((c.map p).upper.total σ) lo (Order.Compose.Rank.carryIn (σ:=f ∘ Fin.succ) (x:=x) (t:=β) p ix)
  exact go p (f 0) σ Z co hi (pad u (by decide)) (pad o (by decide))

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion.PathName.Coverage
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeInitialHistoryStage

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeInitialHistoryLevel
section



/-! # A coordinate above the old range

The bounding set T belongs to W, hence also to Y. Lowering the rank
of Y along this membership gives an index below the second stage.
At that index the cumulative level contains every element of T, in
particular the old range name. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion.PathName.Coverage
open Q5Bounds.Q5 Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CutoffCompactness ScopeCalculus MoveLive
open CodeInduction
open CodeInduction.Quot
open SetArithmetic (three)
open GraphKit (depth depth_rename)
open GraphKit.Premise (atIndex)
open Force (Site Pf K pad comp carry carryValid checkAt edge)
open GroundRules (Ready Rule)
open Source.Forcing.Realize.Critical
open HeadForcing.Dependent.Transition
open Q5Bounds.Theory (ordinalFormula)
open DC.First (tr)

variable {n m : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {Φ : List (HF.Formula 7)}
  {w : Site n} {q η t B Y X F S σ p : Fin n}

  {d : Nat} {E W R L κ l x r C T C' B' β : Fin n}

open Order.Compose
open GraphKit (depth_ex depth_and)
open GraphKit.Orders (coordinateF inLevelF dep_in)
open Search.Reflection.Operation.Forward.Joint.Lookup.Listing

def boundRule : Rule := Rule.induct Enclose.Q (by decide)
  ((Enclose.holdDepth ..).trans (by decide))

def regionRules : List Rule := [boundRule, Transversal.coordinateRule]

private theorem containsRange (c : Initial.Context Γ E W R L Y κ l)
    (paid : Ready Γ regionRules) (rank : Pf Γ (Rho.rank T β) 24)
    (xt : Pf Γ (.mem x T) 48) : Pf Γ (inLevelF x β) (2^150) := by
  have a := Enclose.general c.upper.eq (paid _ (.head _))
  have b := Hit.mk a (by have := Enclose.holdDepth (0 : Fin (n+1)); rw [depth]; omega)
  have u := b.atSlot T
  rw [Enclose.renHolds] at u
  let P := level β.succ 0
  have j := Order.added P Γ
  have v := u.map j
  rw [Enclose.renHolds] at v
  have rk := carry j rank
  rw [Rho.renRank] at rk
  have h := c.upper.total β
  have z := Enclose.use v rk (pad h.opened.pf (by decide))
  have inside := ((Hit.mk z (of_decide_eq_true rfl)).atSlot x.succ).ap (carry j xt)
  have enter := inOfMem h.opened.pf inside.pf
  refine pad (h.elim (p:=inLevelF x β) (e:=1000) ?_ (small (dep_in ..))) (by decide)
  rw [renIn]
  exact done (pad enter (by decide))

theorem withRegion (c : Initial.Context Γ E W R L Y κ l)
    (z : LocalFailure Γ W κ p t η r x C B T) (high : SiteAt Γ C' B' l) (q : Fin n)
    (h : Ready Γ PathName.rules) (aux : Ready Γ auxiliary) (paid : Ready Γ regionRules)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ M σ, Region Δ ((⟨C',B',q⟩ : Site n).map f) (f l) M →
      Pf Δ (coordinateF σ) 0 → Pf Δ (.mem σ (f l)) 0 →
      Pf Δ (inLevelF (f x) σ) (2^200) → Pf Δ (ordinalFormula σ) 512 → Pf Δ .bot d) :
    Pf Γ .bot (max d (2^247)+2^244) := by
  have t' : Pf Γ (.mem T Y) 25 := by
    rw [← c.part.same]
    exact Force.pad z.low (by decide)
  have w := Rho.lower (s:=Y) (u:=l) (t:=T) (c.upper.eq.push (.mem T Y))
    (Order.extra _ c.second) (Force.get List.mem_cons_self)
  have size : depth (Rho.gain T l) ≤ 430 := by
    have := Rho.rankSize T.succ 0
    simp only [Rho.gain,depth_ex,depth_and,depth]; omega
  have g := Hit.mk (w.inlineProof t') size
  let P := andF (Rho.rank T.succ 0) (.mem 0 l.succ)
  have j := Order.added P Γ
  have ix := containsRange (c.map j) (paid.map j) g.opened.left.pf (carry j z.range)
  have fund : Ready Γ [Transversal.coordinateRule] :=
    paid.restrict (fun _ a => .tail _ a)
  refine pad (g.elim (p:=.bot) (e:=max d (2^247)+2^242) ?_ (of_decide_eq_true rfl)) (by omega)
  refine done (atStage (c.map j) (high.map j) q.succ (h.map j) (aux.map j)
    (fund.map j) g.opened.right.pf ix ?_)
  intro m Δ f k M σ Z co lt inX ord
  exact go (comp j k) M σ Z co lt inX ord

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion.PathName.Coverage
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeInitialHistoryLevel

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeInitialHistoryFire
section



/-! # Agreement in the enumeration

A valid condition determines its own history. Fire the two rows at
the cut of that condition and use the consistency clause there. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion.PathName.Coverage
open Search.Reflection.Operation.Forward.Joint
open Search.Reflection.Operation.Forward.Joint.Lookup
open Search.Reflection.Operation.Forward.Joint.Lookup.Listing
open Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Power
open Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Power.Recode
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
open private Common.fromEmpty from Hub.CodeSetFacts

private theorem enumerateFire (Z : Region Γ w b M)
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
  have read := (Z.map l).readEdge
    (q:=r.succ) (s:=0) (pad v.opened.right.left.pf (by decide))
  have edge := atOrdinal (carryLaw l law) (pad (ordOfReg (Z.map l).lo.reg) (by decide))
    (pad h' (by decide)) (pad read (by decide))
  have active := Common.fromEmpty (u:=0) (i:=i.succ) (j:=j.succ) G h' (carry l lt) c'
    (stepCarry l low) v.opened.right.right
  have moved := Order.Compose.Joint.retain (evalAt edge (carry l lt) c' tt) active
  refine v.elim (e:=2^245+512) ?_ (small (dep_fire ..))
  rw [renFire]
  exact done (pad moved (by decide))

private theorem equalAtCut (Z : Region Γ w b M)
    (law : Order.closed n Order.Change.law ∈ Γ)
    (hs : Pf Γ (history g b) 0) (step : Pf Γ (stepF g b r r) 0)
    (lt : Pf Γ (.mem σ b) 0) (co : Pf Γ (coordinateF σ) 0)
    (sl : Pf Γ (cutF r σ t) 0)
    (a : Pf Γ (assigned w σ r i j) (2^245+512))
    (a' : Pf Γ (assigned w σ r i k) (2^245+512)) :
    Pf Γ (.eq j k) (2^245+2^102) := by
  have low := Prepared.Bearing.HeadSite.PinBuild.stepCut Z.env.ground
    (pad (regularAt co) (by decide)) (pad Z.lo.reg (by decide)) lt step
    ⟨pad sl (by decide),small (dep_cut ..)⟩
  let P := stepF g σ t t
  have e := Force.addContext Γ P
  have triple := ((Order.Compose.Joint.historyRow hs lt t t).right.ap low).pf
  have ts : Pf Γ (Order.Compose.test g r σ t) (2^101) :=
    pad (Order.Compose.introduceTest sl triple) (by decide)
  have act (j' : Fin n) := enumerateFire (r:=r) (σ:=σ) (g:=g) (b:=b) (i:=i) (j:=j')
    (w:=w) (Z.map e) (carryLaw e law) (Order.extra P hs) (Order.extra P lt)
    (Order.extra P co) (t:=t) (get List.mem_cons_self) (Order.extra P ts)
  have u := act j (Order.extra P a)
  have v := act k (Order.extra P a')
  have con := evalAt step lt co ts
  have w' := ((Hit.mk (Order.extra P con) (small (dep_con ..))).atSlot i).atSlot j
  exact pad ((((w'.left.ap u).atSlot k).ap v).pf.inlineProof low) (by decide)

private theorem equalAtStep (Z : Region Γ w b M)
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

private theorem equalInHistory (Z : Region Γ w b M)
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

theorem Region.agreement (Z : Region Γ w b M)
    (law : Order.closed n Order.Change.law ∈ Γ)
    (lt : Pf Γ (.mem σ b) 0) (co : Pf Γ (coordinateF σ) 0) :
    Common.Agreement Γ w σ := by
  intro m Δ f e r i j k vr _ a a'
  have h := Region.diagonal (Z.map e) vr
  have l := Union.opening h
  have c' := carry (comp e l) co
  rw [renCoord] at c'
  have below : Pf Γ (.mem σ b) 78 := pad lt (by decide)
  apply pad (d:=2^245+2^103+48) _ (by decide)
  refine h.elim (p:=.eq j k) (e:=2^245+2^103) ?_ (of_decide_eq_true rfl)
  exact done (equalInHistory (g:=0) (r:=r.succ) (i:=i.succ) (j:=j.succ) (k:=k.succ)
    (Z.map (comp e l)) (carryLaw (comp e l) law) h.opened (carry (comp e l) below)
    c' (carry l a) (carry l a'))

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion.PathName.Coverage
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeInitialHistoryFire

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeInitialHistoryRoster
section


/-! # Inserting an unused row at the second stage

The step witnessing validity already bounds the old condition at this
level. Thus a singleton row can be adjoined here using its fresh index
bound, and the union can be used as the new condition directly. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion.PathName.Coverage
open Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Power.Recode
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Force (Pf Site)
open GraphKit.Orders (coordinateF inLevelF)
open private Line.rename_comp from Hub.ClassCost

variable {n d : Nat} {Γ : List (HF.Formula n)}
  {w : Site n} {b M p σ y : Fin n}

theorem Region.change (Z : Region Γ w b M) :
    Order.closed n Order.Change.law ∈ Γ := by
  obtain ⟨f,e⟩ := Z.table.ground
  have law : Order.Change.law ∈ DC.First.ordList := .tail _ (.head _)
  have a := e _ (List.mem_map_of_mem (f:=Order.closed 7) law)
  rw [Order.closed,Line.rename_comp,show f ∘ (Fin.elim0 : Fin 0 → Fin 7) =
    Fin.elim0 from funext fun i => i.elim0] at a
  exact a

theorem Region.insert (Z : Region Γ w b M)
    (vr : Pf Γ (Force.valid w p) 512)
    (co : Pf Γ (coordinateF σ) 0) (lt : Pf Γ (.mem σ b) 0)
    (iy : Pf Γ (inLevelF y σ) (2^200)) (zero : Pf Γ (ex (empty 0)) 512)
    (go : Common.Insert.Need Γ w M σ p y d) :
    Pf Γ .bot (max d (2^246)+2^241) := by
  apply Common.Insert.fromWindow (θ:=b) _ (Region.diagonal Z vr) (.inl rfl) co lt iy zero go
  refine ⟨Z.lo,Z.env,Z.pair,Z.un,.inl rfl,Z.carrier,?_⟩
  intro _ _ _ _ f _ _ a c
  exact (Z.map f).write a c

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion.PathName.Coverage
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeInitialHistoryRoster

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeInitialListingGraph
section



/-! # The ordinal listing of old children

The graph need only cover the literal children of the old name. Its images
need no new rank bound. The two supports for the pair names are the literal
children of the checked length S and the literal children of the range Y. -/
set_option pp.maxSteps 1800
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion.PathName.Enumeration
open Q5Bounds.Q5 Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename three two)
open Force (Pf K Site pad get ap carry comp checkAt edge carryEdge carryValid)
open DC.First
open GraphKit (depth depth_and depth_ex depth_rename)
open Order.Compose (Hit Goal done)
open HeadForcing
open HeadForcing.Dependent (History Link)
open HeadForcing.Dependent.Transition
open Search.Reflection.Operation.Forward.Joint
open Search.Reflection.Operation.Forward.Joint.Lookup.Listing
open Transversal (assigned assignedMap assignedSize)
open Decide (carryCheck)
open Decide.Graph (carryPair)
open Atoms.EqLogic (active memAt eqAt)
open GroundRules (Ready Rule)
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {w : Site n} {f : Fin n → Fin m}
  {S Y F E σ p q r z c a i b u x y j H t v : Fin n}
local notation "op" => VonNeumannArithmetic.ordered

open private Line.rename_and Line.rename_ex Line.rename_comp
  from Hub.ClassCost
open Atoms.Equation (bounded allBounded domainDepth boundsDepth openOne)
open Hierarchy.FirstHead (renameAtomic)

def fields (w : Site n) (σ E r z c p a i b u : Fin n) :=
  andF (assigned w σ p a u) (andF (pairAt w p i b z)
    (andF (op z c r) (andF (doubleton p p c) (andF (Force.valid w p)
      (andF (.mem a σ) (andF (checkAt i a) (entry E u b)))))))

theorem fieldsMap (f : Fin n → Fin m) :
    rename f (fields w σ E r z c p a i b u) =
      fields (w.map f) (f σ) (f E) (f r) (f z) (f c) (f p) (f a) (f i) (f b) (f u) := by
  simp only [fields,Line.rename_and,assignedMap,pairAt,tr,renameAtomic,
    SetArithmetic.three_map,Decide.renCheck]
  rfl

def clause (w : Site n) (σ E r : Fin n) :=
  let j : Fin n → Fin (n+7) := Fin.succ ∘ Fin.succ ∘ Fin.succ ∘ Fin.succ ∘ Fin.succ ∘ Fin.succ ∘ Fin.succ
  ex (ex (ex (ex (ex (ex (ex (fields (w.map j) (j σ) (j E) (j r) 6 5 4 3 2 1 0)))))))

theorem clauseMap (f : Fin n → Fin m) :
    rename f (clause w σ E r) = clause (w.map f) (f σ) (f E) (f r) := by
  simp only [clause,Line.rename_ex,fieldsMap]
  rfl

def filter := clause (n:=5) ⟨1,2,1⟩ 3 4 0

theorem filterSize : depth filter ≤ 220 := by decide +kernel

def test : BoundedName.Test 4 := ⟨filter,by decide,filterSize.trans (by decide)⟩

def params (w : Site n) (σ E : Fin n) : Fin 4 → Fin n :=
  Fin.cases w.carrier (three w.order σ E)

theorem paramsMap (f : Fin n → Fin m) :
    f ∘ params w σ E = params (w.map f) (f σ) (f E) :=
  funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl fun j => j.elim0))))

theorem evalRow (w : Site n) (σ E r : Fin n) :
    test.atRow (params w σ E) r = clause w σ E r := by
  change rename _ (clause (n:=5) ⟨1,2,1⟩ 3 4 0) = _
  rw [clauseMap]
  rfl

abbrev Name (Γ : List (HF.Formula n)) (w : Site n) (σ E H F : Fin n) :=
  BoundedName.Table Γ test (params w σ E) H F

theorem carryName (h : Name Γ w σ E H F) (l : Force.extend f Γ Δ) :
    Name Δ (w.map f) (f σ) (f E) (f H) (f F) := by
  unfold Name
  rw [← paramsMap]
  exact h.map l

structure Table (Γ : List (HF.Formula n)) (w : Site n) (S σ Y E F : Fin n) : Prop where
  witnesses : ∃ I H, Pf Γ (Atoms.Equation.bounded w I S) 24 ∧
    HeadForcing.Dependent.Transition.Ground Γ w I Y H ∧ Name Γ w σ E H F

theorem Table.map (tab : Table Γ w S σ Y E F) (l : Force.extend f Γ Δ) :
    Table Δ (w.map f) (f S) (f σ) (f Y) (f E) (f F) := by
  obtain ⟨I,H,h,g,u⟩ := tab.witnesses
  exact ⟨f I,f H,carry l h,g.map l,carryName u l⟩

theorem withTable (C : Short.Rules Γ w) (h : Ready Γ PathName.rules)
    (paid : Ready Γ [test.rule]) (S σ Y E : Fin n)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ F, Table Δ (w.map f) (f S) (f σ) (f Y) (f E) F → Pf Δ .bot d) :
    Pf Γ .bot (max 626 d + 1200) := by
  refine pad (openOne (q:=.bot) (e:=max 626 d+1056)
    (allBounded C.E C.pair (unions h) w S S)
    ((domainDepth ..).trans (by decide)) (of_decide_eq_true rfl) ?_) (by omega)
  intro Θ j both
  have bound := both.left (Atoms.Mem.cap (boundsDepth ..) (by decide))
  have C' := C.map j
  have h' := h.map j
  refine pad (HeadForcing.Dependent.Transition.withGround (d:=d+96) (w.map Fin.succ)
    0 Y.succ C'.E C'.pair (unions h') (pwr h') C'.zero ?_) (by omega)
  intro m Δ f k H g
  have c := comp j k
  let a := f ∘ Fin.succ
  refine BoundedName.withTable (P:=test) (paid.map c) List.mem_cons_self
    (params (w.map a) (a σ) (a E)) H ?_
  intro l Ξ u r F tab
  rw [paramsMap] at tab
  exact go (comp c r) F ⟨u (f 0),u H,carry (comp k r) bound,g.map r,tab⟩

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion.PathName.Enumeration
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeInitialListingGraph

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeInitialHistoryReserve
section






/-! # Reserving the graph name

One separation instance allocates the listing. The extra payment
covers equality of checked values. Two inductions supply
a bound on the old name and an ordinal coordinate above that bound. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion.PathName.Enumeration
open Q5Bounds.Q5 Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CutoffCompactness ScopeCalculus MoveLive
open CodeInduction
open CodeInduction.Quot
open SetArithmetic (three)
open GraphKit (depth depth_rename)
open GraphKit.Premise (atIndex)
open Force (Site Pf K pad comp carry carryValid checkAt edge)
open GroundRules (Ready Rule)
open Source.Forcing.Realize.Critical
open HeadForcing.Dependent.Transition
open Q5Bounds.Theory (ordinalFormula)
open DC.First (tr)

variable {n m : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {Φ : List (HF.Formula 7)}
  {w : Site n} {q η t B Y X F S σ p : Fin n}

  {E : Fin n} {d : Nat}

open private Stored.grow from Hub.ForcingGraphEntrySet
open private depthClose from Hub.CodeSitePowerShortEarlier

def charges (extra : Rule) : List Rule := extra :: test.rule :: Coverage.regionRules

def provision (extra : Rule) (Φ : List (HF.Formula 7)) := GroundRules.extendBy (charges extra) Φ

variable {extra : Rule}

theorem supplies {g : Fin 7 → Fin n} (i : Force.extend g (provision extra Φ) Γ) :
    Force.extend g Φ Γ ∧ Ready Γ Coverage.regionRules ∧ Ready Γ [test.rule] ∧ Ready Γ [extra] := by
  have h := (GroundRules.ready (charges extra) Φ).map i
  refine ⟨fun _ v => i _ (List.mem_append_right _ v),h.restrict (fun _ v => .tail _ (.tail _ v)),?_,?_⟩
  · intro z hz
    obtain rfl := List.mem_singleton.mp hz
    exact h _ (.tail _ (.head _))
  · intro z hz
    obtain rfl := List.mem_singleton.mp hz
    exact h _ (.head _)

private theorem settled (s : Shared Φ) : Shared (provision extra Φ) := by
  refine Shared.append ⟨liveSeven,?_⟩ s
  intro a ha
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp ha
  rw [Line.read_ambient,Order.closed,Local.ambientRename,
    show (nm ∘ seven) ∘ (Fin.elim0 : Fin 0 → Fin 7) = Fin.elim0 from funext fun i => i.elim0]
  exact Stored.grow (atRanks (GroundRules.atInput (charges extra) z hz))

theorem provided (s : Shared Φ) (cost : ∀ p ∈ Φ, price p ≤ K)
    (len : Φ.length ≤ 2^232) (stable : Stable Φ) (a : Coverage.Enumeration (provision extra Φ)) :
    DC.Exclusion := by
  refine Coverage.ofEnumeration (settled (extra:=extra) s) ?_ ?_
    (Stable.append (Stable.closedMap (charges extra) _) stable) a
  · intro p hp
    rcases List.mem_append.mp hp with v | v
    · obtain ⟨z,_,rfl⟩ := List.mem_map.mp v
      have h := z.safe
      rw [price,Order.closed,depth_rename,GroundRules.Rule.sentence,depthClose]
      unfold K
      omega
    · exact cost p v
  · rw [provision,GroundRules.extendBy,List.length_append,List.length_map,
      show (charges extra).length = 4 by rfl]
    omega

theorem reserve (C : Short.Rules Γ w) (h : Ready Γ PathName.rules)
    (paid : Ready Γ [test.rule]) (σ Y E : Fin n)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ S F, Pf Δ (checkAt S (f σ)) 0 →
      Table Δ (w.map f) S (f σ) (f Y) (f E) F → Pf Δ .bot d) :
    Pf Γ .bot (max 626 d + 1248) := by
  refine pad (HeadForcing.withCheck (d:=max 626 d+1200) (Q:=.bot) C.checks σ
    (of_decide_eq_true rfl) ?_) (by omega)
  intro m Δ f k S ck
  refine withTable (C.map k) (h.map k) (paid.map k) S (f σ) (f Y) (f E) ?_
  intro l Ξ g j F t
  exact go (comp k j) (g S) F (Decide.carryCheck j ck) t

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion.PathName.Enumeration
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeInitialHistoryReserve

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeInitialHistorySource
section



/-! # What the old image must supply

Each active name in the chosen range must be traced to a literal child
of the original range. This condition makes no reference to the listing,
its ordinal length or any bound on the rank of the image name. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion.PathName.Enumeration
open Q5Bounds.Q5 Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CutoffCompactness ScopeCalculus MoveLive
open CodeInduction
open CodeInduction.Quot
open SetArithmetic (three)
open GraphKit (depth depth_rename)
open GraphKit.Premise (atIndex)
open Force (Site Pf K pad comp carry carryValid checkAt edge)
open GroundRules (Ready Rule)
open Source.Forcing.Realize.Critical
open HeadForcing.Dependent.Transition
open Q5Bounds.Theory (ordinalFormula)
open DC.First (tr)

variable {n m : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {Φ : List (HF.Formula 7)}
  {w : Site n} {q η t B Y X F S σ p : Fin n}

  {E x v κ W R L l M C C' B' r T : Fin n}

open GraphKit.Orders (coordinateF inLevelF dep_in)
open Force (get carryEdge)
open private Exclusion.cut from Hub.CodeInitialExclusionTablesScope

attribute [local irreducible] Q5Bounds.Choice.SetForcing.Atomic.translate

def Certifies (Γ : List (HF.Formula n)) (w : Site n) (Y E x : Fin n) : Prop :=
  ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ p b, Pf Δ (Force.valid (w.map f) p) 512 →
      Pf Δ (Atoms.EqLogic.active (w.map f) p b (f Y)) 512 →
      ∀ {d : Nat},
      (∀ {l} {Ξ : List (HF.Formula l)} {g : Fin m → Fin l}, Force.extend g Δ Ξ →
        ∀ u t, Pf Ξ (entry (g (f E)) u (g b)) (2^246) →
          Pf Ξ (entry (g (f x)) u t) (2^246) → Pf Ξ .bot d) →
      Pf Δ .bot (max d (2^246)+2^243)

theorem Certifies.map (z : Certifies Γ w Y E x) (k : Force.extend f Γ Δ) :
    Certifies Δ (w.map f) (f Y) (f E) (f x) :=
  fun j => z (comp k j)

def Receive (Γ : List (HF.Formula n)) (w : Site n) (q η B X E x : Fin n) : Prop :=
  ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ v Y, Pf Δ (Force.valid (w.map f) v) 512 →
      Pf Δ (edge (w.map f) v (f q)) (2^249) →
      Pf Δ (contains (w.map f) v Y (f X)) (2^247) →
      Coverage.Answers Δ (w.map f) v (f η) Y (f B) →
      Certifies Δ (w.map f) Y (f E) (f x) → Pf Δ .bot (2^250+2^246)

theorem Receive.map (a : Receive Γ w q η B X E x) (k : Force.extend f Γ Δ) :
    Receive Δ (w.map f) (f q) (f η) (f B) (f X) (f E) (f x) :=
  fun j => a (comp k j)

def Image (Φ : List (HF.Formula 7)) : Prop :=
  ∀ {n} {Γ : List (HF.Formula n)} {f : Fin 7 → Fin n}, Force.extend f Φ Γ →
    Ready Γ rules → Ready Γ Coverage.auxiliary →
    Initial.Context Γ (f 0) (f 1) (f 2) (f 3) (f 4) (f 5) (f 6) →
    Pf Γ (atIndex GraphKit.Orders.both (f 5)) (2^241) →
    ∀ p t η r x C B T C' B' r' x' q,
    LocalFailure Γ (f 1) (f 5) p t η r x C B T →
    Images Γ (f 0) C B r x (f 6) C' B' r' x' →
    SiteAt Γ C B (f 5) → SiteAt Γ C' B' (f 6) →
    Pf Γ (.mem q C) 0 → Pf Γ (entry B q p) (2^239+32) →
    Pieces Γ q C B r x t →
    Short.Rules Γ ⟨C,B,q⟩ → Short.Rules Γ ⟨C',B',q⟩ →
    Pf Γ (.mem q C') 0 → Receive Γ ⟨C',B',q⟩ q η r' x' (f 0) x →
    Pf Γ .bot (2^250+2^248)

theorem receiveAt (go : Coverage.Accept Γ w q η B X)
    (vv : Pf Γ (Force.valid w v) 512) (vq : Pf Γ (edge w v q) (2^249))
    (ck : Pf Γ (checkAt S σ) 512) (ord : Pf Γ (ordinalFormula σ) 512)
    (single : Pf Γ (tr v w.carrier w.order (three F S Y) (functional 0)) (2^249))
    (sub : Pf Γ (contains w v Y X) (2^247))
    (ans : Coverage.Answers Γ w v η Y B)
    (idx : Coverage.Indexed Γ w v Y F σ) : Pf Γ .bot (2^250+1404) := by
  let P := tr v w.carrier w.order (three F S Y) (functional 0)
  have k := Force.addContext Γ P
  have sz : depth P ≤ 600 :=
    (forceDepth (functional (0 : Fin 3)) v w.carrier w.order (three F S Y)).trans (by decide +kernel)
  have a : Coverage.Answers (P :: Γ) w v η Y B := fun j => ans (comp k j)
  have b : Coverage.Indexed (P :: Γ) w v Y F σ := fun j => idx (comp k j)
  refine pad (Exclusion.cut single sz (go k v Y F S σ (Order.extra P vv)
    (Order.extra P vq) ?_)) (by decide)
  exact ⟨Order.extra P ck,Order.extra P ord,get List.mem_cons_self,Order.extra P sub,a,b⟩

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion.PathName.Enumeration
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeInitialHistorySource

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeInitialHistoryReply
section


/-! # The two transfer statements for the old image

The proof of the move statement may return an ordinary existential
at the starting condition. Density for each later challenge follows
by restriction and opening that existential. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion.PathName.Enumeration
open Q5Bounds.Q5 Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CutoffCompactness ScopeCalculus MoveLive
open CodeInduction
open CodeInduction.Quot
open SetArithmetic (three)
open GraphKit (depth depth_rename)
open GraphKit.Premise (atIndex)
open Force (Site Pf K pad comp carry carryValid checkAt edge)
open GroundRules (Ready Rule)
open Source.Forcing.Realize.Critical
open HeadForcing.Dependent.Transition
open Q5Bounds.Theory (ordinalFormula)
open DC.First (tr)

variable {n m : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {Φ : List (HF.Formula 7)}
  {w : Site n} {q η t B Y X F S σ p : Fin n}

  {α : Fin 7 → Fin n}
  {E x r C T C' B' r' x' : Fin n}

open HeadForcing.Dependent (History)
open private Line.rename_comp from Hub.ClassCost
attribute [local irreducible] Q5Bounds.Choice.SetForcing.Atomic.translate

def Replies (Γ : List (HF.Formula n)) (w : Site n) (q η Y B : Fin n) : Prop :=
  ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ a i T, Pf Δ (.mem a (f η)) 0 → Pf Δ (checkAt i a) 0 →
      Pf Δ (History (w.map f) (f q) i (f Y) T) (2^248+2^247+10214) →
      Pf Δ (tr (f q) (f w.carrier) (f w.order) (three (f B) T (f Y)) Coverage.nextF)
        (2^250+2^247)

theorem Replies.map (u : Replies Γ w q η Y B) (j : Force.extend f Γ Δ) :
    Replies Δ (w.map f) (f q) (f η) (f Y) (f B) :=
  fun k => u (comp j k)

structure Scope (Γ : List (HF.Formula n)) (α : Fin 7 → Fin n)
    (p t η r x C B T C' B' r' x' q : Fin n) : Prop where
  laws : Ready Γ PathName.rules
  aux : Ready Γ Coverage.auxiliary
  graph : Initial.Context Γ (α 0) (α 1) (α 2) (α 3) (α 4) (α 5) (α 6)
  stage : Pf Γ (atIndex GraphKit.Orders.both (α 5)) (2^241)
  old : LocalFailure Γ (α 1) (α 5) p t η r x C B T
  images : Images Γ (α 0) C B r x (α 6) C' B' r' x'
  low : SiteAt Γ C B (α 5)
  high : SiteAt Γ C' B' (α 6)
  here : Pf Γ (.mem q C) 0
  step : Pf Γ (entry B q p) (2^239+32)
  pieces : Pieces Γ q C B r x t
  early : Short.Rules Γ ⟨C,B,q⟩
  later : Short.Rules Γ ⟨C',B',q⟩
  there : Pf Γ (.mem q C') 0

theorem Scope.map (s : Scope Γ α p t η r x C B T C' B' r' x' q)
    (i : Force.extend f Γ Δ) :
    Scope Δ (f ∘ α) (f p) (f t) (f η) (f r) (f x) (f C) (f B) (f T)
      (f C') (f B') (f r') (f x') (f q) := by
  have t' := carry i s.stage
  rw [atIndex,Line.rename_comp] at t'
  exact ⟨s.laws.map i,s.aux.map i,s.graph.map i,t',s.old.map i,s.images.map i,s.low.map i,
    s.high.map i,carry i s.here,carry i s.step,s.pieces.map i,s.early.map i,s.later.map i,
    carry i s.there⟩

theorem Receive.reply (go : Receive Γ w q η B X E x) (C : Short.Rules Γ w)
    (vq : Pf Γ (Force.valid w q) 512)
    (sub : Pf Γ (contains w q Y X) (2^247))
    (next : Coverage.Answers Γ w q η Y B) (src : Certifies Γ w Y E x) :
    Pf Γ .bot (2^250+2^246) := by
  have j : Force.extend id Γ Γ := Atoms.EqLogic.keep fun _ h => h
  exact go j q Y vq (pad (Force.ap (C.O.refl q) vq) (by decide)) sub next src

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion.PathName.Enumeration
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeInitialHistoryReply

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeInitialHistoryGeneralize
section


/-! # Budget for the answer to every shorter history

Discharge the three hypotheses and generalize over the ordinal, its
check and the proposed history. A single cut on the resulting sentence
keeps the cost of the history mix outside the path recursion. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion.PathName.Enumeration
open Q5Bounds.Q5 Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CutoffCompactness ScopeCalculus MoveLive
open CodeInduction
open CodeInduction.Quot
open SetArithmetic (three)
open GraphKit (depth depth_rename)
open GraphKit.Premise (atIndex)
open Force (Site Pf K pad comp carry carryValid checkAt edge)
open GroundRules (Ready Rule)
open Source.Forcing.Realize.Critical
open HeadForcing.Dependent.Transition
open Q5Bounds.Theory (ordinalFormula)
open DC.First (tr)

variable {n m : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {Φ : List (HF.Formula 7)}
  {w : Site n} {q η t B Y X F S σ p : Fin n}

  {d : Nat} {a i U E x : Fin n}

open HeadForcing.Dependent (History)
open SetArithmetic (rename)
open Force (get ap)
open Q5Bounds.Choice (seqFormula)
open Hierarchy.FirstHead (renameAtomic)
attribute [local irreducible] Q5Bounds.Choice.SetForcing.Atomic.translate

namespace Replies

private def clause (w : Site n) (q η Y B a i U : Fin n) :=
  (HF.Formula.mem a η).imp ((checkAt i a).imp ((History w q i Y U).imp
    (tr q w.carrier w.order (three B U Y) Coverage.nextF)))

private def complete (w : Site n) (q η Y B : Fin n) :=
  let j : Fin n → Fin (n+3) := Fin.succ ∘ Fin.succ ∘ Fin.succ
  HF.Formula.all (.all (.all (clause (w.map j) (j q) (j η) (j Y) (j B) 2 1 0)))

private theorem clauseSize (w : Site n) (q η Y B a i U : Fin n) :
    depth (clause w q η Y B a i U) ≤ 800 := by
  have a₁ := Decide.checkDepth i a
  have b : depth (History w q i Y U) ≤ 640 :=
    (forceDepth (seqFormula (0:Fin 3) 1 2) q w.carrier w.order (three U i Y)).trans
      (by decide +kernel)
  have c : depth (tr q w.carrier w.order (three B U Y) Coverage.nextF) ≤ 640 :=
    (forceDepth Coverage.nextF q w.carrier w.order (three B U Y)).trans (by decide +kernel)
  unfold clause
  rw [depth,depth,depth,depth]
  omega

private theorem completeSize (w : Site n) (q η Y B : Fin n) :
    depth (complete w q η Y B) ≤ 900 := by
  let j : Fin n → Fin (n+3) := Fin.succ ∘ Fin.succ ∘ Fin.succ
  have := clauseSize (w.map j) (j q) (j η) (j Y) (j B) 2 1 0
  unfold j at this
  rw [complete,depth,depth,depth]
  omega

private theorem clauseMap (f : Fin n → Fin m) :
    rename f (clause w q η Y B a i U) =
      clause (w.map f) (f q) (f η) (f Y) (f B) (f a) (f i) (f U) := by
  simp only [clause,rename,Decide.renCheck,History,tr,
    renameAtomic,SetArithmetic.three_map]
  rfl

private theorem discharge {P Q : HF.Formula n} (size : depth (P.imp Q) ≤ 900)
    (a : Pf (P :: Γ) Q d) : Pf Γ (P.imp Q) (d+2) :=
  a.impI.enlarge (max_le le_rfl (capGap (size.trans (by decide)))) le_rfl

private theorem wrap {P : HF.Formula (n+1)} (size : depth (.all P) ≤ 900)
    (a : Pf (Γ.map (rename Fin.succ)) P d) : Pf Γ (.all P) (d+4) :=
  a.allI.enlarge (max_le le_rfl (capGap (size.trans (by decide)))) le_rfl

private theorem fresh (Γ : List (HF.Formula n)) :
    Force.extend Fin.succ Γ (Γ.map (rename Fin.succ)) := fun _ h => List.mem_map_of_mem h

private theorem atNames (h : Replies Γ w q η Y B) (a i U : Fin n) :
    Pf Γ (clause w q η Y B a i U) (2^250+2^247+6) := by
  let Δ := History w q i Y U :: checkAt i a :: HF.Formula.mem a η :: Γ
  have k : Force.extend id Γ Δ :=
    Atoms.EqLogic.keep fun _ z => .tail _ (.tail _ (.tail _ z))
  have r := h k a i U (get (.tail _ (.tail _ List.mem_cons_self)))
    (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
  have sz := clauseSize w q η Y B a i U
  unfold clause at sz ⊢
  rw [depth,depth,depth,depth] at sz
  exact discharge (by rw [depth,depth,depth,depth]; omega)
    (discharge (by rw [depth,depth]; omega) (discharge (by rw [depth]; omega) r))

private theorem close (h : Replies Γ w q η Y B) :
    Pf Γ (complete w q η Y B) (2^250+2^247+18) := by
  have sz := completeSize w q η Y B
  rw [complete,depth,depth,depth] at sz
  have j := comp (fresh Γ) (comp (fresh _) (fresh _))
  unfold complete
  exact wrap (by rw [depth,depth,depth]; omega)
    (wrap (by rw [depth,depth]; omega)
      (wrap (by rw [depth]; omega) (atNames (h.map j) 2 1 0)))

private theorem read (h : Pf Γ (complete w q η Y B) 0) (j : Force.extend f Γ Δ)
    (a i U : Fin m) : Pf Δ (clause (w.map f) (f q) (f η) (f Y) (f B) a i U) 6 := by
  have sz := completeSize w q η Y B
  have r := carry j h
  unfold complete at r
  rw [complete,depth,depth,depth] at sz
  have r₁ := r.specialise a (capGap (by rw [depth,depth,depth]; omega))
  have r₂ := r₁.specialise i (capGap (by rw [depth,depth]; omega))
  have r₃ := r₂.specialise U (capGap (by rw [depth]; omega))
  rw [clauseMap] at r₃
  exact r₃

theorem finish (h : Replies Γ w q η Y B) (go : Receive Γ w q η B X E x)
    (C : Short.Rules Γ w) (vq : Pf Γ (Force.valid w q) 512)
    (sub : Pf Γ (contains w q Y X) (2^247)) (src : Certifies Γ w Y E x) :
    Pf Γ .bot (2^250+2^247+24) := by
  let P := complete w q η Y B
  have j := Force.addContext Γ P
  have cv := Order.extra P vq
  have ans : Coverage.Answers (P :: Γ) w q η Y B := by
    refine Coverage.answers (C.map j) cv ?_
    intro m Δ f k a i T lt ck hist
    have r := read (w:=w) (q:=q) (η:=η) (Y:=Y) (B:=B) (get List.mem_cons_self) k a i T
    exact pad (ap (ap (ap r lt) ck) hist) (by decide)
  have go' : Receive (P :: Γ) w q η B X E x := go.map j
  have out := Receive.reply go' (C.map j) cv (Order.extra P sub) ans (src.map j)
  apply ((close h).cut out).enlarge _ (by decide)
  have sz := completeSize w q η Y B
  simp only [price,depth,Force.K]
  omega

end Replies

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion.PathName.Enumeration
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeInitialHistoryGeneralize

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeInitialHistoryOldBase
section


/-! # The later name for the images of old children

Filter the product of the double union of the graph and the power set
of the early carrier. Each singleton tag records an early condition
at which the source child really is active. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion.PathName.Enumeration.Old
open Q5Bounds.Q5 Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename three two)
open Force (Pf K Site pad get ap carry comp checkAt edge carryEdge carryValid)
open GraphKit (depth depth_and depth_ex depth_rename)
open Order.Compose (Hit Goal done)
open HeadForcing
open HeadForcing.Dependent.Transition
open Search.Reflection.Operation.Forward.Joint
open Search.Reflection.Operation.Forward.Joint.Lookup.Listing
open Decide.Graph (carryPair)
open Atoms.EqLogic (carryActive)
open Atoms.Equation (join joinIntro Unions openOne)
open GroundRules (Ready Rule)
open Hierarchy.FirstHead (pow powerLaw)
open private Line.rename_and Line.rename_ex Line.rename_comp
  from Hub.ClassCost

variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {w v : Site n} {f : Fin n → Fin m} {x E Y H P R S p r z c a b u t : Fin n}
local notation "op" => VonNeumannArithmetic.ordered

open private Hierarchy.FirstHead.makePower
  from Hub.ForcingHierarchyTable

def fields (w : Site n) (x E r b c p a : Fin n) :=
  andF (op b c r) (andF (doubleton p p c)
    (andF (Force.valid w p) (andF (Atoms.EqLogic.active w p a x) (entry E a b))))

theorem fieldsMap (f : Fin n → Fin m) : rename f (fields w x E r b c p a) =
    fields (w.map f) (f x) (f E) (f r) (f b) (f c) (f p) (f a) := rfl

def clause (w : Site n) (x E r : Fin n) :=
  let j : Fin n → Fin (n+4) := Fin.succ ∘ Fin.succ ∘ Fin.succ ∘ Fin.succ
  ex (ex (ex (ex (fields (w.map j) (j x) (j E) (j r) 3 2 1 0))))

theorem clauseMap (f : Fin n → Fin m) :
    rename f (clause w x E r) = clause (w.map f) (f x) (f E) (f r) := by
  simp only [clause,Line.rename_ex,fieldsMap]
  rfl

def test : BoundedName.Test 4 :=
  ⟨clause (n:=5) ⟨1,2,1⟩ 3 4 0,by decide,by decide +kernel⟩

def params (w : Site n) (x E : Fin n) : Fin 4 → Fin n := Fin.cases w.carrier (three w.order x E)

theorem paramsMap (f : Fin n → Fin m) :
    f ∘ params w x E = params (w.map f) (f x) (f E) :=
  funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl fun j => j.elim0))))

theorem evalRow (w : Site n) (x E r : Fin n) :
    test.atRow (params w x E) r = clause w x E r := by
  change rename _ (clause (n:=5) ⟨1,2,1⟩ 3 4 0) = _
  rw [clauseMap]
  rfl

structure Name (Γ : List (HF.Formula n)) (w : Site n) (x E Y : Fin n) : Prop where
  bound : ∃ S R P H, Pf Γ (join E S) 0 ∧ Pf Γ (join S R) 0 ∧
    Pf Γ (pow w.carrier P) 0 ∧ Normal.ProductBound Γ R P H ∧
    BoundedName.Table Γ test (params w x E) H Y

theorem Name.map (s : Name Γ w x E Y) (i : Force.extend f Γ Δ) :
    Name Δ (w.map f) (f x) (f E) (f Y) := by
  obtain ⟨S,R,P,H,j,k,h,pr,tab⟩ := s.bound
  have t := tab.map i
  rw [paramsMap] at t
  exact ⟨f S,f R,f P,f H,carry i j,carry i k,carry i h,Normal.ProductBound.map pr i,t⟩

theorem withName (C : Short.Rules Γ w) (h : Ready Γ PathName.rules)
    (paid : Ready Γ [test.rule]) (x E : Fin n)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ Y, Name Δ (w.map f) (f x) (f E) Y → Pf Δ .bot d) :
    Pf Γ .bot (max d 1000+2048) := by
  refine pad (openOne (q:=.bot) (e:=max d 1000+1800) ((unions h).give E)
    (of_decide_eq_true rfl) (of_decide_eq_true rfl) ?_) (by omega)
  intro Ξ i a
  refine pad (openOne (q:=.bot) (e:=max d 1000+1600) ((unions (h.map i)).give 0)
    (of_decide_eq_true rfl) (of_decide_eq_true rfl) ?_) (by omega)
  intro Θ j b
  have ij := comp i j
  refine pad (openOne (q:=.bot) (e:=max d 1000+1400)
    (Hierarchy.FirstHead.makePower (pwr (h.map ij)) w.carrier.succ.succ)
    (of_decide_eq_true rfl) (of_decide_eq_true rfl) ?_) (by omega)
  intro Λ k p
  have ik := comp ij k
  have C' := C.map ik
  refine pad (Normal.withProduct (d:=d+96) 1 0 C'.E C'.pair
    (unions (h.map ik)) (pwr (h.map ik)) ?_) (by omega)
  intro m Δ f l H pr
  have il := comp ik l
  let g := f ∘ Fin.succ ∘ Fin.succ ∘ (Fin.succ : Fin n → _)
  refine BoundedName.withTable (P:=test) (paid.map il) List.mem_cons_self
    (params (w.map g) (g x) (g E)) H ?_
  intro r Ψ u o Y tab
  rw [paramsMap] at tab
  have lo := comp l o
  have kl := comp k lo
  exact go (comp il o) Y ⟨u (f 2),u (f 1),u (f 0),u H,
    carry (comp j kl) a,carry kl b,carry lo p,Normal.ProductBound.map pr o,tab⟩

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion.PathName.Enumeration.Old
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeInitialHistoryOldBase

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeInitialHistoryTransfer
section



/-! # Transfer to the name with the old activation tags

The inclusion and proper-history deductions may require different
collections of graph clauses. Each receives its own clauses with the
same interpretation of the seven original names. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion.PathName.Enumeration
open Q5Bounds.Q5 Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CutoffCompactness ScopeCalculus MoveLive
open CodeInduction
open CodeInduction.Quot
open SetArithmetic (three)
open GraphKit (depth depth_rename)
open GraphKit.Premise (atIndex)
open Force (Site Pf K pad comp carry carryValid checkAt edge)
open GroundRules (Ready Rule)
open Source.Forcing.Realize.Critical
open HeadForcing.Dependent.Transition
open Q5Bounds.Theory (ordinalFormula)
open DC.First (tr)

variable {n m : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {Φ : List (HF.Formula 7)}
  {w : Site n} {q η t B Y X F S σ p : Fin n}

  {Ψ : List (HF.Formula 7)} {α : Fin 7 → Fin n}
  {x r C T C' B' r' x' : Fin n}

attribute [local irreducible] Q5Bounds.Choice.SetForcing.Atomic.translate

def Inclusion (Φ : List (HF.Formula 7)) : Prop :=
  ∀ {n} {Γ : List (HF.Formula n)} {α : Fin 7 → Fin n}, Force.extend α Φ Γ →
    ∀ {p t η r x C B T C' B' r' x' q Y}, Scope Γ α p t η r x C B T C' B' r' x' q →
      Old.Name Γ ⟨C,B,q⟩ x (α 0) Y → Pf Γ (contains ⟨C',B',q⟩ q Y x') (2^247)

def Moves (Φ : List (HF.Formula 7)) : Prop :=
  ∀ {n} {Γ : List (HF.Formula n)} {α : Fin 7 → Fin n}, Force.extend α Φ Γ →
    ∀ {p t η r x C B T C' B' r' x' q Y}, Scope Γ α p t η r x C B T C' B' r' x' q →
      Old.Name Γ ⟨C,B,q⟩ x (α 0) Y → Replies Γ ⟨C',B',q⟩ q η Y r'

def allocation (Φ Ψ : List (HF.Formula 7)) :=
  GroundRules.extendBy [Old.test.rule] (Φ ++ Ψ)

open private Stored.grow from Hub.ForcingGraphEntrySet
open private depthClose from Hub.CodeSitePowerShortEarlier

theorem allocationPaid (s : Shared Φ) (t : Shared Ψ) : Shared (allocation Φ Ψ) := by
  refine Shared.append ⟨liveSeven,?_⟩ (Shared.append s t)
  intro a ha
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp ha
  rw [Line.read_ambient,Order.closed,Local.ambientRename,
    show (nm ∘ seven) ∘ (Fin.elim0 : Fin 0 → Fin 7) = Fin.elim0 from funext fun i => i.elim0]
  exact Stored.grow (atRanks (GroundRules.atInput [Old.test.rule] z hz))

theorem allocationCost (a : ∀ p ∈ Φ, price p ≤ K) (b : ∀ p ∈ Ψ, price p ≤ K) :
    ∀ p ∈ allocation Φ Ψ, price p ≤ K := by
  intro p hp
  rcases List.mem_append.mp hp with v | v
  · obtain ⟨z,_,rfl⟩ := List.mem_map.mp v
    have h := z.safe
    rw [price,Order.closed,depth_rename,GroundRules.Rule.sentence,depthClose]
    unfold K
    omega
  · exact (List.mem_append.mp v).elim (a p) (b p)

theorem allocationLength (u : Φ.length ≤ 2^231) (v : Ψ.length ≤ 2^230) :
    (allocation Φ Ψ).length ≤ 2^232 := by
  rw [allocation,GroundRules.extendBy,List.length_append,List.length_map,
    List.length_singleton,List.length_append]
  omega

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion.PathName.Enumeration
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeInitialHistoryTransfer

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeInitialHistoryOld
section


/-! # Reading the old-image name

The tag comparison gives a common ground row, so the graph output in
the filter is literally equal to the one observed. Its source was
active in the early order. In particular it has a stored tag in x. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion.PathName.Enumeration.Old
open Q5Bounds.Q5 Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename three two)
open Force (Pf K Site pad get ap carry comp checkAt edge carryEdge carryValid)
open GraphKit (depth depth_and depth_ex depth_rename)
open Order.Compose (Hit Goal done)
open HeadForcing
open HeadForcing.Dependent.Transition
open Search.Reflection.Operation.Forward.Joint
open Search.Reflection.Operation.Forward.Joint.Lookup.Listing
open Decide.Graph (carryPair)
open Atoms.EqLogic (carryActive)
open Atoms.Equation (join joinIntro Unions openOne)
open GroundRules (Ready Rule)
open Hierarchy.FirstHead (pow powerLaw)
open private Line.rename_and Line.rename_ex Line.rename_comp
  from Hub.ClassCost

variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {w v : Site n} {f : Fin n → Fin m} {x E Y H P R S p r z c a b u t : Fin n}
local notation "op" => VonNeumannArithmetic.ordered

open private Union.single from Hub.CodeSiteRankPowerEntry

private theorem read (h : Hit Γ (test.atRow (params w x E) z) 51)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ b c p a, Hit Δ (fields (w.map f) (f x) (f E) (f z) b c p a) 0 → Pf Δ .bot d) :
    Pf Γ .bot (d+360) := by
  rw [evalRow] at h
  unfold clause at h
  refine pad (Union.single (Q:=.bot) (d:=d+240) h (of_decide_eq_true rfl) ?_) (by omega)
  intro _ i h₁ s₁
  refine pad (Union.single (d:=d+160) h₁ s₁ ?_) (by omega)
  intro _ j h₂ s₂
  refine pad (Union.single (d:=d+80) h₂ s₂ ?_) (by omega)
  intro _ k h₃ s₃
  refine pad (Union.single (d:=d) h₃ s₃ ?_) (by omega)
  intro _ l h₄ _
  exact go (comp i (comp j (comp k l))) 3 2 1 0 h₄

private theorem moveEntry (D : Order.EqEnv Γ)
    (ba : Pf Γ (.eq b z) 800) (h : Pf Γ (entry E a b) 96) :
    Pf Γ (entry E a z) 2048 := by
  have v : ∀ i, Pf Γ (.eq (three E a b i) (three E a z i)) 800 :=
    Fin.cases (pad (D.refl E) (by decide)) (Fin.cases (pad (D.refl a) (by decide))
      (Fin.cases ba (fun i => i.elim0)))
  have q := D.substitute (entry (0 : Fin 3) 1 2) (by decide) _ _ v
  rw [Decide.Graph.entryEq,Decide.Graph.entryEq] at q
  exact pad (ap q h) (by decide)

theorem Name.inspect (s : Name Γ w x E Y) (C : Short.Rules Γ v)
    (obs : Pf Γ (Atoms.EqLogic.active v r b Y) 512)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ p a, Pf Δ (Force.valid (w.map f) p) 512 → Pf Δ (edge (v.map f) (f r) p) (2^239) →
        Pf Δ (Atoms.EqLogic.active (w.map f) p a (f x)) 512 →
        Pf Δ (entry (f E) a (f b)) 2048 → Pf Δ .bot d) :
    Pf Γ .bot (max d 512+1200) := by
  obtain ⟨_,_,_,_,_,_,_,_,tab⟩ := s.bound
  refine pad (tab.readActive (q:=.bot) (d:=d+360) obs (of_decide_eq_true rfl) ?_) (by omega)
  intro m Δ f i t z o stamp _ h
  rw [paramsMap] at h
  refine read (d:=d) h ?_
  intro l Ξ g j b' c p a h'
  unfold fields at h'
  have ij := comp i j
  have D := C.E.map ij
  obtain ⟨eq,lo⟩ := unpackLabel (w:=v.map (g ∘ f)) (q:=g (f r)) D
    (pad h'.left.pf (by decide)) (pad h'.right.left.pf (by decide))
    (show Pf Ξ (op (g (f b)) (g t) (g z)) 24 from carry j o) (carry j stamp)
  have k := h'.right.right
  exact go ij p a (pad k.left.pf (by decide)) (pad lo (by decide))
    (pad k.right.left.pf (by decide)) (moveEntry D eq k.right.right.pf)

theorem Name.certifies (s : Name Γ w x E Y) (C : Short.Rules Γ v) :
    Certifies Γ v Y E x := by
  intro m Δ f i r b _ obs d go
  refine pad ((s.map i).inspect (d:=max d (2^246)+100) (C.map i) obs ?_) (by omega)
  intro l Ξ g j p a _ _ act link
  have h := Hit.mk act ((Atoms.EqLogic.activeDepth ..).trans (by decide))
  refine pad (Union.single (Q:=.bot) (d:=d) h (of_decide_eq_true rfl) ?_) (by omega)
  intro Θ k h₀ _
  exact go (comp j k) a.succ 0 (pad (carry k link) (by decide))
    (pad h₀.left.pf (by decide))

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion.PathName.Enumeration.Old
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeInitialHistoryOld

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeInitialHistoryConstruct
section




/-! # Local exclusion from the two transfer statements

The old image is taken using the earlier carrier and order. Its
activity establishes the origin condition used in the new listing.
The inclusion and reply proofs need only be supplied for this name. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion.PathName.Enumeration
open Q5Bounds.Q5 Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CutoffCompactness ScopeCalculus MoveLive
open CodeInduction
open CodeInduction.Quot
open SetArithmetic (three)
open GraphKit (depth depth_rename)
open GraphKit.Premise (atIndex)
open Force (Site Pf K pad comp carry carryValid checkAt edge)
open GroundRules (Ready Rule)
open Source.Forcing.Realize.Critical
open HeadForcing.Dependent.Transition
open Q5Bounds.Theory (ordinalFormula)
open DC.First (tr)

variable {n m : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {Φ : List (HF.Formula 7)}
  {w : Site n} {q η t B Y X F S σ p : Fin n}

  {Ψ : List (HF.Formula 7)}

attribute [local irreducible] Q5Bounds.Choice.SetForcing.Atomic.translate

theorem construct (inc : Inclusion Φ) (moves : Moves Ψ) : Image (allocation Φ Ψ) := by
  intro n Γ α k h aux c ord p t η r x C B T C' B' r' x' q z im low high v qp parts A H valid go
  have s : Scope Γ α p t η r x C B T C' B' r' x' q :=
    ⟨h,aux,c,ord,z,im,low,high,v,qp,parts,A,H,valid⟩
  have j : Force.extend α (Φ ++ Ψ) Γ := fun _ i => k _ (.tail _ i)
  have a : Force.extend α Φ Γ := fun _ i => j _ (List.mem_append_left _ i)
  have b : Force.extend α Ψ Γ := fun _ i => j _ (List.mem_append_right _ i)
  have paid := (GroundRules.ready [Old.test.rule] (Φ ++ Ψ)).map k
  refine pad (Old.withName (d:=2^250+2^247+24) A h paid x (α 0) ?_) (by decide)
  intro m Δ f i Y name
  have st := s.map i
  have reply : Replies Δ ⟨f C',f B',f q⟩ (f q) (f η) Y (f r') :=
    moves (comp b i) st name
  exact reply.finish (go.map i) st.later (pad st.there (by decide))
    (inc (comp a i) st name) (name.certifies st.later)

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion.PathName.Enumeration
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeInitialHistoryConstruct
