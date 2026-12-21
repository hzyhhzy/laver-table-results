import Hub.CodeInitialHistoryDecisionRun
import Hub.ForcingJointGuardedRowRank
import Hub.CodeSiteChooseEmpty
import Hub.CodeSetFacts
import Hub.CodeSitePowerShortCandidate
import Hub.CodeSiteChooseTriggerTest
import Hub.CodeInitialListingGraphRows
import Hub.CodeHeadShortDecisionRead

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSitePowerShortJoin
section




/-! Joining steps from two stages of the same history. -/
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

open Order.Compose (ordOfReg stepCarry unpack regularAt stepSelf renCut renCoord renTest)
open Prepared.Bearing.HeadSite.Five.Mixing (Active Stage TriggerInputs nextStepAt spec specMap)
open Prepared.Bearing.HeadSite.Five.HistoryTable (atOrdinal)
open GraphKit.Orders (stepF regularF coordinateF dep_cut dep_step dep_in dep_con dep_fire inLevelF)
open Greatest.Permutation (cite)
open private Order.recordFits from Hub.CodeEquationForward
open private MixedHistory.Projected.inputs from Hub.CodeInitialHistoryDecisionRun
open private Common.lowRelation from Hub.CodeSetFacts
open private Prepared.Bearing.Pin.existsAt from Hub.ForcingMeasureRegistryMap
open private Prepared.Bearing.HeadSite.Five.fixedLow Prepared.Bearing.HeadSite.Five.inRank
  from Hub.CodeSiteChooseFire
open private Decide.NameChild.existsLevel from Hub.CodeFamilyCheckFirst
open private Q5Bounds.Choice.SetForcing.Term.fireF from Q5Bounds.Choice.TermTest
local notation "fires" => Q5Bounds.Choice.SetForcing.Term.fireF
variable {τ δ V G E L K₀ F k I J Z o ρ j' b' q' c' x' : Fin n}
namespace MixedHistory.Projected

open Atoms.Equation (makeSet openOne Unions)
open Order.Compose.Joint (Merge)

theorem accept {P : HF.Formula n} (a : Pf Γ P d) (sz : depth P ≤ 1000)
    (go : Force.extend id Γ (P :: Γ) → Pf (P :: Γ) P 0 → Pf (P :: Γ) .bot e) :
    Pf Γ .bot (max d e+3) :=
  cite a sz (of_decide_eq_true rfl) (go (Force.addContext Γ P) (get List.mem_cons_self))

theorem assumeStep (a : Pf Γ (stepF g b x y) d)
    (go : ∀ {Δ}, Force.extend id Γ Δ → Pf Δ (stepF g b x y) 0 → Pf Δ .bot e) :
    Pf Γ .bot (max d e+3) :=
  accept a ((dep_step ..).trans (by decide)) (fun i => go i)

theorem atHead (h : Query Ω Γ α θ H u β M t y σ C R κ p X D)
    (top : Stage Γ g θ V) (hit : Pf Γ (entry R q r) 512) :
    Pf Γ (stepF g θ q r) (2^228) := by
  have k := Common.lowRelation h.zone.env.ground.equality h.slice hit
  exact pad (atOrdinal h.law (pad (ordOfReg top.frame.reg) (by decide))
    (pad top.history (by decide)) (pad k (by decide))) (by decide)

theorem atTop (h : Query Ω Γ α θ H u β M t y σ C R κ p X D)
    (top : Stage Γ g (α 11) M) (hit : Pf Γ (edge (targetSite α) q r) 512) :
    Pf Γ (stepF g (α 11) q r) (2^228) := by
  have k := LowTag.Cut.readEdge (w:=targetSite α) h.zone.env.ground.equality h.zone.table hit
  exact pad (atOrdinal h.law (pad (ordOfReg top.frame.reg) (by decide))
    (pad top.history (by decide)) (pad k (by decide))) (by decide)

theorem toHead (h : Query Ω Γ α θ H u β M t y σ C R κ p X D)
    (bot : Stage Γ g θ V) (vq : Pf Γ (.mem q C) 12500)
    (hq : Pf Γ (stepF g θ r q) (2^160)) :
    Pf Γ (.mem r C) (2^200) ∧ Pf Γ (entry R r q) (2^200) := by
  have diag := Order.introduce (bot.history.andI (stepSelf hq) (Order.recordFits g θ r r))
  have val := ap (readCarrier (s:=θ) (B:=C) (pad h.slice.choice.carrier (by decide)) r).2 diag
  have rel := Order.introduce (bot.history.andI hq (Order.recordFits g θ r q))
  have low := ap (readCarrier (s:=θ) (B:=C) (pad h.slice.choice.carrier (by decide)) q).1 vq
  let P := Order.describes edgeF R θ
  have write := Order.Compose.Joint.Ordinals.writeAt (D:=R) (s:=θ)
    (d:=2^175) (get (u:=P) List.mem_cons_self) (.tail P h.zone.pair)
    (pad (Order.extra P rel) (by decide)) (pad (Order.extra P low) (by decide))
  exact ⟨pad val (by decide),pad (write.inlineProof h.slice.choice.edges) (by decide)⟩

private theorem combine (env : Order.Compose.Joint.Ordinals.Inputs Γ)
    (lo : Stage Γ g θ H) (hi : Stage Γ g b M)
    (lt : Pf Γ (.mem θ b) 0)
    (high : Pf Γ (stepF g b x x) 0) (low : Pf Γ (stepF g θ y c) 0)
    (cut : Pf Γ (cutF x θ c) 0)
    (pair : Pf Γ (doubleton x y p) 0) (un : Pf Γ (Atoms.Equation.join p z) 0) :
    Merge Γ g θ b x y c z := by
  have s := Order.Compose.Joint.Ordinals.unionSupport env hi.frame.reg lt high low pair un
  have l := Order.Compose.Joint.limits lo.frame
    (env.reverse (pad (ordOfReg lo.frame.reg) (by decide))) high low
  have rank := Order.Compose.mono env.ground (ordOfReg hi.frame.reg)
    (Decide.NameChild.existsLevel (unpack high).left.pf) lt (unpack low).left.pf
  exact ⟨env.ground,hi.history,high,low,⟨pad cut (by decide),small (dep_cut ..)⟩,l,
    s.left,s.right,s.split,s.rawZ,s.rankZ,pad rank (by decide)⟩

theorem joinSteps (env : Order.Compose.Joint.Ordinals.Inputs Γ)
    (pair : Order.pairLaw n ∈ Γ) (un : Unions Γ)
    (lo : Stage Γ g θ H) (hi : Stage Γ g b M)
    (lt : Pf Γ (.mem θ b) 0)
    (high : Pf Γ (stepF g b x x) 0) (low : Pf Γ (stepF g θ y c) 0)
    (cut : Pf Γ (cutF x θ c) 0)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ z, Pf Δ (stepF (f g) (f b) z (f x)) 0 →
        Pf Δ (stepF (f g) (f b) z (f y)) 0 →
        Pf Δ (Order.Compose.sub (f x) z) 256 → Pf Δ (Order.Compose.sub (f y) z) 256 →
        Pf Δ .bot d) :
    Pf Γ .bot (max d (2^200)+150) := by
  refine pad (openOne (q:=.bot) (e:=max d (2^200)+70) (makeSet pair x y)
    (of_decide_eq_true rfl) (of_decide_eq_true rfl) ?_) (by omega)
  intro Ξ i h
  refine pad (openOne (q:=.bot) (e:=max d (2^200)+12) ((un.map i).give 0)
    (of_decide_eq_true rfl) (of_decide_eq_true rfl) ?_) (by omega)
  intro Θ j v
  have k := comp i j
  have ck := carry k cut
  rw [renCut] at ck
  have mx := combine (z:=0) (p:=1) (env.map k) (lo.map k) (hi.map k) (carry k lt)
    (stepCarry k high) (stepCarry k low) ck (carry j h) v
  have left := mx.below mx.left (pad (unpack mx.high).left.pf (by decide))
  have right := mx.below mx.right mx.rankY
  refine pad (assumeStep (e:=max d (2^200)+3) left ?_) (by omega)
  intro _ l a
  refine pad (assumeStep (e:=d) (stepCarry l right) ?_) (by omega)
  intro _ u b
  have m := mx.map (comp l u)
  exact go (comp k (comp l u)) 0 (stepCarry u a) b m.left m.right

end MixedHistory.Projected

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Power.Recode.Common
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSitePowerShortJoin

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSitePowerShortFire
section


/-! Two lifts and agreement at the projection of a common extension. -/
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

open Order.Compose (ordOfReg stepCarry unpack regularAt stepSelf renCut renCoord renTest)
open Prepared.Bearing.HeadSite.Five.Mixing (Active Stage TriggerBasis nextStepOf TriggerInputs nextStepAt spec specMap)
open Prepared.Bearing.HeadSite.Five.HistoryTable (atOrdinal)
open GraphKit.Orders (stepF regularF coordinateF dep_cut dep_step dep_in dep_con dep_fire inLevelF)
open Greatest.Permutation (cite)
open private Order.recordFits from Hub.CodeEquationForward
open private MixedHistory.Projected.inputs from Hub.CodeInitialHistoryDecisionRun
open private Common.lowRelation from Hub.CodeSetFacts
open private Prepared.Bearing.Pin.existsAt from Hub.ForcingMeasureRegistryMap
open private Prepared.Bearing.HeadSite.Five.fixedLow Prepared.Bearing.HeadSite.Five.inRank
  from Hub.CodeSiteChooseFire
open private Decide.NameChild.existsLevel from Hub.CodeFamilyCheckFirst
open private Q5Bounds.Choice.SetForcing.Term.fireF from Q5Bounds.Choice.TermTest
local notation "fires" => Q5Bounds.Choice.SetForcing.Term.fireF
variable {τ δ V G E L K₀ F k I J Z o ρ j' b' q' c' x' : Fin n}
namespace MixedHistory.Projected

open Order.Compose (evalAt renFire)
open Order.Compose.Joint (historyRow makeFire retain)
open Prepared.Bearing.HeadSite.Five (orderedStep)
open Prepared.Bearing.HeadSite.Five.Mixing (openFiring withCutAt)
open private Order.Compose.introduceTest from Hub.CodeUnionQuotient
open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
attribute [local irreducible] stepF cutF regularF

private theorem follows (env : TriggerBasis Ω Γ o)
    (mid : Stage Γ g τ V) (high : Stage Γ g δ M)
    (lt : Pf Γ (.mem τ δ) 0)
    (db : Pf Γ (stepF g τ r b) 64)
    (hit : Pf Γ (fires g x τ b i c) 0) : Pf Γ (fires g x τ r i c) (2^226) := by
  refine pad (openFiring (Q:=fires g x τ r i c) (d:=2^225+200)
    hit (small (dep_fire ..)) ?_) (by decide)
  intro m Δ f j w a mem row tag
  rw [renFire]
  have l := carry j lt
  have t := high.map j
  have h := ((historyRow t.history l (f b) a).left.ap tag).pf
  have ra := nextStepOf (TriggerBasis.map env j) (mid.map j)
    (stepCarry j db) (pad h (by decide))
  let P := tripleF (f g) (f τ) (f r) a
  have tid := ((historyRow t.history l (f r) a).right.ap ra).pf
  have fr := makeFire (g:=f g) (r:=f r) (a:=a) (Order.extra P mem)
    (Order.extra P row) (get List.mem_cons_self)
  exact pad (fr.inlineProof tid) (by decide)

private theorem followAt (env : TriggerBasis Ω Γ o)
    (mid : Stage Γ g τ V) (high : Stage Γ g δ M)
    (lt : Pf Γ (.mem τ δ) 0)
    (db : Pf Γ (stepF g τ r b) (2^159))
    (hit : Pf Γ (fires g x τ b i c) (2^121)) :
    Pf Γ (fires g x τ r i c) (2^227) := by
  let P := stepF g τ r b
  let Q := fires g x τ b i c
  have j := comp (Force.addContext Γ P) (Force.addContext _ Q)
  have fr := follows (x:=x) (b:=b) (r:=r) (i:=i) (c:=c)
    (TriggerBasis.map env j) (mid.map j) (high.map j) (carry j lt)
    (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
  exact pad ((fr.inlineProof (Order.extra P hit)).inlineProof db) (by decide)

private theorem agreeAtCut (env : TriggerBasis Ω Γ o)
    (mid : Stage Γ g τ V) (high : Stage Γ g δ M)
    (lt : Pf Γ (.mem τ δ) 0) (co : Pf Γ (coordinateF τ) 0)
    (bb : Pf Γ (stepF g τ b b) 0)
    (ab : Pf Γ (stepF g δ a b) 0) (sl : Pf Γ (cutF a τ r) 0)
    (ax : Pf Γ (stepF g δ a x) (2^241)) (ay : Pf Γ (stepF g δ a y) (2^241))
    (left : Pf Γ (fires g x τ b i c) (2^121))
    (right : Pf Γ (fires g y τ b i c') (2^121)) :
    Pf Γ (.eq c c') (2^242) := by
  have raw := (unpack bb).right.right.left
  have fixed := Prepared.Bearing.HeadSite.Five.fixedLow high.ground
    (pad (ordOfReg mid.frame.reg) (by decide))
    (pad (unpack bb).left.pf (by decide))
  let P := cutF b τ b
  have j := Force.addContext Γ P
  have step := orderedStep (g:=g) (t:=τ) (s:=δ) (x:=a) (y:=b) (a:=r) (b:=b)
    (high.map j).ground (pad (mid.map j).regular (by decide))
    (pad (high.map j).regular (by decide)) (Order.extra P lt) (Order.extra P ab)
    ((raw.under P).pad (by decide))
    ⟨pad (Order.extra P sl) (by decide),small (dep_cut ..)⟩
    ⟨get List.mem_cons_self,small (dep_cut ..)⟩
  have db : Pf Γ (stepF g τ r b) (2^159) := pad (step.inlineProof fixed) (by decide)
  have block := ((historyRow high.history lt r r).right.ap (stepSelf db)).pf
  have test := Order.Compose.introduceTest sl block
  have ones := evalAt ax lt co test
  have others := evalAt ay lt co test
  have a' := retain ones (followAt env mid high lt db left)
  have b' := retain others (followAt env mid high lt db right)
  have w := ((Hit.mk ones (small (dep_con ..))).atSlot i).atSlot c
  exact pad (((w.left.ap a').atSlot c').ap b').pf (by decide)

/-- Row agreement is tested at the projection of the final common extension.
Both old guards remain active at that stronger condition. -/
theorem agreeRows (env : TriggerBasis Ω Γ o)
    (mid : Stage Γ g τ V) (high : Stage Γ g δ M)
    (lt : Pf Γ (.mem τ δ) 0) (co : Pf Γ (coordinateF τ) 0)
    (bb : Pf Γ (stepF g τ b b) 0) (ab : Pf Γ (stepF g δ a b) 0)
    (ax : Pf Γ (stepF g δ a x) (2^241)) (ay : Pf Γ (stepF g δ a y) (2^241))
    (left : Pf Γ (fires g x τ b i c) (2^121))
    (right : Pf Γ (fires g y τ b i c') (2^121)) :
    Pf Γ (.eq c c') (2^243) := by
  have c₀ := Order.Compose.cut high.ground (unpack ab).left.pf lt co a
  refine pad (withCutAt (Q:=.eq c c') (d:=2^242) (pad c₀ (by decide))
    (of_decide_eq_true rfl) ?_) (by decide)
  intro m Δ f k r sl
  have co' := carry k co
  rw [renCoord] at co'
  have fl := carry k left
  have fr := carry k right
  rw [renFire] at fl fr
  exact agreeAtCut (TriggerBasis.map env k) (mid.map k) (high.map k)
    (carry k lt) co' (stepCarry k bb) (stepCarry k ab) sl
    (stepCarry k ax) (stepCarry k ay) fl fr

open Order.Compose.Joint (shrink)
open Atoms.Equation (Unions)

private theorem includeStep
    (high : Stage Γ g δ M) (lt : Pf Γ (.mem τ δ) 0)
    (bv : Pf Γ (stepF g τ b x) 0) (ab : Pf Γ (stepF g δ a b) 0)
    (sub : Pf Γ (Order.Compose.sub x b) 256) :
    Pf Γ (stepF g δ a x) (2^121) := by
  have rank := Order.Compose.mono high.ground (ordOfReg high.frame.reg)
    (Decide.NameChild.existsLevel (unpack ab).left.pf) lt (unpack bv).right.left.pf
  exact pad (shrink (pad ab (by decide)) (pad sub (by decide)) (pad rank (by decide))) (by decide)

/-- First join b to r below the low cut. The union of their rows
lies below b, hence below the middle cut of x. The second union
joins this refinement with x. The two inclusions from the first join
are retained to recover the high comparisons with b and r. -/
theorem doubleLift (env : Order.Compose.Joint.Ordinals.Inputs Γ)
    (pair : Order.pairLaw n ∈ Γ) (un : Unions Γ) (scope : TriggerBasis Ω Γ o)
    (lo : Stage Γ g θ H) (mid : Stage Γ g τ V) (high : Stage Γ g δ M)
    (st : Pf Γ (.mem θ τ) 0) (lt : Pf Γ (.mem τ δ) 0)
    (bb : Pf Γ (stepF g τ b b) 0) (rc : Pf Γ (stepF g θ r c) 0)
    (cb : Pf Γ (cutF b θ c) 0)
    (xx : Pf Γ (stepF g δ x x) 0) (by' : Pf Γ (stepF g τ b y) 0)
    (cx : Pf Γ (cutF x τ y) 0)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ a, Pf Δ (stepF (f g) (f δ) a (f x)) 0 →
        Pf Δ (stepF (f g) (f δ) a (f b)) 0 →
        Pf Δ (stepF (f g) (f δ) a (f r)) 0 → Pf Δ .bot d) :
    Pf Γ .bot (max d (2^226)+500) := by
  refine pad (joinSteps (d:=max d (2^226)+330) env pair un lo mid st bb rc cb ?_) (by omega)
  intro m Δ f j t tb tr sb sr
  have u := nextStepOf (TriggerBasis.map scope j) (mid.map j)
    (pad tb (by decide)) (pad (stepCarry j by') (by decide))
  refine pad (assumeStep (e:=max d (2^226)+300) u ?_) (by omega)
  intro Ξ k ty
  have jk := comp j k
  have ck := carry jk cx
  rw [renCut] at ck
  have ii := env.map jk
  refine pad (joinSteps (d:=max d (2^226)+100) ii (Decide.Graph.carryPair jk pair)
    (un.map jk) (mid.map jk) (high.map jk) (carry jk lt) (stepCarry jk xx) ty ck ?_) (by omega)
  intro l Λ u h a ax at' _ _
  have v := comp k h
  have all := comp j v
  have su := carry v sb
  have sw := carry v sr
  rw [Order.Compose.renSub] at su sw
  have tb' := stepCarry v tb
  have tr' := stepCarry v tr
  have ab := includeStep (high.map all) (carry all lt) tb' at' su
  have ar := includeStep (high.map all) (carry all lt) tr' at' sw
  refine pad (assumeStep (e:=max d (2^121)+3) ab ?_) (by omega)
  intro _ k' z
  refine pad (assumeStep (e:=d) (stepCarry k' ar) ?_) (by omega)
  intro _ u' z'
  exact go (comp all (comp k' u')) a (stepCarry (comp k' u') ax) (stepCarry u' z) z'

open private Order.spec from Hub.CodeSetOrderPairs

private theorem highValid (h : Query Ω Γ α θ H u β M t y σ C R κ p X D)
    (high : Stage Γ g (α 11) M) (ax : Pf Γ (stepF g (α 11) a x) 0) :
    Pf Γ (Force.valid (targetSite α) a) 1024 := by
  have diag := Order.introduce (high.history.andI (stepSelf ax) (Order.recordFits g (α 11) a a))
  have sz : depth carrierF ≤ 420 := (GraphKit.Orders.dep_relation 1 0 0).trans (by decide)
  have k := (Order.spec h.zone.table.carrier a sz).2
  rw [Order.renameCarrier] at k
  exact pad (ap k diag) (by decide)

private theorem highEdge (h : Query Ω Γ α θ H u β M t y σ C R κ p X D)
    (high : Stage Γ g (α 11) M) (vx : Pf Γ (Force.valid (targetSite α) x) 12500)
    (ax : Pf Γ (stepF g (α 11) a x) 0) :
    Pf Γ (edge (targetSite α) a x) 17000 := by
  have rel := Order.introduce (high.history.andI ax (Order.recordFits g (α 11) a x))
  have sz : depth carrierF ≤ 420 := (GraphKit.Orders.dep_relation 1 0 0).trans (by decide)
  have k := (Order.spec h.zone.table.carrier x sz).1
  rw [Order.renameCarrier] at k
  exact pad (h.zone.table.write h.zone.pair (pad rel (by decide : _ ≤ 15000))
    (pad (ap k vx) (by decide))) (by decide)

private theorem highTag (h : Query Ω Γ α θ H u β M t y σ C R κ p X D)
    (high : Stage Γ g (α 11) M) (ar : Pf Γ (stepF g (α 11) a r) 0)
    (vr : Pf Γ (.mem r C) 512) (vb : Pf Γ (.mem b C) 512) (rb : Pf Γ (entry R r b) 512) :
    Pf Γ (edge (targetSite α) a b) (2^240) := by
  let P := entry R b b
  have i := Force.addContext Γ P
  have diag := (h.map i).raiseRelation (Order.extra P vb) (Order.extra P vb)
    (get List.mem_cons_self)
  have d := diag.inlineProof (ap (h.order.refl b) vb)
  have rel := h.raiseRelation vr vb rb
  let Q := relationF (α 11) r b
  let L := stepF g (α 11) r b
  have j := Force.addContext Γ Q
  have step := atOrdinal (Greatest.Permutation.Mixed.carryLaw j h.law)
    (pad (ordOfReg (high.map j).frame.reg) (by decide))
    (pad (high.map j).history (by decide)) (x:=r) (y:=b) (get List.mem_cons_self)
  have k := Force.addContext Γ L
  have past := nextStepAt (TriggerInputs.map (MixedHistory.Projected.inputs h) k)
    (high.map k) (pad (Order.extra L ar) (by decide)) (p:=b) (get List.mem_cons_self)
  have step' := past.inlineProof (step.inlineProof rel)
  have edge := Order.introduce (high.history.andI step' (Order.recordFits g (α 11) a b))
  exact pad (h.zone.table.write h.zone.pair (pad edge (by decide : _ ≤ 2^239))
    (pad d (by decide))) (by decide)

theorem useHighTag (h : Query Ω Γ α θ H u β M t y σ C R κ p X D)
    (high : Stage Γ g (α 11) M) (ax : Pf Γ (stepF g (α 11) a x) 0)
    (ar : Pf Γ (stepF g (α 11) a r) 0)
    (vr : Pf Γ (.mem r C) 512) (vb : Pf Γ (.mem b C) 512) (rb : Pf Γ (entry R r b) 512)
    (vx : Pf Γ (Force.valid (targetSite α) x) 12500)
    (cov : Pf Γ (covers (targetSite α) x b x') 512) :
    Pf Γ (stepF g (α 11) a x') (2^241) := by
  have va := highValid h high ax
  have xa := highEdge h high vx ax
  have ba := highTag h high ar vr vb rb
  let P := Force.valid (targetSite α) a
  let Q := edge (targetSite α) a x'
  have hit := useCover (Order.extra P cov) (v:=a) (get List.mem_cons_self)
    (Order.extra P xa) (Order.extra P ba)
  have j := Force.addContext Γ Q
  have ans := atTop (q:=a) (r:=x') (h.map j) (high.map j) (get List.mem_cons_self)
  exact pad (ans.inlineProof (hit.inlineProof va)) (by decide)

end MixedHistory.Projected

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Power.Recode.Common
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSitePowerShortFire

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSitePowerShortLevels
section



/-! Active selectors project to the head and force the original tail below each mixed test. -/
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

open Order.Compose (ordOfReg stepCarry unpack regularAt stepSelf renCut renCoord renTest)
open Prepared.Bearing.HeadSite.Five.Mixing (Active Stage TriggerBasis nextStepOf spec specMap)
open Prepared.Bearing.HeadSite.Five.HistoryTable (atOrdinal)
open GraphKit.Orders (stepF regularF coordinateF dep_cut dep_step dep_in dep_con dep_fire inLevelF)
open Greatest.Permutation (cite)
open private Order.recordFits from Hub.CodeEquationForward
open private MixedHistory.Projected.inputs from Hub.CodeInitialHistoryDecisionRun
open private Common.lowRelation from Hub.CodeSetFacts
open private Prepared.Bearing.Pin.existsAt from Hub.ForcingMeasureRegistryMap
open private Prepared.Bearing.HeadSite.Five.fixedLow Prepared.Bearing.HeadSite.Five.inRank
  from Hub.CodeSiteChooseFire
open private Decide.NameChild.existsLevel from Hub.CodeFamilyCheckFirst
open private Q5Bounds.Choice.SetForcing.Term.fireF from Q5Bounds.Choice.TermTest
local notation "fires" => Q5Bounds.Choice.SetForcing.Term.fireF
variable {τ δ V G E L K₀ F k I J Z o ρ j' b' q' c' x' : Fin n}
namespace MixedHistory.Projected

open Prepared.Bearing.HeadSite.Five.Mixing (Prompt Response SupportData projectStep)
open Order.Compose.Joint (stepUp)
variable {μ Z₀ : Fin n}
attribute [local irreducible] stepF cutF regularF spec

/-- The three stages and the two cuts relevant to a mixed row. -/
structure Levels (Γ : List (HF.Formula n)) (g θ τ δ μ V M z b l r : Fin n) : Prop where
  low : Stage Γ g θ μ
  middle : Stage Γ g τ V
  top : Stage Γ g δ M
  early : Pf Γ (.mem θ τ) 0
  late : Pf Γ (.mem τ δ) 0
  coord : Pf Γ (coordinateF τ) 0
  first : Pf Γ (cutF b θ r) 0
  second : Pf Γ (cutF z τ l) 0
  test : Pf Γ (stepF g τ b l) 0
  diag : Pf Γ (stepF g τ b b) 0

theorem Levels.map (a : Levels Γ g θ τ δ μ V M z b l r) (j : Force.extend f Γ Δ) :
    Levels Δ (f g) (f θ) (f τ) (f δ) (f μ) (f V) (f M) (f z) (f b) (f l) (f r) := by
  have co := carry j a.coord
  have c := carry j a.first
  have d := carry j a.second
  rw [renCoord] at co
  rw [renCut] at c d
  exact ⟨a.low.map j,a.middle.map j,a.top.map j,carry j a.early,carry j a.late,
    co,c,d,stepCarry j a.test,stepCarry j a.diag⟩

theorem Levels.project (h : Levels Γ g θ τ δ μ V M z b l r)
    (carrier : Pf Γ (Order.describes carrierF C θ) 24)
    (v : Active Γ g C W θ E τ b j c q x) :
    Pf Γ (stepF g θ r q) (2^159) := by
  exact pad (with_facts i keep [sel := v.selector, low := v.below] => by
    have k := h.map i
    exact projectStep (s:=θ) (p:=q) (g:=g) (t:=b) (j:=r) k.low.ground
      (pad k.low.regular (by decide)) k.early k.coord (B:=C) (pad (keep carrier) (by decide))
      (get sel) (get low) k.first) (by decide)

theorem Levels.liftBase (h : Levels Γ g θ τ δ μ V M z b l r)
    (env : Order.Compose.Joint.Ordinals.Inputs Γ) (basis : TriggerBasis Ω Γ o)
    (carrier : Pf Γ (Order.describes carrierF C θ) 24) (law : Order.closed n Order.Change.law ∈ Γ)
    (read : ∀ {y}, Pf Γ (entry R q y) 512 → Pf Γ (stepF g θ q y) (2^228))
    (v : Active Γ g C W θ E τ b j c q x)
    (vb : Pf Γ (.mem b' C) 512) (qb : Pf Γ (entry R q b') 512) :
    Pf Γ (stepF g τ b b') (2^231) := by
  have rq := h.project carrier v
  have f := read qb
  have ref := ap (readCarrier (B:=C) (s:=θ) (pad carrier (by decide)) b').1 vb
  have g₀ := atOrdinal (x:=b') (y:=b') law
    (pad (ordOfReg h.low.frame.reg) (by decide)) (pad h.low.history (by decide))
    (pad ref (by decide))
  have rb := with_facts j _keep [first := rq, second := f] =>
    nextStepOf (basis.map j) (h.map j).low (r:=r) (a:=q) (p:=b') (get first) (get second)
  exact pad (with_facts k _keep [self := g₀, next := rb] => by
    have d := h.map k
    have env := env.map k
    exact stepUp (x:=b) (g:=g) (c:=r) (y:=b') env.ground
      (env.reverse (pad (ordOfReg d.low.frame.reg) (by decide))) d.low.frame.reg
      d.middle.frame.reg d.early d.middle.history d.diag
      (get self) ⟨pad d.first (by decide),small (dep_cut ..)⟩ (get next)) (by decide)

private theorem belowCore (h : Levels Γ g θ τ δ μ V M z b l r)
    (env : Order.Compose.Joint.Ordinals.Inputs Γ) (basis : TriggerBasis Ω Γ o)
    (carrier : Pf Γ (Order.describes carrierF C θ) 24) (lim : Pf Γ (Head.limitAt θ) 0)
    (desc : Pf Γ (spec z M v C W θ E) 0)
    (car : Pf Γ (Order.describes carrierF W δ) 0)
    (vq : Pf Γ (.mem q C) 0) (vx : Pf Γ (.mem x W) 0) (hit : Pf Γ (entry E q x) 0)
    (cx : Pf Γ (cutF x θ b') 0) (sel : Pf Γ (stepF g τ b q) 0)
    (base : Pf Γ (stepF g τ b b') 0) (sx : Pf Γ (cutF x τ Z) 0) :
    Pf Γ (stepF g τ b Z) (2^230) := by
  have data : SupportData Γ C W θ θ δ :=
    ⟨env,pad carrier (by decide),pad car (by decide),.inr rfl⟩
  have prompt : Prompt Γ g θ C W θ δ μ M z v E q x b' :=
    ⟨data,h.low,h.top,pad lim (by decide),desc,vq,vx,hit,cx⟩
  have response : Response Γ g θ C W θ δ μ M z v E q x b' τ V b l := by
    refine ⟨prompt,h.middle,h.second,h.test,sel,base,?_⟩
    intro m Δ f k j hj
    exact pad (Order.Compose.trans (ordOfReg (h.map k).top.frame.reg)
      (h.map k).late hj) (by decide)
  exact response.belowOf basis sx

theorem Levels.below (h : Levels Γ g θ τ δ μ V M z b l r)
    (env : Order.Compose.Joint.Ordinals.Inputs Γ) (basis : TriggerBasis Ω Γ o)
    (carrier : Pf Γ (Order.describes carrierF C θ) 24) (lim : Pf Γ (Head.limitAt θ) 0)
    (upper : Pf Γ (Order.describes carrierF W δ) 128)
    (law : Order.closed n Order.Change.law ∈ Γ)
    (read : ∀ {y}, Pf Γ (entry R q y) 512 → Pf Γ (stepF g θ q y) (2^228))
    (desc : Pf Γ (spec z M v C W θ E) 0)
    (act : Active Γ g C W θ E τ b j c q x)
    (adm : Admits Γ ⟨C,R,u⟩ θ q x 512)
    (sx : Pf Γ (cutF x τ Z) 0) : Pf Γ (stepF g τ b Z) (2^233) := by
  obtain ⟨b',cx,vb,qb⟩ := adm
  have base := h.liftBase env basis carrier law read act vb qb
  exact pad (with_facts i keep [car := upper, sel := act.selector, img := act.image,
      hit := act.linked, cut := cx, below := act.below, start := base] =>
    belowCore (x:=x) (v:=v) (q:=q) (b':=b') (Z:=Z) (E:=E)
      (h.map i) (env.map i) (basis.map i) (keep carrier) (keep lim) (keep desc)
      (get car) (get sel) (get img) (get hit) (get cut) (get below) (get start) (keep sx))
    (by decide)

end MixedHistory.Projected

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Power.Recode.Common
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSitePowerShortLevels

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeHeadShortMixAgreement
section




/-! # Required agreement in the projected history mix -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Power.Recode.Common.MixedHistory.Projected
open Q5Bounds.Q5.Lower
open LaverWA0
open GraphKit.Orders (coordinateF)
open Force (Pf)
open Prepared.Bearing.HeadSite.Five.Mixing (Stage Active)

def AgreementAt (Ω : List (HF.Formula 1)) : Prop :=
  ∀ {n} {Γ : List (HF.Formula n)} {α : Fin 19 → Fin n}
    {θ H u β M t y σ C R κ p X D U B T i a s v K₀ L G F E z},
    State Ω Γ α θ H u β M t y σ C R κ p X D U B T i a s v K₀ L G F E z →
      ∀ g τ b, Stage Γ g (α 11) M → Pf Γ (.mem τ (α 11)) 0 → Pf Γ (coordinateF τ) 0 →
        Pf Γ (Order.Compose.test g z τ b) 0 →
        ∀ j c c' q x q' x', Active Γ g C (α 14) θ E τ b j c q x →
          Active Γ g C (α 14) θ E τ b j c' q' x' → Pf Γ (.eq c c') (limit+2^242)

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Power.Recode.Common.MixedHistory.Projected
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeHeadShortMixAgreement

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSitePowerShortAgreement
section



/-! Agreement of two active history rows at every later test. -/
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

open Order.Compose (ordOfReg stepCarry unpack regularAt stepSelf renCut renCoord renTest)
open Prepared.Bearing.HeadSite.Five.Mixing (Active Stage TriggerInputs nextStepAt spec specMap)
open Prepared.Bearing.HeadSite.Five.HistoryTable (atOrdinal)
open GraphKit.Orders (stepF regularF coordinateF dep_cut dep_step dep_in dep_con dep_fire inLevelF)
open Greatest.Permutation (cite)
open private Order.recordFits from Hub.CodeEquationForward
open private MixedHistory.Projected.inputs from Hub.CodeInitialHistoryDecisionRun
open private Common.lowRelation from Hub.CodeSetFacts
open private Prepared.Bearing.Pin.existsAt from Hub.ForcingMeasureRegistryMap
open private Prepared.Bearing.HeadSite.Five.fixedLow Prepared.Bearing.HeadSite.Five.inRank
  from Hub.CodeSiteChooseFire
open private Decide.NameChild.existsLevel from Hub.CodeFamilyCheckFirst
open private Q5Bounds.Choice.SetForcing.Term.fireF from Q5Bounds.Choice.TermTest
local notation "fires" => Q5Bounds.Choice.SetForcing.Term.fireF
variable {τ δ V G E L K₀ F k I J Z o ρ j' b' q' c' x' : Fin n}
namespace MixedHistory.Projected

open Prepared.Bearing.HeadSite.Five.Mixing (withCutAt)
open private Union.single from Hub.CodeSiteRankPowerEntry
variable {μ u' a' : Fin n}
attribute [local irreducible] stepF cutF regularF spec

private theorem denyLater (a : Query Ω Γ α θ H u β M t y σ C R κ p X D)
    (h : Levels Γ g θ τ (α 11) μ V M z b l r)
    (left : Active Γ g C (α 14) θ E τ b j c q x)
    (right : Active Γ g C (α 14) θ E τ b j c' q' x')
    (no : Pf Γ ((HF.Formula.eq c c').imp .bot) 96)
    (vr : Pf Γ (.mem s C) 512) (vh : Pf Γ (.mem u' C) 512)
    (sh : Pf Γ (entry R s u') 512)
    (cov : Pf Γ (covers (targetSite α) x u' x') 512)
    (ax : Pf Γ (stepF g (α 11) a' x) 0)
    (ab : Pf Γ (stepF g (α 11) a' b) 0)
    (as' : Pf Γ (stepF g (α 11) a' s) 0) :
    Pf Γ .bot (2^243+1) := by
  have ay := useHighTag a h.top ax as' vr vh sh left.image cov
  have eq := agreeRows (TriggerInputs.basis (MixedHistory.Projected.inputs a)) h.middle h.top h.late h.coord
    h.diag ab (pad ax (by decide)) ay left.firing right.firing
  exact pad (ap no eq) (by decide)

private theorem denySteps (a : Query Ω Γ α θ H u β M t y σ C R κ p X D)
    (h : Levels Γ g θ τ (α 11) μ V M z b l r)
    (left : Active Γ g C (α 14) θ E τ b j c q x)
    (right : Active Γ g C (α 14) θ E τ b j c' q' x')
    (no : Pf Γ ((HF.Formula.eq c c').imp .bot) 96)
    (vr : Pf Γ (.mem s C) 512) (sr : Pf Γ (entry R s r) 512)
    (vh : Pf Γ (.mem u' C) 512) (sh : Pf Γ (entry R s u') 512)
    (cov : Pf Γ (covers (targetSite α) x u' x') 512)
    (sx : Pf Γ (cutF x τ Z) 0) (low : Pf Γ (stepF g τ b Z) (2^233)) :
    Pf Γ .bot (2^243+1000) := by
  have self := ap ((Union.preorderAt a.scope).refl x) left.image
  let P := edge (targetSite α) x x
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
    (TriggerInputs.basis (MixedHistory.Projected.inputs a₀)) v'.low v'.middle v'.top v'.early v'.late
    v'.diag (stepCarry u sr') v'.first (stepCarry (comp j u) xx') low' c₀ ?_) (by decide)
  intro m Λ f m' z' zx zb zs
  have all := comp e m'
  exact denyLater (s:=f s) (u':=f u') (a':=z') (a.map all) (h.map all)
    (left.map all) (right.map all) (carry all no) (carry all vr) (carry all vh)
    (carry all sh) (carry all cov) zx zb zs

private theorem noTag (s₀ : State Ω Γ α θ H u β M t y σ C R κ p X D U B T i a s v K₀ L G F E z)
    (h : Levels Γ g θ τ (α 11) μ V M z b l r)
    (left : Active Γ g C (α 14) θ E τ b j c q x)
    (right : Active Γ g C (α 14) θ E τ b j c' q' x')
    (no : Pf Γ ((HF.Formula.eq c c').imp .bot) 96) :
    Reach Γ ⟨C,R,θ,targetSite α,u,σ,y⟩ r x x' (2^244) := by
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
    (TriggerInputs.basis (MixedHistory.Projected.inputs w.query))
    w.query.slice.choice.carrier w.query.slice.limit w.query.zone.table.carrier w.query.law
    (fun hit => atHead w.query levels.low hit) w.spec a' (Admits.map adm l') cut
  exact denySteps (s:=g'' (g' t')) (u':=g'' (g' u')) w.query levels a' (right.map all)
    (carry all no) (carry j vt) (carry j tr) (carry j vu) (carry j tu)
    (carry j cov) cut bx

private theorem dispute (s₀ : State Ω Γ α θ H u β M t y σ C R κ p X D U B T i a s v K₀ L G F E z)
    (h : Levels Γ g θ τ (α 11) μ V M z b l r)
    (left : Active Γ g C (α 14) θ E τ b j c q x)
    (right : Active Γ g C (α 14) θ E τ b j c' q' x')
    (no : Pf Γ ((HF.Formula.eq c c').imp .bot) 0) :
    Pf Γ .bot (limit+180000) := by
  have a₀ := s₀.query
  let P := HF.Formula.eq c' c
  have flip : Pf Γ (P.imp .bot) 96 := by
    have eq : Pf (P :: Γ) P 0 := get List.mem_cons_self
    have yes := (a₀.zone.env.ground.equality.push P).symm eq
    exact (ap (Order.extra P no) yes).impI.enlarge (of_decide_eq_true rfl) (by decide)
  obtain ⟨vr,rq⟩ := toHead a₀ h.low left.selector (pad (h.project a₀.slice.choice.carrier left) (by decide))
  have rr := (toHead a₀ h.low right.selector (pad (h.project a₀.slice.choice.carrier right) (by decide))).2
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

private theorem withTest (s₀ : State Ω Γ α θ H u β M t y σ C R κ p X D U B T i a s v K₀ L G F E z)
    (lo : Stage Γ g θ μ) (mid : Stage Γ g τ V) (high : Stage Γ g (α 11) M)
    (st : Pf Γ (.mem θ τ) 0) (lt : Pf Γ (.mem τ (α 11)) 0)
    (co : Pf Γ (coordinateF τ) 0) (sl : Pf Γ (cutF b θ r) 0)
    (test : Pf Γ (Order.Compose.test g z τ b) 0)
    (left : Active Γ g C (α 14) θ E τ b j c q x)
    (right : Active Γ g C (α 14) θ E τ b j c' q' x')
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
  have L : Levels _ g.succ θ.succ τ.succ (α 11).succ μ.succ V.succ M.succ
      z.succ b.succ 0 r.succ := ⟨lo.map all,mid.map all,high.map all,st',lt',co',
        sl',cz,test'',diag'⟩
  exact dispute (s₀.map all) L (left.map all) (right.map all) (carry all no)

private theorem atMiddle (s₀ : State Ω Γ α θ H u β M t y σ C R κ p X D U B T i a s v K₀ L G F E z)
    (mid : Stage Γ g τ V) (high : Stage Γ g (α 11) M)
    (lt : Pf Γ (.mem τ (α 11)) 0) (co : Pf Γ (coordinateF τ) 0)
    (test : Pf Γ (Order.Compose.test g z τ b) 0)
    (left : Active Γ g C (α 14) θ E τ b j c q x)
    (right : Active Γ g C (α 14) θ E τ b j c' q' x')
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

theorem agreementAt : AgreementAt Ω := by
  intro n Γ α θ H u β M t y σ C R κ p X D U B T i a s v K₀ L G F E z h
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

end MixedHistory.Projected

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Power.Recode.Common
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSitePowerShortAgreement

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSitePowerShortConsistent
section


/-! Membership of the mixed condition from stage consistency. -/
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

open Prepared.Bearing.HeadSite.Five.Mixing (Stage)
open GraphKit.Orders (stepF regularF inLevelF dep_relation)
open Order.Compose (renRaw renIn)
open private Common.diagonal from Hub.CodeSiteRankPairLive
open private Order.recordFits from Hub.CodeEquationForward
open private Order.spec from Hub.CodeSetOrderPairs
variable {G E K₀ L F : Fin n}
namespace MixedHistory.Projected

def StepAtAll (Ω : List (HF.Formula 1)) : Prop :=
  ∀ {n} {Γ : List (HF.Formula n)} {α : Fin 19 → Fin n}
    {θ H u β M t y σ C R κ p X D U B T i a s v K₀ L G F E z g},
    State Ω Γ α θ H u β M t y σ C R κ p X D U B T i a s v K₀ L G F E z →
    Stage Γ g (α 11) M → Pf Γ (Order.Compose.raw z) 0 →
    Pf Γ (inLevelF z (α 11)) 0 →
    Pf Γ (stepF g (α 11) z z) (limit+2^242+2^163)

attribute [local irreducible] regularF stepF Order.history Order.Compose.raw

private theorem atRecord (steps : StepAtAll Ω)
    (h : State Ω Γ α θ H u β M t y σ C R κ p X D U B T i a s v K₀ L G F E z)
    (old : Pf Γ (Order.Compose.raw z) 0) (rank : Pf Γ (inLevelF z (α 11)) 0)
    (rec₀ : Hit Γ (Order.record g (α 11) t t) 0) :
    Pf Γ (Force.valid (targetSite α) z) (limit+2^243) := by
  let P := regularF (α 11)
  let Q := Order.Compose.level (α 11) M
  let W := Order.history g (α 11)
  let Δ := W :: Q :: P :: Γ
  have j : Force.extend id Γ Δ := Atoms.EqLogic.keep fun _ h' =>
    .tail _ (.tail _ (.tail _ h'))
  have top : Stage Δ g (α 11) M :=
    ⟨h.query.zone.env.ground.map j,get (.tail _ (.tail _ List.mem_cons_self)),
      get (.tail _ List.mem_cons_self),get List.mem_cons_self⟩
  have st := h.map j
  have step := steps st top (Order.extra W (Order.extra Q (Order.extra P old)))
    (Order.extra W (Order.extra Q (Order.extra P rank)))
  have result := Order.introduce (top.history.andI step (Order.recordFits g (α 11) z z))
  have sz : depth carrierF ≤ 420 := (dep_relation 1 0 0).trans (by decide)
  have get' := (Order.spec st.query.zone.table.carrier z sz).2
  rw [Order.renameCarrier] at get'
  have out := ap get' result
  have a₁ := out.inlineProof (Order.extra Q (Order.extra P rec₀.left.pf))
  have a₂ := a₁.inlineProof (Order.extra P h.query.zone.hi.lev)
  exact pad (a₂.inlineProof h.query.zone.hi.reg) (by decide)

/-- Synchronize the mixed set with a history for the ambient order and
use its diagonal step to read membership in the high carrier. -/
theorem consistentOfSteps (steps : StepAtAll Ω) : Consistent Ω := by
  intro n Γ α θ H u β M t y σ C R κ p X D U B T i a s v K₀ L G F E z h old rank
  have q := Common.diagonal h.query.zone h.query.live
  have j := Union.opening q
  have v' := carry j old
  have r' := carry j rank
  rw [renRaw] at v'
  rw [renIn] at r'
  refine pad (q.elim (p:=Force.valid (targetSite α) z) (e:=limit+2^243)
    ?_ (of_decide_eq_true rfl)) (by decide)
  exact done (atRecord (g:=0) steps (h.map j) v' r' q.opened)

end MixedHistory.Projected

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Power.Recode.Common
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSitePowerShortConsistent

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeHeadShortMixMeeting
section



/-! # Old and new firings in a history selector

An early firing is already represented in the old cut. A late firing
opens an actual row of the projected table, so two such observations
fall under the local agreement hypothesis. -/
set_option pp.maxSteps 1000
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
open Prepared.Bearing.HeadSite.Five.Mixing (Stage Active spec headSub openFiring)
open Prepared.Bearing.HeadSite.Five.HistoryTable (atOrdinal)
open GraphKit.Orders (carrierF edgeF cutF relationF stepF regularF)
open private Line.rename_comp from Hub.ClassCost
namespace MixedHistory.Projected
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {w : Site n} {f : Fin n → Fin m} {Ω : List (HF.Formula 1)}
  {U W M x y c p j q a l H s t r v u θ β : Fin n} {α : Fin 19 → Fin n}
  {b g z h i σ C R κ N X D B T Y G E L K₀ F o : Fin n}

open GraphKit.Orders (dep_con coordinateF dep_cut inLevelF)
open Q5Bounds.Choice.SetForcing.Term (consistentF)
open private Q5Bounds.Choice.SetForcing.Term.fireF from Q5Bounds.Choice.TermTest
open private Prepared.Bearing.HeadSite.Five.Mixing.lateRow from Hub.CodeSiteChooseTriggerTest
local notation "fires" => Q5Bounds.Choice.SetForcing.Term.fireF
open Order.Compose (stepCarry regularAt unpack evalAt renCoord depthRaw)
variable {τ j' x' V : Fin n} {Q : HF.Formula n}

variable {δ : Fin n} {cap : Nat}

/-- The new row only needs its cut, the two level bounds, and agreement
of observations after every extension. Both history arguments supply
these laws, at different proof heights. -/
structure Meeting (Γ : List (HF.Formula n)) (θ H δ M C W v E z : Fin n) (cap : Nat) : Prop where
  lo : CheckRank.Frame Γ θ H
  env : Order.Compose.Joint.Ordinals.Inputs Γ
  lt : Pf Γ (.mem θ δ) 24
  carrier : Pf Γ (Order.describes carrierF C θ) 24
  law : Order.closed n Order.Change.law ∈ Γ
  live : Pf Γ (.mem v C) 512
  description : Pf Γ (spec z M v C W θ E) 0
  cut : Pf Γ (cutF z θ v) 0
  agree : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ g τ b, Stage Δ g (f δ) (f M) → Pf Δ (.mem τ (f δ)) 0 → Pf Δ (coordinateF τ) 0 →
      Pf Δ (Order.Compose.test g (f z) τ b) 0 →
      ∀ j c c' q x q' x', Active Δ g (f C) (f W) (f θ) (f E) τ b j c q x →
        Active Δ g (f C) (f W) (f θ) (f E) τ b j c' q' x' → Pf Δ (.eq c c') (cap+2^242)

theorem Meeting.map (h : Meeting Γ θ H δ M C W v E z cap) (i : Force.extend f Γ Δ) :
    Meeting Δ (f θ) (f H) (f δ) (f M) (f C) (f W) (f v) (f E) (f z) cap := by
  have d := carry i h.description
  have c := carry i h.cut
  have a := carry i h.carrier
  rw [Prepared.Bearing.HeadSite.Five.Mixing.specMap] at d
  rw [Order.Compose.renCut] at c
  rw [Order.describes,Line.rename_comp,SetArithmetic.two_map] at a
  exact ⟨h.lo.map i,h.env.map i,carry i h.lt,a,Greatest.Permutation.Mixed.carryLaw i h.law,
    carry i h.live,d,c,fun j => h.agree (comp i j)⟩

private theorem cutBounds (h : Meeting Γ θ H δ M C W v E z cap)
    (rawz : Pf Γ (Order.Compose.raw z) 0) (old : Pf Γ (stepF g θ v v) 0) :
    Order.Compose.Joint.Bounds Γ z v θ := by
  have k := h.lo
  have hq : Hit Γ (Order.Compose.raw z) 72 := ⟨pad rawz (by decide),small (depthRaw _)⟩
  constructor
  · intro m Δ f j w t i x b lt mem row
    exact pad (Order.Compose.Joint.earlyRow (k.map j) (hq.shiftRaw j)
      lt (j:=i) (y:=x) (b:=b) ⟨row,of_decide_eq_true rfl⟩ mem) (by decide)
  · intro m Δ f j w t i x b coord mem row
    have l := k.map j
    exact h.env.reverse (pad (ordOfReg k.reg) (by decide)) j t (ordOfReg (regularAt coord))
      (Order.Compose.Joint.rowStage l.ground (ordOfReg l.reg) (unpack (stepCarry j old)).left.pf mem row)

private theorem early (h : Meeting Γ θ H δ M C W v E z cap)
    (bot : Stage Γ g θ V) (bounds : Order.Compose.Joint.Bounds Γ z v θ)
    (old : Pf Γ (stepF g θ v v) 0)
    (low : Pf Γ (.mem τ θ) 0) (co : Pf Γ (coordinateF τ) 0)
    (test : Pf Γ (Order.Compose.test g z τ b) 0)
    (l : Pf Γ (fires g z τ b j x) 0) (r : Pf Γ (fires g z τ b j x') 0) :
    Pf Γ (.eq x x') (2^161) := by
  have hit := Order.Compose.Joint.trigger bot.ground bot.history (unpack old).left.pf low co
    (unpack old).right.right.left (headSub h.cut) test
  have c := evalAt old low co hit
  have move : Order.Compose.Joint.Sends Γ g τ b z v Order.Compose.Joint.H := bounds.back (g:=g) (r:=b) (c:=v)
    ⟨pad h.cut (by decide),small (dep_cut ..)⟩ low (pad c (by decide))
  have k := ((Hit.mk c (small (dep_con ..))).atSlot j).atSlot x
  exact pad (((k.left.ap (move.applyAt l)).atSlot x').ap (move.applyAt r)).pf (by decide)

private theorem activeAt (h : Meeting Γ θ H δ M C W v E z cap)
    (top : Stage Γ g δ M) (bounds : Order.Compose.Joint.Bounds Γ z v θ)
    (lt : Pf Γ (.mem τ δ) 0) (co : Pf Γ (coordinateF τ) 0)
    (late : Pf Γ (Force.N (.mem τ θ)) 0)
    (hit : Pf Γ (fires g z τ b j x) 0) (sz : depth Q ≤ 430)
    (use : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ → ∀ q y,
      Active Δ (f g) (f C) (f W) (f θ) (f E) (f τ) (f b) (f j) (f x) q y →
      Pf Δ (rename f Q) d) : Pf Γ Q (d+2^155+400+144) := by
  refine openFiring hit sz ?_
  intro m Δ f i w b' hw row r
  have c := carry i co
  rw [renCoord] at c
  have sm : depth (rename f Q) ≤ 430 := by rw [depth_rename]; exact sz
  refine Prepared.Bearing.HeadSite.Five.Mixing.lateRow (top.map i).ground.equality (h.map i).description (bounds.map i)
    c (carry i late) hw row sm ?_
  intro m' Δ' f' i' p y a' k
  rw [Line.rename_comp]
  have l := comp i i'
  exact use l p y (k.active (top.map l) (carry l lt) (carry i' r))

private theorem late (h : Meeting Γ θ H δ M C W v E z cap)
    (top : Stage Γ g δ M) (bounds : Order.Compose.Joint.Bounds Γ z v θ)
    (lt : Pf Γ (.mem τ δ) 0) (co : Pf Γ (coordinateF τ) 0)
    (later : Pf Γ (Force.N (.mem τ θ)) 0)
    (test : Pf Γ (Order.Compose.test g z τ b) 0)
    (l : Pf Γ (fires g z τ b j x) 0) (r : Pf Γ (fires g z τ b j x') 0) :
    Pf Γ (.eq x x') (cap+2^242+2^160) := by
  refine pad (activeAt (d:=cap+2^242+2^155+400+144) h top bounds lt co later l
    (of_decide_eq_true rfl) ?_) (by omega)
  intro m Δ f i q y a
  rw [rename]
  have c := carry i co
  rw [renCoord] at c
  refine activeAt (d:=cap+2^242) (h.map i) (top.map i) (bounds.map i) (carry i lt) c
    (carry i later) (j:=f j) (b:=f b) (x:=f x') (carry i r) (of_decide_eq_true rfl) ?_
  intro m' Δ' f' i' q' y' a'
  have e := comp i i'
  have c := carry e co
  have ht := carry e test
  rw [renCoord] at c
  rw [Order.Compose.renTest] at ht
  exact h.agree e _ _ _ (top.map e) (carry e lt) c ht _ _ _ _ _ _ _ (a.map i') a'

theorem meet (h : Meeting Γ θ H δ M C W v E z cap)
    (top : Stage Γ g δ M) (bot : Stage Γ g θ V)
    (rawz : Pf Γ (Order.Compose.raw z) 0) (old : Pf Γ (stepF g θ v v) 0)
    (lt : Pf Γ (.mem τ δ) 0) (co : Pf Γ (coordinateF τ) 0)
    (test : Pf Γ (Order.Compose.test g z τ b) 0)
    (l : Pf Γ (fires g z τ b j x) 0) (r : Pf Γ (fires g z τ b j x') 0) :
    Pf Γ (.eq x x') (cap+2^242+2^161) := by
  let P := HF.Formula.mem τ θ
  let N := Force.N P
  have bd := cutBounds h rawz old
  have i := Force.addContext Γ P
  have j' := Force.addContext Γ N
  have low := early (h.map i) (bot.map i) (bd.map i) (Order.extra P old)
    (get List.mem_cons_self) (Order.extra P co) (Order.extra P test) (Order.extra P l) (Order.extra P r)
  have high := late (h.map j') (top.map j') (bd.map j') (Order.extra N lt) (Order.extra N co)
    (get List.mem_cons_self) (Order.extra N test) (Order.extra N l) (Order.extra N r)
  exact pad (Order.Compose.Joint.byStage (Γ:=Γ) (t:=τ) (a:=θ) (P:=.eq x x')
    (of_decide_eq_true rfl) low high) (by omega)

open Order.Compose (renRaw renIn)
open Prepared.Bearing.HeadSite.PinBuild (readCarrier)

private theorem atTest (h : Meeting Γ θ H δ M C W v E z cap)
    (top : Stage Γ g δ M) (bot : Stage Γ g θ V)
    (rawz : Pf Γ (Order.Compose.raw z) 0) (old : Pf Γ (stepF g θ v v) 0)
    (lt : Pf Γ (.mem τ δ) 0) (coord : Pf Γ (coordinateF τ) 0)
    (test : Pf Γ (Order.Compose.test g z τ b) 0) :
    Pf Γ (consistentF g z z τ b) (cap+2^242+2^162) := by
  let P := fires g.succ.succ z.succ.succ τ.succ.succ b.succ.succ 1 0
  let R := fires g.succ.succ.succ z.succ.succ.succ τ.succ.succ.succ b.succ.succ.succ 2 0
  let Θ := (Γ.map (rename Fin.succ)).map (rename Fin.succ)
  let w := comp (Order.Compose.up Γ) (Order.Compose.up _)
  let k := comp (comp w (Force.addContext Θ P)) (Order.added R (P :: Θ))
  have c := carry k coord
  have a := carry k test
  have u := carry k rawz
  rw [renCoord] at c
  rw [Order.Compose.renTest] at a
  rw [renRaw] at u
  have p : Pf (P :: Θ) P 0 := get List.mem_cons_self
  have r := meet (j:=2) (x:=1) (x':=0) (τ:=τ.succ.succ.succ) (b:=b.succ.succ.succ) (h.map k) (top.map k) (bot.map k)
    u (stepCarry k old) (carry k lt) c a (carry (Order.added R (P :: Θ)) p) (get List.mem_cons_self)
  exact pad (((done r).imp.all.imp.leftRight (done p).imp).all.all
    (small (dep_con g z z τ b))) (by omega)

private theorem aboveCut (h : Meeting Γ θ H δ M C W v E z cap)
    (top : Stage Γ g δ M) (bot : Stage Γ g θ V)
    (rawz : Pf Γ (Order.Compose.raw z) 0) (rank : Pf Γ (inLevelF z δ) 0)
    (old : Pf Γ (stepF g θ v v) 0) :
    Pf Γ (stepF g δ z z) (cap+2^242+2^162+86) := by
  refine Order.Compose.build (pad rank (Nat.zero_le _)) (pad rank (Nat.zero_le _))
    (pad rawz (Nat.zero_le _)) ?_
  intro m Δ f j τ b lt coord test
  have w := carry j rawz
  rw [renRaw] at w
  exact atTest (h.map j) (top.map j) (bot.map j) w (stepCarry j old) lt coord test

theorem Meeting.step (h : Meeting Γ θ H δ M C W v E z cap)
    (top : Stage Γ g δ M) (rawz : Pf Γ (Order.Compose.raw z) 0) (rank : Pf Γ (inLevelF z δ) 0) :
    Pf Γ (stepF g δ z z) (cap+2^242+2^163) := by
  refine pad (top.lower (d:=cap+2^242+2^162+120) (η:=θ)
    (pad h.lo.reg (by decide)) (pad h.lt (by decide))
    ((GraphKit.Orders.dep_step ..).trans (by decide)) ?_) (by omega)
  intro m Δ f j V bot _
  rw [Order.renameStep]
  have a := h.map j
  have r := ap (readCarrier (B:=f C) (s:=f θ) (pad a.carrier (by decide)) (f v)).1 a.live
  have old := atOrdinal a.law (pad (ordOfReg bot.frame.reg) (by decide))
    (pad bot.history (by decide)) (pad r (by decide))
  let P := stepF (f g) (f θ) (f v) (f v)
  have i := Force.addContext Δ P
  have x := carry j rawz
  have y := carry j rank
  rw [renRaw] at x
  rw [renIn] at y
  have w := aboveCut (a.map i) ((top.map j).map i) (bot.map i)
    (Order.extra P x) (Order.extra P y) (get List.mem_cons_self)
  exact pad (Greatest.Permutation.cite old ((GraphKit.Orders.dep_step ..).trans (by decide))
    ((GraphKit.Orders.dep_step ..).trans (by decide)) w) (by omega)

theorem stepFromAgreement (agree : AgreementAt Ω) (h : State Ω Γ α θ H u β M t y σ C R κ p X D U B T i a s v K₀ L G F E z)
    (top : Stage Γ g (α 11) M) (rawz : Pf Γ (Order.Compose.raw z) 0) (rank : Pf Γ (inLevelF z (α 11)) 0) :
    Pf Γ (stepF g (α 11) z z) (limit+2^242+2^163) := by
  have data : Meeting Γ θ H (α 11) M C (α 14) v E z limit :=
    ⟨h.query.zone.lo,h.query.zone.env,h.query.zone.lt,h.query.slice.choice.carrier,h.query.law,
      h.live,h.spec,h.cut,fun i => agree (h.map i)⟩
  exact data.step top rawz rank

end MixedHistory.Projected
end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Power.Recode.Common
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeHeadShortMixMeeting

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSitePowerShortClosure
section





/-! # Closure of the projected history mix

The very same construction provides a new move on a short history
and the final lower bound on a full history. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Power.Recode.Common
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish

namespace MixedHistory.Projected
variable {Ω : List (HF.Formula 1)}

theorem consistent : Consistent Ω := by
  have steps : StepAtAll Ω := by
    intro n Γ α θ H u β M t y σ C R κ p X D U B T i a s v K₀ L G F E z g
      h top old rank
    exact stepFromAgreement agreementAt h top old rank
  intro n Γ α θ H u β M t y σ C R κ p X D U B T i a s v K₀ L G F E z h old rank
  exact consistentOfSteps steps h old rank

theorem closure (paid : ∀ r ∈ allFees, closedAtInput r.sentence ∈ Ω) : HistoryClosure Ω := by
  intro n Γ α θ H u β M t y σ C R κ p X D U B T h names
  exact history paid consistent coversAll h names

theorem short (paid : ∀ r ∈ allFees, closedAtInput r.sentence ∈ Ω) : ShortClosure Ω := by
  intro n Γ α θ H u β M t y σ C R κ p X D U B T h names
  exact HistoryClosure.short (closure paid) h names

end MixedHistory.Projected
end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Power.Recode.Common
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSitePowerShortClosure

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeInitialHistoryGroundState
section




/-! # A mixed candidate over the two orders at a local failure

The comparison table is known only through its reading law. A recorded
pair consists of a genuine head condition and a value read there from
the checked history. Retain the point from which the descent starts as
a separate record, even when the preceding history is empty.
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

abbrev limit : Nat := 2^248 + 2^247

structure Input (Γ : List (HF.Formula n)) (w : Site n)
    (θ H δ₀ M t C R p D : Fin n) : Prop where
  zone : Region Γ w θ H δ₀ M
  base : SiteAt Γ C R θ
  rules : Rules Γ ⟨C,R,w.names⟩
  same : Pf Γ (Same.allChecks ⟨C,R,w.names⟩) (2^246+31)
  live : Pf Γ (Force.valid w t) 512
  low : Pf Γ (.mem p C) 512
  cut : LowTag.Cut Γ t θ H p
  point : Pf Γ (checkAt D t) 512

theorem Input.map (u : Input Γ w θ H δ₀ M t C R p D) (j : Force.extend f Γ Δ) :
    Input Δ (w.map f) (f θ) (f H) (f δ₀) (f M) (f t) (f C) (f R) (f p) (f D) :=
  ⟨u.zone.map j,u.base.map j,u.rules.map j,sameMap j u.same,carryValid j u.live,
   carry j u.low,u.cut.map j,carryCheck j u.point⟩

structure State (Γ : List (HF.Formula n)) (w : Site n)
    (θ H δ₀ M t C R p X D F₀ B T i a s v K₀ L G F E z : Fin n) : Prop where
  query : Input Γ w θ H δ₀ M t C R p D
  read : Read Γ ⟨C,R,w.names⟩ w F₀ θ B
  length : Pf Γ (.mem i θ) 24
  checked : Pf Γ (checkAt a i) 24
  live : Pf Γ (.mem v C) 512
  start : Pf Γ (entry R v p) (2^239+18)
  history : Pf Γ (History ⟨C,R,w.names⟩ v a X s) (2^247)
  good : Pf Γ (GoodAt ⟨C,R,w.names⟩ v a s X B T D) (2^247)
  table : Records.Table Γ ⟨C,R,θ,w,θ,θ,θ⟩ i v s K₀ L G
  image : Image Γ (w) C G v t F E
  spec : Pf Γ (spec z M v C (w.carrier) θ E) 0
  cut : Pf Γ (cutF z θ v) 0

theorem State.map (h : State Γ w θ H δ₀ M t C R p X D F₀ B T i a s v K₀ L G F E z)
    (j : Force.extend f Γ Δ) :
    State Δ (w.map f) (f θ) (f H) (f δ₀) (f M) (f t) (f C) (f R) (f p) (f X) (f D) (f F₀) (f B) (f T) (f i) (f a) (f s) (f v) (f K₀) (f L) (f G)
      (f F) (f E) (f z) := by
  have desc := carry j h.spec
  have cut := carry j h.cut
  rw [Prepared.Bearing.HeadSite.Five.Mixing.specMap] at desc
  rw [Order.Compose.renCut] at cut
  exact ⟨h.query.map j,Read.map h.read j,carry j h.length,
    carryCheck j h.checked,carry j h.live,carry j h.start,carryHistory j h.history,
    carryPrefix j h.good,h.table.map j,h.image.map j,desc,cut⟩

open Greatest.Permutation (cite changeTwo pairInj)
open private MixedHistory.Records.keySlots from Hub.CodeSitePowerShortCandidate
open private Union.single from Hub.CodeSiteRankPowerEntry
open QuotientRows (payload)
attribute [local irreducible] checkAt Q5Bounds.Choice.SetForcing.Atomic.translate

theorem State.inspect (h : State Γ w θ H δ₀ M t C R p X D F₀ B T i a s v K₀ L G F E z)
    (hit : Pf Γ (entry E q x) e)
    (initial : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      Pf Δ (.eq (f v) (f q)) 0 → Pf Δ (.eq (f t) (f x)) 0 → Pf Δ .bot d)
    (past : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ j k r J Y, Hit Δ (Records.fields ((⟨C,R,θ,w,θ,θ,θ⟩ : QuotientRows.Args n).map f)
        (f i) (f v) (f s) r j (f q) k (f x) J Y) 0 → Pf Δ .bot d) :
    Pf Γ .bot (max e d + 64000) := by
  have eq := h.query.zone.env.ground.equality
  refine pad (h.image.split (d:=d+40000) eq hit
    (fun j a b => pad (initial j a b) (by omega)) ?_) (by omega)
  intro m Δ f l j k key row
  refine pad ((h.table.map l).entryAt (e:=d+16000) (eq.map l) (k:=k) (x:=f x)
    (pad row (by decide)) ?_) (by omega)
  intro o Ξ g b r j' q' J Y law
  have orig : Pf Ξ (op (g j) (g (f q)) (g k)) 0 := carry b key
  have a := law
  unfold Records.fields at a
  have c := comp l b
  obtain ⟨ej,eq'⟩ := pairInj (eq.map c) a.left.pf orig
  have z' := MixedHistory.Records.keySlots (eq.map c) (pad ej (by decide)) (pad eq' (by decide)) law
  let P := Records.fields ((⟨C,R,θ,w,θ,θ,θ⟩ : QuotientRows.Args n).map (g ∘ f))
    (g (f i)) (g (f v)) (g (f s)) r (g j) (g (f q)) (g k) (g (f x)) J Y
  have w := Force.addContext Ξ P
  have ans := past (comp c w) (g j) (g k) r J Y ⟨get List.mem_cons_self,z'.size⟩
  exact pad (cite z'.pf (z'.size.trans (by decide)) (of_decide_eq_true rfl) ans) (by omega)

private theorem initialActive
    (h : State Γ w θ H δ₀ M t C R p X D F₀ B T i a s v K₀ L G F E z)
    (same : Pf Γ (.eq v q) 0) (pair : Pf Γ (.eq t x) 0) :
    Pf Γ (payload .member ⟨C,R,θ,w,θ,θ,θ⟩ q x) (2^239+16000) := by
  let A : QuotientRows.Args n := ⟨C,R,θ,w,θ,θ,θ⟩
  let b : QuotientRows.Args 6 := ⟨2,3,4,⟨5,5,5⟩,5,5,5⟩
  let P : HF.Formula 6 := payload .member b 0 1
  let w : Fin 4 → Fin n := Fin.cases C (three R θ (w.carrier))
  have l := h.query
  have yes : Admits Γ A.head A.θ v t (2^239+18) :=
    ⟨p,pad l.cut.desc.pf (by decide),l.low,h.start⟩
  have act := QuotientRows.activePayload (A:=A) h.query.live yes
  have sz := QuotientRows.payloadSize .member b 0 1
  have input : Pf Γ (rename (Fin.cases v (Fin.cases t w)) P) (max (2^239+18) 512+84) := by
    unfold P
    rw [QuotientRows.payloadMap]
    exact act
  have out := changeTwo h.query.zone.env.ground.equality P (sz.trans (by decide))
    w same pair input
  unfold P at out
  rw [QuotientRows.payloadMap] at out
  exact pad out (by decide)

theorem State.admitsAt (h : State Γ w θ H δ₀ M t C R p X D F₀ B T i a s v K₀ L G F E z)
    (hit : Pf Γ (entry E q x) e)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      Admits Δ ((⟨C,R,w.names⟩ : Site n).map f) (f θ) (f q) (f x) 512 → Pf Δ .bot d) :
    Pf Γ .bot (max e d + 2^240) := by
  let A : QuotientRows.Args n := ⟨C,R,θ,w,θ,θ,θ⟩
  let P := payload .member A q x
  have sz := QuotientRows.payloadSize .member A q x
  have body : Pf (P :: Γ) .bot (max 24 d + 48) := by
    have a : Hit (P :: Γ) P 0 := ⟨get List.mem_cons_self,sz⟩
    change Hit (P :: Γ) (QuotientRows.activeAt A q x) 0 at a
    unfold QuotientRows.activeAt QuotientRows.feeds at a
    refine Union.single (Q:=.bot) (d:=d) a.right (of_decide_eq_true rfl) ?_
    intro Δ k b _
    exact go (comp (Force.addContext Γ P) k)
      ⟨0,pad b.left.pf (by decide),pad b.right.left.pf (by decide),
        pad b.right.right.pf (by decide)⟩
  have yes : Pf Γ P (e+2^239+90000) := by
    let N := P.imp .bot
    have a := Force.addContext Γ N
    have z' : Pf (N :: Γ) .bot (e+2^239+85000) := by
      refine pad ((h.map a).inspect (d:=2^239+17000) (q:=q) (x:=x) (Order.extra N hit) ?_ ?_) (by omega)
      · intro m Δ f b vp tx
        have a' := initialActive (h.map (comp a b)) vp tx
        have no : Pf Δ ((payload .member (A.map f) (f q) (f x)).imp .bot) 0 := by
          have u' : Pf Δ (rename f N) 0 := get (b _ List.mem_cons_self)
          unfold N P at u'
          rw [rename,QuotientRows.payloadMap] at u'
          exact u'
        exact pad (ap no a') (by decide)
      intro m Δ f b j k r J Y law
      have no : Pf Δ ((payload .member (A.map f) (f q) (f x)).imp .bot) 0 := by
        have u' : Pf Δ (rename f N) 0 := get (b _ List.mem_cons_self)
        unfold N P at u'
        rw [rename,QuotientRows.payloadMap] at u'
        exact u'
      unfold Records.fields at law
      exact pad (ap no law.right.right.right.right.right.left.pf) (by decide)
    apply z'.impI.classical.enlarge _ (by omega)
    change depth P ≤ 430 at sz
    simp only [N,price,depth,K]
    omega
  exact pad (cite yes (sz.trans (by decide)) (of_decide_eq_true rfl) body) (by omega)

end GeneralMix

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Power.Recode.Common
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeInitialHistoryGroundState

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeInitialHistoryGroundCandidate
section


/-! # Image and candidate for a history at two regular stages

Project the table to the selector graph including the starting pair.
The mixed candidate keeps its prescribed cut. If all selectors are
secured, the starting pair witnesses that the candidate is below
the original condition. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Power.Recode.Common.GeneralMix
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_ex depth_rename)
open Order.Compose (Hit Goal done bounded)
open Force (Pf K Site get ap pad carry comp edge carryEdge carryValid)
open Order.Compose (small ordOfReg)
open GroundRules (Ready Rule)
open Hierarchy.FirstHead (powerLaw)
open HeadForcing.Normal (ProductBound withProduct)
open GraphKit.Orders (cutF)
open Prepared.Bearing.HeadSite.Five.Mixing (spec specSize headCut mixRule)
open GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion (SiteAt)
open MixedHistory.Projected (Image Secures rule describes describesSize)
open private MixedHistory.Projected.separate
  from Hub.CodeSitePowerShortCandidate
open private Prepared.Bearing.HeadSite.Five.inRank
  from Hub.CodeSiteChooseFire
open private LowTag.projected LowTag.Cut.ofDiagonal from Hub.CodeJointLowCut
variable {n m d : Nat} {Γ : List (HF.Formula n)} {w : Site n}
  {C R θ H b M G E v t B p z : Fin n} {laws : List Rule}

theorem withImage (h : Ready Γ laws) (paid : MixedHistory.Projected.rule ∈ laws) (Z : Region Γ w θ H b M)
    (pwr : Order.closed n powerLaw ∈ Γ) (C G v t : Fin n)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ B E, Image Δ (w.map f) (f C) (f G) (f v) (f t) B E → Pf Δ .bot d) :
    Pf Γ .bot (max 8 d+240) := by
  refine pad (withProduct (d:=max 8 d+48) C w.carrier Z.env.ground.equality Z.pair
    Z.un pwr ?_) (by omega)
  intro m Δ f k D rows
  let P := describes (f G).succ (f v).succ (f t).succ D.succ 0
  have j := Order.added P Δ
  have ans := go (comp k j) D.succ 0 ⟨ProductBound.map rows j,get List.mem_cons_self⟩
  have sz : depth (ex P) ≤ 430 := by
    have a : depth P ≤ 128 := describesSize ..
    rw [depth_ex]; omega
  exact (MixedHistory.Projected.separate (h.map k) paid (f G) (f v) (f t) D).exE
    (q:=.bot) ans (Order.room sz) (of_decide_eq_true rfl)

private theorem cut (Z : Region Γ w θ H b M) (S : SiteAt Γ C R θ)
    (vv : Pf Γ (.mem v C) 512) (h : Pf Γ (spec z M v C w.carrier θ E) 0) :
    Pf Γ (cutF z θ v) (2^158) := by
  let P := HF.Formula.mem v C
  let V := Order.Compose.level b M
  have i := comp (Force.addContext Γ P) (Force.addContext _ V)
  have a := Z.map i
  have lo := Prepared.Bearing.HeadSite.Five.inRank (D:=C) (s:=θ) (y:=v)
    (pad (S.map i).carrier (by decide)) (get (.tail _ List.mem_cons_self))
  have c := headCut a.env (ordOfReg a.lo.reg) (ordOfReg a.hi.reg)
    (pad a.lt (by decide)) (get List.mem_cons_self) (Order.extra V (Order.extra P h)) lo
  exact pad ((c.inlineProof (Order.extra P Z.hi.lev)).inlineProof vv) (by decide)

theorem withCandidate (ready : Ready Γ laws) (paid : mixRule ∈ laws)
    (Z : Region Γ w θ H b M) (S : SiteAt Γ C R θ)
    (vv : Pf Γ (.mem v C) 512) (E : Fin n)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ z, Pf Δ (spec z (f M) (f v) (f C) (f w.carrier) (f θ) (f E)) 0 →
        Pf Δ (cutF z (f θ) (f v)) 0 → Pf Δ .bot d) :
    Pf Γ .bot (max d (2^158)+64) := by
  let P := spec 0 M.succ v.succ C.succ w.carrier.succ θ.succ E.succ
  let D := cutF 0 θ.succ v.succ
  have i := Order.added P Γ
  have h : Pf (P :: Γ.map (rename Fin.succ)) P 0 := get List.mem_cons_self
  have c := cut (z:=0) (E:=E.succ) (Z.map i) (S.map i) (carry i vv) h
  have j := Force.addContext (P :: Γ.map (rename Fin.succ)) D
  have z := go (comp i j) 0 (Order.extra D h) (get List.mem_cons_self)
  have ans := Greatest.Permutation.cite (Q:=.bot) c
    ((GraphKit.Orders.dep_cut ..).trans (by decide)) (of_decide_eq_true rfl) z
  have sz : depth (ex P) ≤ 430 := by
    have a : depth P ≤ 150 := specSize ..
    rw [depth_ex]; omega
  have sep := Prepared.Bearing.HeadSite.Five.Mixing.separate
    (ready _ paid) M v C w.carrier θ E
  exact pad (sep.exE (q:=.bot) ans (Order.room sz) (of_decide_eq_true rfl)) (by omega)

theorem first (t' : Image Γ w C G v t B E)
    (Z : Region Γ w θ H b M) (low : LowTag.Cut Γ t θ H p)
    (high : Force.Preorder Γ w) (vv : Pf Γ (.mem v C) 512)
    (vt : Pf Γ (Force.valid w t) 512) (vz : Pf Γ (Force.valid w z) 512)
    (cz : Pf Γ (cutF z θ v) 0) (ok : Secures Γ w C E z) :
    Pf Γ (edge w z t) (2^244) := by
  have l : LowTag.Cut Γ z θ H v :=
    ⟨Z.lo,⟨pad cz (by decide),small (GraphKit.Orders.dep_cut ..)⟩,low.incl⟩
  have proj := LowTag.Cut.ofDiagonal l Z.hi Z.lt (Z.upper.diagonal vz).pf
  unfold LowTag.projected at proj
  have u := proj.right
  have zv := Z.upper.write u.left.pf u.right.pf
  have zz := ap (high.refl z) vz
  have cv : Pf Γ (covers w z v t) (2^242) :=
    ok (Atoms.EqLogic.keep (fun _ h => h)) v t vv vt (t'.initial Z.pair vv vt)
  let P := covers w z v t
  have e := useCover (w:=w) (q:=z) (a:=v) (s:=t) (get (Γ:=P :: Γ) List.mem_cons_self)
    (Order.extra P vz) (Order.extra P zz) (Order.extra P zv)
  exact pad (e.inlineProof cv) (by decide)

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Power.Recode.Common.GeneralMix
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeInitialHistoryGroundCandidate
