import Hub.CodeSiteBuildRows
import Hub.CodeForcedUniqueInduction
import Hub.CodeSearchZero
import Hub.CodeSiteRankFrame
import Hub.CodeSiteChooseCollectVacant
import Hub.CodeCheckSuccessor
import Hub.CodeFamilyCleanValue
import Hub.CodeSiteTagReport
import Hub.CodeSiteTagRank
import Hub.CodeSitePositiveWitness
import Hub.CodeRowUnaryLookupTag
import Hub.CodeRowDecoderWitness
import Hub.CodeRowInputBook
import Hub.CodeRowFlagLow
import Hub.CodeRowBinderAlignVariables
import Hub.CodeSiteRankPairLive
import Hub.CodeInitialExclusionTablesScope
import Hub.CodeSitePowerCommonRead
import Hub.CodeSitePowerShortCandidate
import Hub.CodeSitePowerCommonRows
import Hub.CodeHeadSpace
import Hub.CodeSiteRankChoiceSpec
import Hub.CodeSitePureInduction
import Hub.ForcingCheckLowRules
import Hub.CodeSitePositiveNumeric
import Hub.CodeSitePositiveProofTail
import Hub.CodeRowSubstGates
import Hub.CodeSiteRankPowerEntry
import Hub.CodeSiteRankUnionProjectionRow
import Hub.CodeRowGateRejectKey
import Hub.CodeSiteWalkNext
import Hub.CodeSiteChooseRows
import Hub.CodeSiteTagSchemeRules
import Hub.ForcingGraphEarlyPack
import Hub.CodeSiteRankPowerComparison

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteRankOmegaRules
section










/-! # Collect the ranks of the tags of the checked numbers

For each number the tag of its check has a unique value.  We only
collect ordinal bounds on those values, so we do not choose graphs or
selectors simultaneously. -/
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
open Q5Bounds.Frontend.SetProof.Order Order.Compose
open GraphKit.Orders (inLevelF dep_in)
open CollectBounds (atPair below Collected)
open Force (checkAt)
open Decide.CheckSeparation
variable {S z β i j C : Fin n}
attribute [local irreducible] checkAt

namespace NameBound

def tags (y i : Fin n) := ex (andF (Graph.tag y.succ 0) (bounded 0 i.succ))
def test (x i : Fin n) := ex (andF (checkAt 0 x.succ) (tags 0 i.succ))
def R := test (0 : Fin 2) 1

theorem tagsMap (f : Fin n → Fin m) : rename f (tags y i) = tags (f y) (f i) := by
  simp only [tags, Line.rename_ex, Line.rename_and, Graph.tagMap, renBounded]
  rfl

theorem testMap (f : Fin n → Fin m) : rename f (test x i) = test (f x) (f i) := by
  simp only [test, Line.rename_ex, Line.rename_and, renCheck, tagsMap]
  rfl

theorem atTest (σ : Fin 0 → Fin n) : atPair (k:=0) R σ x i = test x i := by
  rw [atPair, R, testMap]
  rfl

theorem size : depth R ≤ 300 := by
  have s : depth GraphKit.Checks.formula ≤ 250 := by
    rw [GraphKit.Checks.formula,depth_rename]
    decide +kernel
  have u : depth (Graph.tag (1 : Fin 4) 0) ≤ 60 := by decide +kernel
  have v := boundedDepth (0 : Fin 4) 3
  change depth (ex (andF (checkAt 0 (1 : Fin 3))
    (ex (andF (Graph.tag 1 0) (bounded 0 3))))) ≤ 300
  rw [depth_ex,depth_and,checkAt,depth_rename,depth_ex,depth_and]
  omega

theorem put (ch : Pf Γ (checkAt y x) 24) (t : Pf Γ (Graph.tag y z) 24)
    (p : Pf Γ (bounded z i) 24) : Pf Γ (test x i) 96 := by
  have s : depth (test x i) ≤ 430 := by
    rw [← atTest Fin.elim0,atPair,depth_rename]
    exact size.trans (by decide)
  have g : Goal Γ (tags y i) 60 := by
    refine Goal.witness (d:=48) (P:=andF (Graph.tag y.succ 0) (bounded 0 i.succ)) z ?_
    rw [Line.rename_and,Graph.tagMap,renBounded]
    exact (done t).leftRight (done p)
  have r : Goal Γ (test x i) 96 := by
    refine Goal.witness (d:=84) (P:=andF (checkAt 0 x.succ) (tags 0 i.succ)) y ?_
    rw [Line.rename_and,renCheck,tagsMap]
    exact (done ch).leftRight g
  exact r s

set_option maxHeartbeats 270000 in
theorem transfer (a : Family.Laws Γ) (l : Rank.Layer Γ β)
    (ch : Pf Γ (checkAt y x) 24) (t : Pf Γ (Graph.tag y z) 24)
    (sl : Pf Γ (.mem i β) 24) {v r : Fin n}
    (c' : Pf Γ (checkAt v x) 24) (t' : Pf Γ (Graph.tag v r) 24)
    (b' : Pf Γ (bounded r i) 24) : Pf Γ (inLevelF z β) (2^244) := by
  have e := CheckUnique.useClaim (a:=x) (y:=y) (z:=v) (a.agree x) (pad ch (by decide)) (pad c' (by decide))
  have g := Graph.tagAgreement a.nums (Graph.moveTag a.nums.eq e t) t'
  have h := fromLower l.ground l.ordinal l.existsLevel (lowerOfBound sl b')
  exact pad ((CheckRank.move (x:=z) a.nums.eq h).inlineProof g) (by decide)

end NameBound

def omegaRules := CollectBounds.rules (k:=0) NameBound.R (by decide) NameBound.size
/-! # A check selected by the bound has the original tag -/

namespace NameBound

private theorem retag (a : Family.Laws Γ) (l : Rank.Layer Γ β)
    (ch : Pf Γ (checkAt y x) 24) (t : Pf Γ (Graph.tag y z) 24)
    (sl : Pf Γ (.mem i β) 24) {v : Fin n}
    (c' : Pf Γ (checkAt v x) 24) (h : Hit Γ (tags v i) 24) :
    Pf Γ (inLevelF z β) (2^244+48) := by
  let P := andF (Graph.tag v.succ 0) (bounded 0 i.succ)
  have e := added P Γ
  have u := carry e t
  rw [Graph.tagMap] at u
  unfold tags at h
  refine h.elim (e:=2^244) ?_ (small (dep_in ..))
  rw [renIn]
  exact done (transfer (a.map e) (l.map e) (carryCheck e ch) u (carry e sl)
    (carryCheck e c') h.opened.left.pf h.opened.right.pf)

private theorem recover (a : Family.Laws Γ) (l : Rank.Layer Γ β)
    (ch : Pf Γ (checkAt y x) 24) (t : Pf Γ (Graph.tag y z) 24)
    (sl : Pf Γ (.mem i β) 24) (h : Hit Γ (test x i) 24) :
    Pf Γ (inLevelF z β) (2^244+96) := by
  let P := andF (checkAt 0 x.succ) (tags 0 i.succ)
  have e := added P Γ
  have u := carry e t
  rw [Graph.tagMap] at u
  unfold test at h
  refine h.elim (e:=2^244+48) ?_ (small (dep_in ..))
  rw [renIn]
  exact done (retag (a.map e) (l.map e) (carryCheck e ch) u (carry e sl)
    h.opened.left.pf h.opened.right)

theorem realign (a : Family.Laws Γ) (l : Rank.Layer Γ β)
    (ch : Pf Γ (checkAt y x) 24) (t : Pf Γ (Graph.tag y z) 24)
    {σ : Fin 0 → Fin n} (b : Pf Γ (below (k:=0) R σ β x) (2^231)) :
    Pf Γ (inLevelF z β) (2^244+144) := by
  let P := andF (.mem 0 β.succ) (test x.succ 0)
  have e := added P Γ
  have u := carry e t
  rw [Graph.tagMap] at u
  have h := Hit.mk b ((CollectBounds.belowSize size σ β x).trans (by decide))
  rw [CollectBounds.below, atTest] at h
  refine h.elim (e:=2^244+96) ?_ (small (dep_in ..))
  rw [renIn]
  exact done (recover (a.map e) (l.map e) (carryCheck e ch) u h.opened.left.pf h.opened.right)

end NameBound
/-! # The check of the entire set of numbers lies below the target cutoff

The tags chosen in the family are in the lower level individually.
For each tag we can recover its ground number by opening the two
filters. The common bound on solutions of the two-place test then
puts every such tag in a single intermediate level. -/

namespace NameBound
variable {σ : Fin 0 → Fin n}

private theorem applyBound (a : Family.Laws Γ) (l : Rank.Layer Γ β)
    (layer : Rank.Layer Γ W) (col : Collected Γ R σ W κ β)
    (ch : Pf Γ (checkAt y x) 24) (t : Pf Γ (Graph.tag y z) 24)
    (m : Pf Γ (.mem x W) 24) (r : Pf Γ (.mem i κ) 24)
    (b : Pf Γ (bounded z i) 24) : Pf Γ (inLevelF z β) (2^244+144) := by
  have u := put ch t b
  have h := Force.addContext Γ (test x i)
  have v := layer.contains m
  have selected := col h x i (pad (Order.extra _ v) (by decide)) (Order.extra _ r)
    (by rw [atTest]; exact get List.mem_cons_self)
  exact realign a l ch t (pad (selected.inlineProof u) (by decide))

private theorem byCheck (a : Family.Laws Γ) (l : Rank.Layer Γ β)
    (layer : Rank.Layer Γ W) (col : Collected Γ R σ W κ β)
    (top : CheckRank.Frame Γ κ L) (m : Pf Γ (.mem z L) 51)
    (ch : Pf Γ (checkAt y x) 24) (t : Pf Γ (Graph.tag y z) 24)
    (u : Pf Γ (.mem x W) 24) : Pf Γ (inLevelF z β) (2^244+192) := by
  have b := (top.values.character z).left.ap m
  unfold lowerBound at b
  let e := added (andF (.mem 0 κ.succ) (bounded z.succ 0)) Γ
  have g := carry e t
  rw [Graph.tagMap] at g
  refine b.elim (e:=2^244+144) ?_ (small (dep_in ..))
  rw [renIn]
  exact done (applyBound (a.map e) (l.map e) (layer.map e) (col.map e)
    (carryCheck e ch) g (carry e u) b.opened.left.pf b.opened.right.pf)

private theorem byValue (a : Family.Laws Γ) (l : Rank.Layer Γ β)
    (layer : Rank.Layer Γ W) (col : Collected Γ R σ W κ β)
    (top : CheckRank.Frame Γ κ L) (m : Pf Γ (.mem z L) 51)
    (v : Pf Γ (describe .values L W W S) 0)
    (u : Pf Γ (.mem y S) 24) (t : Pf Γ (Graph.tag y z) 24) :
    Pf Γ (inLevelF z β) (2^244+240) := by
  let P := andF (.mem 0 W.succ) (checkAt y.succ 0)
  have b : Hit Γ (ex P) 51 := ⟨takeTest v u,(valueDepth W y).le.trans (by decide)⟩
  let e := added P Γ
  have g := carry e t
  rw [Graph.tagMap] at g
  refine b.elim (e:=2^244+192) ?_ (small (dep_in ..))
  rw [renIn]
  exact done (byCheck (a.map e) (l.map e) (layer.map e) (col.map e)
    (top.map e) (carry e m) b.opened.right.pf g b.opened.left.pf)

private theorem byTag (a : Family.Laws Γ) (l : Rank.Layer Γ β)
    (layer : Rank.Layer Γ W) (col : Collected Γ R σ W κ β)
    (top : CheckRank.Frame Γ κ L)
    (v : Pf Γ (describe .values L W W S) 0)
    (u : Pf Γ (describe .tags L S S C) 0) (m : Pf Γ (.mem z C) 0) :
    Pf Γ (inLevelF z β) (2^244+288) := by
  let P := andF (.mem 0 S.succ) (Graph.tag 0 z.succ)
  have b : Hit Γ (ex P) 51 := ⟨takeTest u m,(taggedDepth S z).le.trans (by decide)⟩
  let e := added P Γ
  refine b.elim (e:=2^244+240) ?_ (small (dep_in ..))
  rw [renIn]
  exact done (byValue (a.map e) (l.map e) (layer.map e) (col.map e)
    (top.map e) (carry e (takeBound u m)) (carryDescription e v)
    b.opened.left.pf b.opened.right.pf)

theorem bound (a : Family.Laws Γ) (laws : Order.Compose.Joint.Ordinals.Inputs Γ)
    (paid : GroundRules.Ready Γ omegaRules)
    (top : CheckRank.Frame Γ κ L) (lo : Pf Γ (.mem W κ) 24)
    (v : Pf Γ (describe .values L W W S) 0)
    (u : Pf Γ (describe .tags L S S C) 0) : Pf Γ (.mem C L) (2^245) := by
  refine pad (CollectBounds.collect (k:=0) (R:=R) (σ:=Fin.elim0)
    (d:=2^244+512) (by decide) size paid laws a.nums.eq a.pair top lo lo
    (of_decide_eq_true rfl) ?_) (by decide)
  intro m Δ f e β high _ col
  have g := added (.mem 0 (f C).succ) Δ
  have h := comp e g
  have j := top.map h
  have p := byTag (z:=0) (a.map h) (j.below (carry g high)) (j.below (carry h lo))
    (col.map g) j (carryDescription h v) (carryDescription h u) (get List.mem_cons_self)
  have r := (done p).imp.all (small (boundedDepth (f C) β))
  exact pad ((top.map e).into high r) (by decide)

end NameBound
/-! # The name of omega, its check law and its lower-level bound -/
open Prepared.Bearing.HeadSite (expanded)
open Measure.Pinned (targetSite)
open Order.Compose.Joint.Ordinals (headClosed)
open private setupLaws from Hub.CodeSearchProject
open private Prepared.Bearing.HeadSite.Five.ordinalRule from Hub.CodeSiteSeedImage
open Force (checkAt)
variable {α : Fin 19 → Fin n}

set_option maxHeartbeats 320000 in
theorem withOmega (paid : ∀ r ∈ omegaRules, closedAtInput r.sentence ∈ Ω)
    (e : Force.extend α (expanded (target (site Ω))) Γ)
    (u : Universe Γ α U W M) (size : price q + 64 ≤ K)
    (body : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ C, Inside Δ (targetSite (f ∘ α)) (f (α 12)) C (2^245) →
        Pf Δ (checkAt C (f W)) (2^245) → Pf Δ (rename f q) d) :
    Pf Γ q (d+16384) := by
  let Λ := Prepared.Bearing.HeadSite.Five.initial (site Ω)
  have h := comp (Select.headExtension (setupTheory Λ)) e
  have k := (setupLaws Λ).map h
  have s := setupSeparation Λ
  have c := (headClosed (setupTheory Λ)).map e
  have left := Prepared.Bearing.HeadSite.Five.ordinalRule (r:=GroundRules.left) (endowed Ω) (.tail _ List.mem_cons_self)
  have right := Prepared.Bearing.HeadSite.Five.ordinalRule (r:=GroundRules.right) (endowed Ω) (.tail _ (.tail _ List.mem_cons_self))
  have laws : Order.Compose.Joint.Ordinals.Inputs Γ :=
    ⟨u.data.low.ground,c _ (setupExt _),c _ (setupKept left),c _ (setupKept right)⟩
  have reg : GroundRules.Ready Γ omegaRules :=
    fun r i => c _ (setupKept (Prepared.Bearing.HeadSite.Five.keptInitial (Lookup.retained (.tail _ (.tail _ (paid _ i))))))
  refine pad (useFilter (e:=d+128) (s.valuesAt c (α 12) W) size ?_) (by omega)
  intro _ i values
  have sz : price (rename Fin.succ q) + 64 ≤ K := by rw [price,depth_rename]; exact size
  refine pad (useFilter (e:=d+64) (s.graphAt (c.map i) M.succ W.succ (α 12).succ) sz ?_) (by omega)
  intro _ j graph
  have sk : price (rename Fin.succ (rename Fin.succ q)) + 64 ≤ K := by
    rw [price,depth_rename]; exact sz
  refine pad (useFilter (e:=d) (s.tagsAt (c.map (comp i j)) (α 12).succ.succ 1) sk ?_) (by omega)
  intro _ l tags
  rw [Line.rename_comp,Line.rename_comp]
  have m := comp (comp i j) l
  have A := u.data.map m
  have K' := k.map m
  have v := carryDescription (comp j l) values
  have tab := carryDescription l graph
  have cov := Family.coverage K' A.low A.nums s (c.map m)
  have bound : FamilyGraph.PairBound _ M.succ.succ.succ W.succ.succ.succ (α 12).succ.succ.succ :=
    CheckRank.atFamily A
  have good := FamilyGraph.build K'.nums.eq K'.pair bound tab (pad A.nums (by decide)) cov
  have ck := Family.check K' A.low A.nums cov v tags good bound tab
  have live := Family.live K' A cov v tags
  have low := NameBound.bound K' (laws.map m) (reg.map m) A.low A.small v tags
  exact body m 0 ⟨low,pad live (by decide)⟩ (pad ck (by decide))
end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing
end

/-! # The checked family forces only numerical members

Below a putative counterexample decide the member by an actual check.
Its ground index supplies numericity, and forced equality transfers it
to the original name in the very same condition. -/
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

open Force
open Atoms.EqLogic (memAt eqAt)
attribute [local irreducible] Force.tr Force.checkAt
variable {C a : Fin n}
namespace FamilyName

private theorem decoded (r : FamilyRules Γ w C W) : Decoder Γ w C := by
  intro m Δ f i t y v act
  have u := r.map i
  exact openLabel u.checks.live u.nums
    (pad (Graph.decode u.ground.eq (pad u.check (by decide)) act) (by decide))

private theorem numberSmall : depth (number (0 : Fin 1)) ≤ 1000 := by decide +kernel

private theorem nameNumber (k : Numericity.Facts Γ w) (v : Pf Γ (Force.valid w p) T)
    (na : Pf Γ (number a) T) (ch : Pf Γ (checkAt y a) T) (ly : Pf Γ (named w y) T) :
    Pf Γ (Decide.numeric w p y) (2^250+100) := by
  let D := Force.valid w p :: Γ
  have r : Numericity.Facts D w := k.map (addContext Γ _)
  have u := Numericity.run (p:=p) r.data r.closed r.cases (get List.mem_cons_self) r.law
  have s := Numericity.claimDepth (w.map Fin.succ) p.succ 0
  have h := (u.allE a).enlarge (max_le le_rfl (Numericity.room (by rw [depth]; omega))) le_rfl
  rw [Numericity.renClaim] at h
  change Pf D (Numericity.claim w p a) (2^250+17+2) at h
  have b := Numericity.atDepth (w.map Fin.succ) p.succ a.succ 0
  have i := ((ap h (Order.extra _ na)).allE y).enlarge
    (max_le le_rfl (Numericity.room (by rw [depth]; omega))) le_rfl
  rw [Numericity.renAt] at i
  have z := ap (ap i (Order.extra _ ch)) (Order.extra _ ly)
  change Pf D (Decide.numeric w p y) _ at z
  apply (v.cut z).enlarge _ (by decide)
  have a := numericDepth w p y
  simp only [price,depth,Force.valid,K]; omega

private theorem moveNumber (k : Numericity.Facts Γ w) (v : Pf Γ (Force.valid w p) T)
    (lx : Pf Γ (named w x) T) (ly : Pf Γ (named w y) T) (e : Pf Γ (eqAt w p x y) T)
    (u : Pf Γ (Decide.numeric w p y) (2^250+100)) :
    Pf Γ (Decide.numeric w p x) (2^250+101) := by
  have h := pad v (Nat.le_add_right T 64)
  have eqs : Congruence Γ w := k.data.congruence
  have a := Congruence.relate (σ:=fun _ : Fin 1 => x) (τ:=fun _ => y) eqs h
    (fun _ => pad lx (by decide)) (fun _ => pad ly (by decide)) (fun _ => pad e (by decide))
  have t := a.flip.transfer k.data.order eqs le_rfl h (numberSmall.trans (by decide))
  exact pad (ap t u) (by have := numberSmall; omega)

theorem fromFamily (k : Numericity.Facts Γ w) (r : FamilyRules Γ w C W)
    (v : Pf Γ (Force.valid w p) 512) (lx : Pf Γ (named w x) 512) (h : Pf Γ (memAt w p x C) 512) :
    Pf Γ (Decide.numeric w p x) (2^250+90000) := by
  refine pad (smallStable (σ:=fun _ : Fin 1 => x) (d:=2^250+1024) k.data.order v numberSmall ?_)
    (by decide)
  refine pad (belowI (a:=N (number 0)) (b:=.bot) (d:=2^250+500)
    (by simp only [depth]; have := numberSmall; unfold B; omega) ?_) (by decide)
  intro m Δ f i q vq l no
  have s := k.map i
  have u := down (a:=.mem 0 1) (σ:=two (f x) (f C)) s.data.order (by decide)
    (pad (carryValid i v) (by decide)) (pad vq (by decide)) (pad l (by decide))
    (Foundation.carryMem i h)
  have pick := Decide.fromMember s.data.order (decoded (r.map i)) vq (pad u (by decide))
  unfold tr
  refine pad (openDecision (goal:=.bot) (d:=2^250+110) (of_decide_eq_true rfl) pick ?_) (by decide)
  intro l' Θ g j a y t vt edge na ck ly eq
  have F := s.map j
  have z := nameNumber F vt na ck ly
  have t' := moveNumber F vt (pad (carry (comp i j) lx) (by decide)) ly eq z
  have sm : depth (N (number (0 : Fin 1))) ≤ B+4 := by
    simp only [depth]; have := numberSmall; unfold B; omega
  have bad := Force.mp sm (carryTr j no) (pad vt (by decide)) (pad edge (by decide)) t'
  unfold tr at bad
  exact pad bad (by decide)

open private LaverWA0.VonNeumannArithmetic.inductiveSet from Q5Bounds.Theory.VonNeumannArithmetic
open private Line.omegaF from Hub.ClassCost
open private Force.trRename from Hub.CodeSiteTagRank
open private Line.rename_number from Hub.ClassCost
open Measure.Pinned (targetSite)
open Prepared.Bearing.HeadSite (expanded)
variable {α : Fin 19 → Fin n}

open private atomicAt from Hub.CodeSiteBuildRows

def allMembers : HF.Formula 2 := .all (Superhuge.both (.mem 0 1) (number 0))
def spec : HF.Formula 2 := andF (.mem 0 1) (andF ind allMembers)

private theorem numAt (σ : Fin 3 → Fin n) (w : Site n) (p : Fin n) :
    tr w p σ (number 0) = Decide.numeric w p (σ 0) := by
  have e := Force.trRename (σ:=σ) (w:=w) (p:=p)
    (fun _ : Fin 1 => (0 : Fin 3)) (number 0)
  rw [Line.rename_number] at e
  exact e

private theorem members (k : Numericity.Facts Γ w) (r : FamilyRules Γ w C W)
    (live : Pf Γ (named w C) (2^245)) (v : Pf Γ (Force.valid w p) 512)
    (U : Fin n) : Pf Γ (tr w p (env C U) allMembers) (2^250+120000) := by
  have family : InductiveAt Γ w C := forceInd successorLaw r.checks.data r.zero r.step
  unfold allMembers
  refine pad (Decide.forallI (d:=2^250+110000) (by decide +kernel) ?_) (by decide)
  intro m Δ f i x l
  have L : Force.Laws Δ (w.map f) := (k.map i).data.order
  unfold Superhuge.both
  refine pad (Decide.both (d:=2^250+91000) L (carryValid i v)
    (by decide +kernel) (by decide +kernel) ?_ ?_) (by decide)
  · refine pad (belowI (d:=2^250+90000) (by decide +kernel) ?_) (by decide)
    intro j Θ g a q vq _ h
    rw [numAt]
    rw [atomicAt] at h
    exact fromFamily (k.map (comp i a)) (r.map (comp i a)) vq (carry a l) h
  · refine pad (belowI (d:=2^247+16) (by decide +kernel) ?_) (by decide)
    intro j Θ g a q vq _ h
    rw [numAt] at h
    rw [atomicAt]
    exact atFamily (k.map (comp i a)).data.order vq h
      (pad (carry (comp i a) live) (by decide)) (family (comp i a) q (g x) vq)

private theorem issue (e : Force.extend α (expanded (target (site Ω))) Γ)
    (u : Universe Γ α U W M)
    (r : FamilyRules Γ (targetSite α) C W)
    (k : Numericity.Facts Γ (targetSite α))
    (live : Inside Γ (targetSite α) (α 12) C (2^245))
    (p : Fin n) (v : Pf Γ (Force.valid (targetSite α) p) 512) :
    Pf Γ (tr (targetSite α) p (env C U) spec) (2^250+150000) := by
  have all := members k r live.live v U
  have indProof := forceInd successorLaw r.checks.data r.zero r.step (sameContext Γ) p U v
  have mid := Decide.both (d:=2^250+120000) (a:=ind) (b:=allMembers) (σ:=env C U) k.data.order v
    (by decide +kernel) (by decide +kernel) (pad indProof (by decide)) all
  unfold spec
  refine pad (Decide.both (d:=2^250+135000) k.data.order v
    (by decide +kernel) (by decide +kernel) ?_ (pad mid (by decide))) (by decide)
  rw [atomicAt]
  exact pad (u.force e live v) (by decide)

theorem conclude (e : Force.extend α (expanded (target (site Ω))) Γ)
    (u : Universe Γ α U W M)
    (live : Inside Γ (targetSite α) (α 12) C (2^245))
    (ck : Pf Γ (checkAt C W) (2^245)) :
    Pf Γ (tr (targetSite α) (α 13) (fun _ => U) Line.omegaF) (2^250+2^249) := by
  let Ξ := full (Joint.augment (baseList (site Ω)))
  let Λ := withCollection (Operation.base Ξ)
  have j := Force.addContext Γ (checkAt C W)
  have b := comp e j
  have h := comp (Select.headExtension (setupTheory Λ)) b
  have r₀ := setupChecks (collectionInputs (Operation.base Ξ)) (setupFamily Λ)
  have r : FamilyRules (checkAt C W :: Γ) (targetSite α) C W :=
    ⟨(setupGround Λ).map h,r₀.map h,Order.extra _ u.data.nums,get List.mem_cons_self⟩
  have k : Numericity.Facts (checkAt C W :: Γ) (targetSite α) := (setupNumbers r₀).map h
  change Pf Γ (tr _ _ _ (ex spec)) _
  refine pad (Deriv.inlineProof (v:=checkAt C W) (d:=2^250+160000) ?_ ck) (by decide)
  refine pad (belowI (a:=.all (N spec)) (b:=.bot) (d:=2^250+151000)
    (by decide +kernel) ?_) (by decide)
  intro m Δ f i t vt _ no
  have L : Force.Laws Δ ((targetSite α).map f) := (k.map i).data.order
  have l := live.map (comp j i)
  have y := issue (Ω:=Ω) (comp b i) ((u.map j).map i) (r.map i) (k.map i) l t vt
  have test := Force.allE (x:=f C) (u:=N spec) (by decide +kernel) no l.live
  have bad := Force.mp (a:=spec) (b:=.bot) (e:=2^250+150000) (by decide +kernel)
    test (pad vt (by decide)) (pad (Force.self L (pad vt (by decide))) (by decide)) y
  unfold tr at bad ⊢
  exact pad bad (by decide)

end FamilyName

open private Line.omegaF from Hub.ClassCost
open Measure.Pinned (targetSite)

theorem omega (paid : ∀ r ∈ omegaRules, closedAtInput r.sentence ∈ Ω) :
    Component Ω Line.omegaF := by
  intro n Γ α e U W M u
  have s := lowTr (a:=Line.omegaF) (targetSite α) (α 13) (fun _ => U) (by decide +kernel)
  refine pad (withOmega (d:=2^250+2^249) paid e u (by unfold price K; omega) ?_) (by decide)
  intro m Δ f i C l ck
  rw [tr, Line.Ground.renameTranslate]
  have b := FamilyName.conclude (comp e i) (u.map i) l ck
  unfold tr at b
  exact b

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteRankOmegaRules

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteSteps
section





/-! # Using the same rank at all three internal verification stages

The bare region and the rank properties are bundled before the table
construction. The decoder of theory leaves and the root comparison see
the resulting *same* table history. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup
open Q5Bounds.Q5.Lower
open LaverWA0
open CodeInduction
open Force
open GraphKit (depth)
open Prepared.Bearing
open Prepared.Tag (rankF rankDepth)
variable {Ω Λ : List (HF.Formula 1)} {Δ : List (HF.Formula 0)}

def decoderAt (Λ : List (HF.Formula 1)) := decoderExtras ++ (rankLaw rankF :: Λ)

/-- Closed auxiliary laws for the two forms of theory axiom can be
chosen independently of the formula whose truth is being tested. -/
theorem Work.atChosenRank (rank : atRank Ω rankF)
    (sz : ∀ u ∈ Λ, depth u ≤ 2^246)
    (sup : ∀ u ∈ Λ, Pf (Prepared.localAt (target (site Ω)) HeadSite.R)
      (tr Prepared.location 0 Prepared.checkSlots u) floorHeight)
    (paid : ∀ p ∈ Δ, closedAtInput p ∈ decoderAt Λ)
    (scheme : Prepared.Tag.SchemeRead rankF (adjoinF :: Δ))
    (run : Prepared.Comparison.Root.Read (decoderAt Λ) rankF) :
    Work Ω (rankLaw rankF :: Λ) rankF := by
  have inc : ∀ u ∈ Prepared.Parse.extras, u ∈ decoderAt Λ :=
    fun _ i => List.mem_append_left _ (.tail _ i)
  have sm := rankDepth.trans (show 1024 ≤ 2^245 by decide)
  have use : ∀ u ∈ adjoinF :: Δ, closedAtInput u ∈ decoderAt Λ := by
    intro u i
    rcases List.mem_cons.mp i with rfl | i
    · exact List.mem_append_left _ List.mem_cons_self
    exact paid _ i
  exact Work.fromRank sm rank sz sup
    (Prepared.Tag.theory inc use sm Prepared.Tag.atRank List.mem_cons_self scheme)
    (Prepared.Comparison.comparison inc sm (Prepared.Comparison.Root.toRead inc run))

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteSteps

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteRegisters
section



/-! # Charge the schema tables to ground Separation
The list of five-slot predicates fixes both the ground instances and
the closed formulas available in the final decoder. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup
open Q5Bounds.Q5.Lower
open LaverWA0
open CodeInduction
open Force
open GraphKit (depth)
open Prepared.Bearing
open Prepared.Tag (rankF rankDepth)
variable {Ω Λ : List (HF.Formula 1)} {Δ : List (HF.Formula 0)}

open Row.Rejection.Probe.Logic.Finite (multipleTest productTest multipleDepthSmall productDepth)
open Prepared.Tag.Scheme (code codeSize)

def schemaTables : List (HF.Formula 5) := [code,multipleTest,productTest]

theorem schemaSizes : ∀ p ∈ schemaTables, depth p ≤ 210 := by
  intro p hp
  simp only [schemaTables,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact codeSize
  · exact multipleDepthSmall
  · exact productDepth

def closes (ps : List (HF.Formula 5)) := ps.map RawSeparate.sepF
def localTables (ps : List (HF.Formula 5)) := (closes ps).map closedAtInput
variable {ps : List (HF.Formula 5)}

theorem closesPaid : ∀ p ∈ closes ps, closedAtInput p ∈ decoderAt (localTables ps) :=
  fun _ h => List.mem_append_right _ (.tail _ (List.mem_map_of_mem h))

theorem localSizes (small : ∀ p ∈ ps, depth p ≤ 9000) :
    ∀ u ∈ localTables ps, depth u ≤ 2^246 := by
  intro u i
  obtain ⟨p,j,rfl⟩ := List.mem_map.mp i
  obtain ⟨v,k,rfl⟩ := List.mem_map.mp j
  have a := Mono.Extra.depthSeparation v
  rw [Order.closed,GraphKit.depth_rename] at a
  rw [closedAtInput,GraphKit.depth_rename,a]
  have := small _ k
  omega

theorem localSupply (small : ∀ p ∈ ps, depth p ≤ 9000) (Ω : List (HF.Formula 1)) :
    ∀ u ∈ localTables ps, Pf
      (Prepared.localAt (target (site (Mono.Extra.install ps Ω))) HeadSite.R)
      (tr Prepared.location 0 Prepared.checkSlots u) floorHeight := by
  intro u i
  obtain ⟨p,j,rfl⟩ := List.mem_map.mp i
  obtain ⟨v,k,rfl⟩ := List.mem_map.mp j
  let A := Mono.Extra.install ps Ω
  have o : Orders (Joint.augment (baseList (site A))) := seedOrders [] (endowed A)
  have mem : closedAtInput (Filter.law v) ∈ site A :=
    retained (.tail _ (.tail _ (Mono.Extra.contains ps Ω v k)))
  exact pad (o.separateLocal (P:=v) (small _ k)
    (.tail _ (.tail _ (.tail _ (.tail _ (List.mem_append_right _ mem)))))
    HeadSite.small) (by decide)

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteRegisters

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSitePositiveDomain
section



/-! # Moving the inductive set in the book through the domain guard

Every element of the selected omega belongs to the region. The witnesses
for zero and successor therefore remain usable when all quantifiers in
inductiveness are restricted to that region.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename)
open GraphKit (depth depth_ex depth_and depth_rename)
open Strong (Pf pad get carry extra ap fit)
open HistoryAgreement.Graph (Ground)
open private LaverWA0.VonNeumannArithmetic.inductiveSet
  from Q5Bounds.Theory.VonNeumannArithmetic
open private Line.rename_number Line.rename_and Line.rename_ex
  from Hub.ClassCost
variable {n d : Nat} {Γ : List (HF.Formula n)} {U w x : Fin n}

def inside (U : Fin n) (p : HF.Formula (n+1)) : HF.Formula n :=
  .all (.imp (.mem 0 U.succ) p)

def someIn (U : Fin n) (p : HF.Formula (n+1)) : HF.Formula n :=
  (inside U (p.imp .bot)).imp .bot

abbrev entryDomain (w : Fin n) := Row.Input.domain w

private theorem element (G : Ground Γ U) (dom : Pf Γ (entryDomain w) 24)
    (mem : Pf Γ (.mem x w) 24) : Pf Γ (.mem x U) 513 := by
  have h : Pf Γ (Superhuge.both (.mem x w) (number x)) 26 :=
    (dom.allE x).enlarge (of_decide_eq_true rfl) le_rfl
  exact Row.Rejection.Term.inRegion G (pad (ap (h.left (of_decide_eq_true rfl)) mem) (by decide))

private theorem guarded {p : HF.Formula (n+1)} (U : Fin n)
    (sm : depth p ≤ 500) (h : Pf Γ (.all p) 24) : Pf Γ (inside U p) 40 := by
  have y : Pf (Γ.map (rename Fin.succ)) p 26 :=
    h.fresh.enlarge (max_le le_rfl (fit (by rw [depth]; omega))) le_rfl
  apply (extra (.mem 0 U.succ) y).impI.allI.enlarge _ (by decide)
  simp only [price,depth,Strong.K]
  omega

private theorem someStep {v : HF.Formula (n+2)} (G : Ground Γ U)
    (dom : Pf Γ (entryDomain w) 24) (small : depth v ≤ 500)
    (premise : Pf Γ (ex (andF (.all v) (.mem 0 w.succ))) 60) :
    Pf Γ (someIn U (andF (inside U.succ v) (.mem 0 w.succ))) 800 := by
  let P := andF (.all v) (.mem 0 w.succ)
  let Q := andF (inside U.succ v) (.mem 0 w.succ)
  let Δ := P :: Γ.map (rename Fin.succ)
  have a : Pf Δ P 0 := get List.mem_cons_self
  have rp : price P ≤ Strong.K := by
    simp only [P,price,depth_and,depth,Strong.K]
    omega
  have rq : price Q ≤ Strong.K := by
    simp only [Q,inside,price,depth_and,depth,Strong.K]
    omega
  have dom' : Pf Δ (entryDomain w.succ) 24 := Strong.raise P dom
  have l := element (G.map (Strong.bind Γ P)) dom' (a.right rp)
  have b : Pf Δ Q 64 := (guarded U.succ small (a.left rp)).andI (a.right rp) rq
  let R := inside U (Q.imp .bot)
  have u : Pf (rename Fin.succ R :: Δ) ((HF.Formula.mem 0 U.succ).imp (Q.imp .bot)) 2 := by
    have t : Pf [R] R 0 := get List.mem_cons_self
    apply (t.fresh.enlarge (max_le le_rfl (show price R ≤ Strong.K by
      simp only [R,Q,inside,price,depth_and,depth,Strong.K]
      omega)) le_rfl).weaken
    intro q h
    obtain rfl := List.mem_singleton.mp h
    exact List.mem_cons_self
  have y : Pf Δ (rename Fin.succ (R.imp .bot)) 518 := by
    apply (ap (ap u (extra _ l)) (extra _ b)).impI.enlarge _ (by decide)
    simp only [R,price,Strong.K,depth,depth_rename,Q,inside,depth_and]
    omega
  apply pad (premise.exE (q:=R.imp .bot) (p:=P) y ?_ ?_) (by decide)
  · simp only [price,Strong.K,P,depth_ex,depth_and,depth]
    omega
  · simp only [price,Strong.K,R,Q,inside,depth_and,depth]
    omega

def firstIn (U w : Fin n) := someIn U (andF (inside U.succ
  ((HF.Formula.mem 0 (1 : Fin (n+2))).imp .bot)) (.mem 0 w.succ))

def stepIn (U w x : Fin n) := someIn U (andF (inside U.succ
  (Superhuge.both (.mem 0 1) (orF (.mem 0 x.succ.succ) (.eq 0 x.succ.succ)))) (.mem 0 w.succ))

def inductIn (U w : Fin n) := andF (firstIn U w)
  (inside U ((HF.Formula.mem 0 w.succ).imp (stepIn U.succ w.succ 0)))

theorem insideOmega (G : Ground Γ U) (ind : Pf Γ (LaverWA0.VonNeumannArithmetic.inductiveSet w) 24)
    (dom : Pf Γ (entryDomain w) 24) : Pf Γ (inductIn U w) 1024 := by
  have h := ind.left (of_decide_eq_true rfl)
  have fst : Pf Γ (firstIn U w) 800 :=
    someStep G dom (of_decide_eq_true rfl) (pad h (by decide))
  have s := ind.right (of_decide_eq_true rfl)
  let M := HF.Formula.mem 0 w.succ
  let N := HF.Formula.mem 0 U.succ
  let Δ := M :: N :: Γ.map (rename Fin.succ)
  have a := Force.comp (Strong.bind Γ N) (Force.addContext _ M)
  have D : Pf Δ (entryDomain w.succ) 24 := carry a dom
  have q : Pf Δ (ex (andF (successor 1 0) (.mem 0 w.succ.succ))) 60 :=
    pad (ap (extra M (extra N (s.fresh.enlarge (show _ ≤ Strong.K from of_decide_eq_true rfl) le_rfl)))
      (get (d:=0) List.mem_cons_self)) (by decide)
  have t : Pf Δ (stepIn U.succ w.succ 0) 800 :=
    someStep (G.map a) D (of_decide_eq_true rfl) q
  have next : Pf Γ (inside U (M.imp (stepIn U.succ w.succ 0))) 810 :=
    t.impI.impI.allI.enlarge (of_decide_eq_true rfl) (by decide)
  exact pad (fst.andI next (of_decide_eq_true rfl)) (by decide)
end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSitePositiveDomain

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSitePositiveNumber
section




/-! # From the interpreted numerical guard to the ambient numbers

The universal definition of a number in the rank is tested at the one
inductive set supplied by the rank's region law. Membership in that set
has the ambient number predicate as its defining property.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename)
open GraphKit (depth depth_ex depth_and depth_rename)
open Strong (Pf pad get carry extra ap fit)
open Q5Bounds.Choice.Relativize (rel)
open HistoryAgreement.Graph (Ground)
open private LaverWA0.VonNeumannArithmetic.inductiveSet
  from Q5Bounds.Theory.VonNeumannArithmetic
open private Line.rename_number Line.rename_and Line.rename_ex
  from Hub.ClassCost
variable {n d : Nat} {Γ : List (HF.Formula n)} {U w x : Fin n}

open private Line.omegaF from Hub.ClassCost
open private Q5Bounds.Q5.Lower.MatrixEval.RejectRoot.first
  Q5Bounds.Q5.Lower.MatrixEval.RejectRoot.domain
  from Hub.RejectPath

theorem guardCode : guard = Tag.code (number (0 : Fin 1)) := by
  unfold guard Q5Bounds.Q5.Lower.MatrixEval.RejectRoot.domain
  rw [Tag.tupleCode]
  · change Tag.code (rename (fun _ => (0 : Fin 1)) (number (0 : Fin 1))) = _
    rw [Line.rename_number]
  · intro i
    exact Fin.cases ⟨.here,rfl,rfl⟩ (fun j => j.elim0) i

theorem guardDepth (U w : Fin n) :
    depth (rel (number (0 : Fin 1)) U (fun _ => w)) ≤ 1024 := by
  rw [Tag.depthRel _ _ _ (0 : Fin 1) (fun _ => 0)]
  decide +kernel

theorem guardLiteral : Tag.literal (Tag.code (number (0 : Fin 1))) = true := by
  decide +kernel

theorem omegaExists (G : Ground Γ U) :
    Pf Γ (ex (andF (.mem 0 U.succ) (andF (LaverWA0.VonNeumannArithmetic.inductiveSet 0)
      (entryDomain 0)))) 192 := by
  have h := G.site.region
  have sz : depth (rename (fun _ => U) Line.regionF) ≤ 950 := by
    rw [depth_rename];decide +kernel
  rw [Line.regionF,Line.rename_and,Line.rename_and,Line.rename_and] at h sz
  have r := h.right (fit (by omega))
  rw [depth_and] at sz
  have t := r.right (fit (by omega))
  rw [depth_and] at sz
  have m := t.right (fit (by omega))
  rw [Line.omegaF,Line.rename_ex,Line.rename_and,Line.rename_and] at m
  exact m

theorem omegaUse (G : Ground Γ U) {ω : Fin n}
    (insideInd : Pf Γ ((inductIn U ω).imp (.mem w ω)) 26)
    (ind : Pf Γ (LaverWA0.VonNeumannArithmetic.inductiveSet ω) 24)
    (dom : Pf Γ (entryDomain ω) 24) : Pf Γ (number w) 1100 := by
  have t := insideOmega G ind dom
  have f : Pf Γ (Superhuge.both (.mem w ω) (number w)) 26 :=
    (dom.allE w).enlarge (of_decide_eq_true rfl) le_rfl
  exact pad (ap (f.left (of_decide_eq_true rfl)) (ap insideInd t)) (by decide)

end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSitePositiveNumber

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSitePositiveGuardForm
section


/-! # Using the region's actual omega for the translated number test -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename)
open GraphKit (depth depth_ex depth_and depth_rename)
open Strong (Pf pad get carry extra ap fit)
open Q5Bounds.Choice.Relativize (rel)
open HistoryAgreement.Graph (Ground)
open private LaverWA0.VonNeumannArithmetic.inductiveSet
  from Q5Bounds.Theory.VonNeumannArithmetic
open private Line.rename_number Line.rename_and Line.rename_ex
  from Hub.ClassCost
variable {n d : Nat} {Γ : List (HF.Formula n)} {U w x : Fin n}

private theorem viaSet {p q : HF.Formula (n+1)}
    (m : Pf Γ (ex (andF (.mem 0 U.succ) p)) 192)
    (g : Pf Γ (inside U (q.imp (.mem w.succ 0))) 0)
    (h : depth p ≤ 500) (l : depth q ≤ 500)
    (go : ∀ {Δ : List (HF.Formula (n+1))}, Force.extend Fin.succ Γ Δ →
      Pf Δ (q.imp (.mem w.succ 0)) 26 → Pf Δ p 0 → Pf Δ (number w.succ) 1100) :
    Pf Γ (number w) 1800 := by
  let R := andF (.mem 0 U.succ) p
  let Δ := R :: Γ.map (rename Fin.succ)
  have r : price R ≤ Strong.K := fit (by simp only [R,depth_and,depth];omega)
  have a : Pf Δ R 0 := get List.mem_cons_self
  have e := Force.comp (Strong.bind Γ R) (Force.addContext Δ p)
  have f : Pf (Γ.map (rename Fin.succ)) ((HF.Formula.mem 0 U.succ).imp (q.imp (.mem w.succ 0))) 2 :=
    g.fresh.enlarge (max_le le_rfl (fit (by simp only [depth]; omega))) le_rfl
  have j := ap (extra R f) (a.left r)
  have b := go e (extra p (pad j (by decide))) (get List.mem_cons_self)
  have y : Pf Δ (rename Fin.succ (number w)) 1124 := by
    rw [Line.rename_number]
    exact b.inlineProof (a.right r)
  exact pad (m.exE (q:=number w) y (Strong.room (by simp only [depth_ex,depth_and,depth];omega))
    (Strong.room (by rw [DecoderLookup.numberDepth];decide))) (by decide)

theorem numberFromInside (G : Ground Γ U)
    (guarded : Pf Γ (inside U ((inductIn U.succ 0).imp (.mem w.succ 0))) 0) :
    Pf Γ (number w) 1800 := by
  refine viaSet (omegaExists G) guarded (of_decide_eq_true rfl) (of_decide_eq_true rfl) ?_
  intro Δ j h b
  have sz : price (andF (LaverWA0.VonNeumannArithmetic.inductiveSet (0 : Fin (n+1)))
      (entryDomain 0)) ≤ Strong.K := of_decide_eq_true rfl
  exact omegaUse (w:=w.succ) (ω:=0) (G.map j) h (b.left sz) (b.right sz)

open private LaverWA0.VonNeumannArithmetic.neg LaverWA0.VonNeumannArithmetic.iffF
  from Q5Bounds.Theory.VonNeumannArithmetic

private theorem guardForm (U w : Fin n) :
    rel (number (0 : Fin 1)) U (fun _ => w) =
      inside U ((inductIn U.succ 0).imp (.mem w.succ 0)) := by
  simp only [LaverWA0.VonNeumannArithmetic.number,LaverWA0.VonNeumannArithmetic.inductiveSet,empty,successor,andF,
    LaverWA0.VonNeumannArithmetic.iffF,LaverWA0.VonNeumannArithmetic.neg,ex,orF,
    Superhuge.both,inductIn,firstIn,stepIn,inside,someIn,rel,Fin.cases_zero,Fin.cases_succ,
    Function.comp_apply]
  rfl

theorem numberOfGuard (G : Ground Γ U)
    (read : Pf Γ (rel (number (0 : Fin 1)) U (fun _ => w)) 0) :
    Pf Γ (number w) 1800 := by
  rw [guardForm] at read
  exact numberFromInside G read
end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSitePositiveGuardForm

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSitePositiveAnswer
section


/-! # Discharging the numerical witness in the readout

The witness and stack remain in the caller's context when the domain
test is converted to the ambient number assumption.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Source.Forcing.Arithmetic.Test (pairF)
open SetArithmetic (rename three)
open GraphKit (depth depth_and depth_rename)
open Strong (Pf pad get carry extra fit)
open Row.MP.Witness.Reach (Base)
open Row.Rejection.Trail (Stage Fits Small)
open Row.Rejection.Trail (start)
open Row.Rejection.Probe.Calc (Tree)
open MatrixEval (P E)
open MatrixEval.RejectRoot (badRoot)
open MatrixEval.Coding (pair)
open Row.Recognize (rejectAt)
open MatrixEval.RejectPath
variable {n d : Nat} {Γ : List (HF.Formula n)}
    {X w L i m h u b x r : Fin n}

open HistoryAgreement (background)
open Row.MP (sat)
open Row.Rejection.Probe
open Source.Forcing.Arithmetic.Test (numeralF)

open private Line.rename_num from Hub.ClassCost

theorem answer {Ω : List (HF.Formula 1)} {G : HF.Formula 1}
    (good : Guarded Ω G) (run : AnswerAt Ω G) : Read Ω G := by
  intro n Γ ρ x z p u a ν ext B b nb ez tree
  let q := positive (ρ 6)
  let r := q.imp .bot
  let j := Force.addContext Γ r
  have bad : Pf (r :: Γ) .bot (2^244+2^241+2^238+1+2^235) := by
    refine takeGuard (d:=2^244+2^241+2^238+1) (B.map j) (tree.map j) ?_
    intro l Δ g e w τ c uw ordered live lν nc read hc body
    have k := Force.comp j e
    have h := Force.comp ext k
    have num := good (ρ:=g ∘ ρ) (w:=w) (ν:=g ν) (τ:=τ) (b:=g b) (c:=c)
      h (B.book.map k) uw ordered live lν nc read hc
    let Q := number w
    have i := Force.addContext Δ Q
    have t := Force.comp k i
    have zero := DecoderArithmetic.Values.carry t ez
    rw [Line.rename_num] at zero
    have pr := run (ρ:=g ∘ ρ) (x:=g x) (z:=g z) (p:=g p) (u:=g u) (a:=g a) (ν:=g ν)
      (show Force.extend (id ∘ (g ∘ ρ)) _ _ from Force.comp h i) (B.map t) (g b) (Row.MP.numMap t nb) zero (tree.map t) w τ
      (extra Q uw) (extra Q ordered) (extra Q live) (get List.mem_cons_self) (extra Q body)
    have no := carry e (show Pf (r :: Γ) r 0 from get List.mem_cons_self)
    rw [show r = (positive (ρ 6)).imp .bot from rfl,rename,positiveMap] at no
    exact Strong.ap no (pr.inlineProof num)
  have sz := positiveDepth (ρ 6)
  apply bad.impI.classical.enlarge _ (by decide)
  simp only [r,q,price,Strong.K,depth]
  omega
end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSitePositiveAnswer

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSitePositiveGuard
section




/-! # Reducing the prepared comparison to the readout at one number

The interpretation theorem for literal syntax is used on the guard,
with the new witness as its only bound variable. This argument leaves
the syntax of the arithmetic matrix completely unrestricted.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename)
open GraphKit (depth depth_ex depth_and depth_rename)
open Strong (Pf pad get carry extra ap fit)
open Q5Bounds.Choice.Relativize (rel)
open HistoryAgreement.Graph (Ground)
open private LaverWA0.VonNeumannArithmetic.inductiveSet
  from Q5Bounds.Theory.VonNeumannArithmetic
open private Line.rename_number Line.rename_and Line.rename_ex
  from Hub.ClassCost
variable {n d : Nat} {Γ : List (HF.Formula n)} {U w x : Fin n}

open Row.MP (sat satDepth)
open Row.Propositional (law)
open HistoryAgreement (background)
open Search.Reflection.Operation.Forward.Joint (adjoinF)
open private HistoryAgreement.inputsToHistory
  from Hub.CodeRowLogicSpecialDiv
variable {Ω : List (HF.Formula 1)} {G : HF.Formula 1}

theorem guardValid (paid : closedAtInput adjoinF ∈ Ω) : Guarded Ω G := by
  intro n Γ ρ w ν τ b c ext B uw o live lν nc tree hc
  have j := Force.comp (HistoryAgreement.inputsToHistory (background Ω) G) ext
  have F : Tag.Supplied Γ G (ρ ∘ Prepared.slots) [adjoinF] := by
    refine ⟨B,?_⟩
    intro v hv
    obtain rfl := List.mem_singleton.mp hv
    apply DecoderArithmetic.Values.closedMap j
    exact List.mem_append_right _ paid
  have args : Tag.Stack Γ (ρ 0) τ (fun _ : Fin 1 => w) := by
    rw [Tag.Stack]
    exact ⟨ν,lν,uw,o,trivial⟩
  rw [guardCode] at tree
  have sm := guardDepth (ρ 0) w
  have h := Tag.semantic F List.mem_cons_self live args (number (0 : Fin 1)) sm
    guardLiteral nc tree
  let R := rel (number (0 : Fin 1)) (ρ 0) (fun _ => w)
  have r : price (law (sat (ρ 0) (ρ 1) c τ) R) ≤ Strong.K := by
    simp only [price,Strong.K,R,law,depth,depth_and,satDepth]
    omega
  have proof : Pf Γ R (2^237+25) := ap (h.left r) hc
  let e := Force.addContext Γ R
  have ambient := numberOfGuard (w:=w) (B.ground.map e) (get List.mem_cons_self)
  exact pad (ambient.inlineProof proof) (by decide)

theorem comparison (inc : ∀ q ∈ Parse.extras, q ∈ Ω)
    (paid : closedAtInput adjoinF ∈ Ω) (small : depth G ≤ 2^245)
    (run : AnswerAt Ω G) :
    Pf (Prepared.response :: history (background Ω) G) Prepared.positive stageCost :=
  Comparison.comparison inc small (toRead inc (answer (guardValid paid) run))
end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSitePositiveGuard

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteFunded
section































/-! # Registering the graph and support instances at one site

The ground side pays for the two mixed conditions and for both common
bounds, Union, Foundation and the low names of the finite ordinals.
The decoder also pays for term totality and the two schema filters.
The predicate list can be extended for the final arithmetic comparison.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Funded
open Q5Bounds.Q5.Lower
open LaverWA0
open CodeInduction
open Force
open GraphKit (depth)
open Prepared.Bearing.HeadSite
open Prepared.Tag (rankF)
open GroundRules (Rule)
variable {ps : List (HF.Formula 5)}

def rankRegistrations :=
  Listing.Power.rule :: Listing.Power.Recode.rule ::
    Listing.Regularity.registration :: (Listing.Union.rules ++
    (Listing.omegaRules ++ (Five.Mixing.rules ++ Five.Mixing.Collect.rules)))
def registrations :=
  Listing.Transversal.selection.rule :: Listing.Transversal.possible.rule :: rankRegistrations
def headRules := HeadForcing.Normal.rows.rule :: HeadForcing.Dependent.Transition.test.rule ::
  Listing.Transversal.coordinateRule :: Listing.Transversal.firstRule :: Listing.Transversal.descentRule ::
    (Measure.Seed.Support.Pick.Comparison.rules ++
      (Hierarchy.FirstHead.CheckLow.rules ++ Listing.Power.Recode.Common.quotientRules))
def headInputs := GroundRules.install headRules (HeadForcing.checkLaw :: Measure.Seed.Support.Pick.addFilters [])
def further :=
  Listing.Checked.rankRule ::
  Listing.Power.Recode.Common.goodRunRule ::
  Listing.SeedTests.GraphTable.edge.rule ::
  (Listing.Power.Recode.Common.MixedHistory.Projected.allFees ++ Listing.Collection.rules)
def start := GroundRules.install (registrations ++ further) headInputs
def predicates (ps : List (HF.Formula 5)) := schemaTables ++
  (Row.Rejection.Term.test :: Prepared.Tag.Scheme.sepFilter :: Prepared.Tag.Scheme.Coll.H ::
    Prepared.Comparison.Root.member :: ps)
def inputs (ps : List (HF.Formula 5)) := Mono.Extra.install (predicates ps) start
def extra (ps : List (HF.Formula 5)) := closes (predicates ps)
def decoder (ps : List (HF.Formula 5)) := decoderAt (localTables (predicates ps))
def first (ps : List (HF.Formula 5)) := Five.initial (site (inputs ps))

theorem sizes (small : ∀ p ∈ ps, depth p ≤ 9000) :
    ∀ p ∈ predicates ps, depth p ≤ 9000 := by
  intro p h
  rcases List.mem_append.mp h with h | h
  · exact (schemaSizes p h).trans (by decide)
  rcases List.mem_cons.mp h with rfl | h
  · exact Row.Rejection.Term.testSize.le.trans (by decide)
  rcases List.mem_cons.mp h with rfl | h
  · exact Prepared.Tag.Scheme.sepFilterSize.trans (by decide)
  rcases List.mem_cons.mp h with rfl | h
  · exact Prepared.Tag.Scheme.Coll.Hdepth.trans (by decide)
  rcases List.mem_cons.mp h with rfl | h
  · exact of_decide_eq_true rfl
  exact small p h

theorem background (small : ∀ p ∈ ps, depth p ≤ 9000) : Background (inputs ps) :=
  Mono.Extra.background (sizes small)
    (GroundRules.background (registrations ++ further) (GroundRules.background _
      (HeadForcing.installChecks (Measure.Seed.Support.Pick.background (Ω:=[]) (fun _ h => by cases h)))))

theorem checkPaid : HeadForcing.checkLaw ∈ inputs ps :=
  List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ List.mem_cons_self))

private theorem atMeasure {p : HF.Formula 1} (h : p ∈ Measure.Seed.Support.Pick.addFilters []) :
    p ∈ Joint.augment (baseList (site (inputs ps))) := by
  have i : p ∈ inputs ps :=
    List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (.tail _ h)))
  exact .tail _ (.tail _ (.tail _ (.tail _ (List.mem_append_right _
    (Lookup.retained (.tail _ (.tail _ i)))))))

/-- Both selections use the same ground theory as the proof verifier. -/
theorem measureFilters :
    Measure.Seed.Support.Pick.FilterLaws (Joint.augment (baseList (site (inputs ps)))) :=
  ⟨atMeasure (Measure.Seed.Support.Pick.added []).left,
   atMeasure (Measure.Seed.Support.Pick.added []).right⟩

private theorem installedHead {r : Rule} (i : r ∈ headRules) :
    closedAtInput r.sentence ∈ inputs ps :=
  List.mem_append_right _ (List.mem_append_right _
    (GroundRules.installed i (HeadForcing.checkLaw :: Measure.Seed.Support.Pick.addFilters [])))

theorem normalPaid : closedAtInput HeadForcing.Normal.rows.rule.sentence ∈ inputs ps :=
  installedHead List.mem_cons_self

theorem historyPaid :
    closedAtInput HeadForcing.Dependent.Transition.test.rule.sentence ∈ inputs ps :=
  installedHead (.tail _ List.mem_cons_self)

theorem selectorCoordinate :
    closedAtInput Listing.Transversal.coordinateRule.sentence ∈ inputs ps :=
  installedHead (.tail _ (.tail _ List.mem_cons_self))

theorem firstPossible :
    closedAtInput Listing.Transversal.firstRule.sentence ∈ inputs ps :=
  installedHead (.tail _ (.tail _ (.tail _ List.mem_cons_self)))

theorem windowDescent :
    closedAtInput Listing.Transversal.descentRule.sentence ∈ inputs ps :=
  installedHead (.tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self))))

theorem comparisonPaid (r : Rule) (h : r ∈ Measure.Seed.Support.Pick.Comparison.rules) :
    closedAtInput r.sentence ∈ inputs ps :=
  installedHead (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (List.mem_append_left _ h))))))

theorem checkLowPaid (r : Rule) (h : r ∈ Hierarchy.FirstHead.CheckLow.rules) :
    closedAtInput r.sentence ∈ inputs ps :=
  installedHead (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (List.mem_append_right _
    (List.mem_append_left _ h)))))))

theorem quotientPaid (r : Rule) (h : r ∈ Listing.Power.Recode.Common.quotientRules) :
    closedAtInput r.sentence ∈ inputs ps :=
  installedHead (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (List.mem_append_right _
    (List.mem_append_right _ h)))))))

theorem selectorOfWindow (checked : Listing.Transversal.WindowChecks (inputs ps)) :
    Listing.Transversal.Setup (inputs ps) :=
  checked.setup selectorCoordinate

theorem headRulesAt {n} {Γ : List (HF.Formula n)} {α : Fin 19 → Fin n}
    (e : Force.extend α (expanded (target (site (inputs ps)))) Γ) :
    HeadForcing.Checks Γ ∧ GroundRules.Ready Γ [HeadForcing.Normal.rows.rule] ∧
      GroundRules.Ready Γ [HeadForcing.Dependent.Transition.test.rule] :=
  ⟨HeadForcing.atSite e checkPaid, Listing.BoundedName.receipt e normalPaid,
    Listing.BoundedName.receipt e historyPaid⟩

theorem installedAll {r : Rule} (h : r ∈ registrations) :
    closedAtInput r.sentence ∈ inputs ps :=
  List.mem_append_right _ (GroundRules.installed (List.mem_append_left _ h) headInputs)

private theorem additional {r : Rule} (h : r ∈ further) :
    closedAtInput r.sentence ∈ inputs ps :=
  List.mem_append_right _ (GroundRules.installed (List.mem_append_right _ h) headInputs)

theorem rankPaid :
    closedAtInput Listing.Checked.rankRule.sentence ∈ inputs ps :=
  additional List.mem_cons_self

theorem goodRunPaid :
    closedAtInput Listing.Power.Recode.Common.goodRunRule.sentence ∈ inputs ps :=
  additional (.tail _ List.mem_cons_self)

theorem graphEdgePaid :
    closedAtInput Listing.SeedTests.GraphTable.edge.rule.sentence ∈ inputs ps :=
  additional (.tail _ (.tail _ List.mem_cons_self))

theorem projectionPaid (r : Rule)
    (h : r ∈ Listing.Power.Recode.Common.MixedHistory.Projected.allFees) :
    closedAtInput r.sentence ∈ inputs ps :=
  additional (.tail _ (.tail _ (.tail _ (List.mem_append_left _ h))))

theorem collectionPaid (r : Rule) (h : r ∈ Listing.Collection.rules) :
    closedAtInput r.sentence ∈ inputs ps :=
  additional (.tail _ (.tail _ (.tail _ (List.mem_append_right _ h))))

theorem selectorPaid : closedAtInput Listing.Transversal.selection.rule.sentence ∈ inputs ps :=
  installedAll List.mem_cons_self

theorem possiblePaid : closedAtInput Listing.Transversal.possible.rule.sentence ∈ inputs ps :=
  installedAll (.tail _ List.mem_cons_self)

theorem installed {r : Rule} (h : r ∈ rankRegistrations) :
    closedAtInput r.sentence ∈ inputs ps := installedAll (.tail _ (.tail _ h))

theorem powerPaid : closedAtInput Listing.Power.rule.sentence ∈ inputs ps :=
  installed List.mem_cons_self

theorem recodePaid : closedAtInput Listing.Power.Recode.rule.sentence ∈ inputs ps :=
  installed (.tail _ List.mem_cons_self)

theorem regular : closedAtInput Listing.Regularity.registration.sentence ∈ inputs ps :=
  installed (.tail _ (.tail _ List.mem_cons_self))

theorem numerals : ∀ r ∈ Listing.omegaRules, closedAtInput r.sentence ∈ inputs ps :=
  fun _ i => installed (.tail _ (.tail _ (.tail _ (List.mem_append_right _ (List.mem_append_left _ i)))))

theorem unionPaid : ∀ r ∈ Listing.Union.rules, closedAtInput r.sentence ∈ inputs ps :=
  fun _ i => installed (.tail _ (.tail _ (.tail _ (List.mem_append_left _ i))))

theorem paid {r : Rule} (h : r ∈ Five.Mixing.rules ++ Five.Mixing.Collect.rules) :
    closedAtInput r.sentence ∈ endowed (inputs ps) :=
  .tail _ (.tail _ (installed (.tail _ (.tail _ (.tail _ (List.mem_append_right _ (List.mem_append_right _ h)))))))

theorem supportPaid :
    ∀ r ∈ Five.Mixing.Collect.rules, closedAtInput r.sentence ∈ first ps :=
  fun _ h => Five.keptInitial (Lookup.retained
    (paid (List.mem_append_right Five.Mixing.rules h)))

theorem pins (ps : List (HF.Formula 5)) :
    Pf (Five.context (target (site (inputs ps)))) (Prepared.telescope 19 2 Five.Four)
      (2^253-3307) :=
  Five.Mixing.assemble (Ω:=endowed (inputs ps)) (fun _ h => paid h)

theorem termPaid : Row.Rejection.Term.law ∈ adjoinF :: extra ps :=
  .tail _ (List.mem_map_of_mem (f:=RawSeparate.sepF)
    (List.mem_append_right schemaTables List.mem_cons_self))

theorem sepPaid : RawSeparate.sepF Prepared.Tag.Scheme.sepFilter ∈ adjoinF :: extra ps :=
  .tail _ (List.mem_map_of_mem (f:=RawSeparate.sepF)
    (List.mem_append_right schemaTables (.tail _ List.mem_cons_self)))

theorem collPaid : RawSeparate.sepF Prepared.Tag.Scheme.Coll.H ∈ adjoinF :: extra ps :=
  .tail _ (List.mem_map_of_mem (f:=RawSeparate.sepF)
    (List.mem_append_right schemaTables (.tail _ (.tail _ List.mem_cons_self))))

theorem memberPaid :
    RawSeparate.sepF Prepared.Comparison.Root.member ∈ adjoinF :: extra ps :=
  .tail _ (List.mem_map_of_mem (f:=RawSeparate.sepF)
    (List.mem_append_right schemaTables (.tail _ (.tail _ (.tail _ List.mem_cons_self)))))

theorem verified : Prepared.Tag.Scheme.Rules rankF (adjoinF :: extra ps) :=
  Prepared.Tag.Scheme.allRules Prepared.Tag.atRank List.mem_cons_self termPaid sepPaid collPaid

theorem scheme (checks : Prepared.Tag.Scheme.Rules rankF (adjoinF :: extra ps)) :
    Prepared.Tag.SchemeRead rankF (adjoinF :: extra ps) := by
  have p : ∀ F ∈ schemaTables, RawSeparate.sepF F ∈ adjoinF :: extra ps :=
    fun F h => .tail _ (List.mem_map_of_mem (f:=RawSeparate.sepF) (List.mem_append_left _ h))
  intro n Γ s f σ
  exact Prepared.Tag.Scheme.finish checks.checks (p _ (.tail _ List.mem_cons_self))
    (p _ (.tail _ (.tail _ List.mem_cons_self))) (p _ List.mem_cons_self)

theorem guard : Prepared.Comparison.Root.Guarded (decoder ps) rankF :=
  Prepared.Comparison.Root.guardValid (List.mem_append_left _ List.mem_cons_self)

open Prepared.Comparison.Root
open Row.Rejection.Probe.Logic.Finite (multipleTest productTest)

/-- The evaluation laws must use the very table inhabited by the
singleton and by the simultaneous scan. -/
def Positive (ps : List (HF.Formula 5)) : Prop :=
  ∃ rest : HF.Formula 1, depth rest ≤ 975 ∧
    (∀ {n} {Γ : List (HF.Formula n)} {s : Fin 6 → Fin n},
      Prepared.Tag.Supplied Γ rankF s (adjoinF :: extra ps) →
        HeadLaw Γ (Proof.combined rest)) ∧
    ScanTables (adjoinF :: extra ps) rankF (Proof.combined rest) ∧
    Proof.CoreChecks (Proof.combined rest)

theorem positive (checks : Positive ps) : Verification (decoder ps) rankF := by
  obtain ⟨rest,size,single,tables,rows⟩ := checks
  refine Proof.verifiedRows size ?_ rows
  have inc : ∀ p ∈ adjoinF :: extra ps, closedAtInput p ∈ decoder ps := by
    intro p h
    rcases List.mem_cons.mp h with rfl|h
    · exact List.mem_append_left _ List.mem_cons_self
    exact closesPaid p h
  have ready : ∀ p ∈ schemaTables, RawSeparate.sepF p ∈ adjoinF :: extra ps :=
    fun _ h => .tail _ (List.mem_map_of_mem (f:=RawSeparate.sepF) (List.mem_append_left _ h))
  intro n Γ ρ x z p u a ν i
  exact prepareOfTables (Proof.combinedSize size) inc List.mem_cons_self
    (ready multipleTest (.tail _ List.mem_cons_self))
    (ready productTest (.tail _ (.tail _ List.mem_cons_self))) memberPaid single tables i

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Funded
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteFunded

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureFive
section




/-! # Iterating the upper allocation in one name assignment

Every link retains both the actual filter and the universal power law.
The input name and the adjacent output are transported to the same
context as the next link. The induction is external and costs one
allocation per link.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename two)
open GraphKit (depth)
open Order.Compose (done bounded trans ordOfReg)
open Force (Pf T named get pad carry comp carryValid carryEdge)
open Decide
open CodeInduction.ForcedFinish
open Measure.Pinned (targetSite)
open Prepared.Bearing.HeadSite (expanded)
namespace Upper

variable {n m d k : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {Ω : List (HF.Formula 1)} {α : Fin 19 → Fin n}
  {U W L M u z : Fin n}

structure Chain (Γ : List (HF.Formula n)) (α : Fin 19 → Fin n) (L : Fin n)
    (t : Fin (k+1) → Fin n) : Prop where
  inside : ∀ i, Inside Γ (targetSite α) L (t i) (2^243)
  link : ∀ i : Fin k, ∃ J, Power.Filtered Γ (targetSite α) (t i.castSucc) J (t i.succ) ∧
    Power.Rows Γ (targetSite α) (t i.castSucc) (t i.succ)

theorem Chain.prepend {t : Fin (k+1) → Fin m} {J : Fin n} (i : Force.extend f Γ Δ)
    (low : Inside Γ (targetSite α) L u (2^243))
    (tab : Power.Filtered Γ (targetSite α) u J z) (rows : Power.Rows Γ (targetSite α) u z)
    (start : t 0 = f z) (tail : Chain Δ (f ∘ α) (f L) t) :
    Chain Δ (f ∘ α) (f L) (Fin.cases (f u) t) := by
  constructor
  · intro j
    induction j using Fin.cases with
    | zero => exact low.map i
    | succ j => exact tail.inside j
  · intro j
    induction j using Fin.cases with
    | zero =>
      change ∃ b, Power.Filtered Δ _ (f u) b (t 0) ∧ Power.Rows Δ _ (f u) (t 0)
      rw [start]
      exact ⟨f J,tab.map i,rows.map i⟩
    | succ j => exact tail.link j

theorem withChain (k : Nat) (e : Force.extend α (expanded (target (site Ω))) Γ)
    (un : Universe Γ (index α L) U W M)
    (paid : closedAtInput Power.rule.sentence ∈ Ω)
    (sheet : closedAtInput Power.Recode.rule.sentence ∈ Ω)
    (run : AtHead Ω) (low : Inside Γ (targetSite α) L u (2^243))
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ t : Fin (k+1) → Fin m, t 0 = f u →
      Chain Δ (f ∘ α) (f L) t → Pf Δ .bot d) :
    Pf Γ .bot (max d (2^243) + k * 2^121) := by
  induction k generalizing n with
  | zero =>
    have same : Force.extend id Γ Γ := Atoms.EqLogic.keep fun _ h => h
    exact pad (go same (fun _ => u) rfl ⟨fun _ => low,fun i => i.elim0⟩) (by omega)
  | succ k ih =>
    refine pad (allocate (d:=max d (2^243) + k * 2^121) e un paid sheet run low ?_)
      (by rw [Nat.succ_mul]; omega)
    intro m Δ f i J z nz tab rows
    refine ih (comp e i) (move un i) nz ?_
    intro l Ξ g j t start tail
    let names : Fin (k+2) → Fin l := Fin.cases (g (f u)) t
    have c : Chain Ξ ((g ∘ f) ∘ α) (g (f L)) names :=
      Chain.prepend (α:=f ∘ α) j (low.map i) tab rows start tail
    exact go (comp i j) names rfl c

/-- The actual funded site gives all six names, from the check of λ to
the fifth power. The head decision premise is independent of the chain. -/
theorem five {ps : List (HF.Formula 5)}
    (e : Force.extend α (expanded (target (site (Funded.inputs ps)))) Γ)
    (un : Universe Γ α U W M) (run : AtHead (Funded.inputs ps))
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ L H, Universe Δ (index (f ∘ α) L) H (f W) (f M) →
      ∀ t : Fin 6 → Fin m, Pf Δ (Force.checkAt (t 0) (f (α 8))) 0 →
      Chain Δ (f ∘ α) L t → Pf Δ .bot d) :
    Pf Γ .bot (max d T + 2^145) := by
  refine pad (withLambda (d:=max d (2^243)+5*2^121) e un Funded.checkPaid
    Funded.checkLowPaid ?_) (by unfold T; omega)
  intro m Δ f i L H y high ck low
  refine withChain 5 (comp e i) high Funded.powerPaid Funded.recodePaid run low ?_
  intro l Ξ g j t start c
  refine go (comp i j) (g L) (g H) (move high j) t ?_ c
  rw [start]
  exact carryCheck j ck

open private basis from Hub.CodeSiteBuildRows
open Atoms.EqLogic (eqAt)

/-- Eliminate the table for any adjacent entries, with the original
pin and arbitrary ambient competitors. The unused third slot can be
the name of the rank itself. -/
theorem Chain.powerAt {t : Fin (k+1) → Fin n} (c : Chain Γ α L t)
    (e : Force.extend α (expanded (target (site Ω))) Γ) (i : Fin k) (B : Fin n) :
    Pf Γ (Force.tr (targetSite α) (α 13)
      (Fin.cases (t i.succ) (two (t i.castSucc) B)) Power.claim) (51*T) := by
  obtain ⟨_,_,rows⟩ := c.link i
  let V := Force.valid (targetSite α) (α 13)
  let E := eqAt (targetSite α) (α 13) (t i.castSucc) (t i.castSucc)
  have v : Pf Γ V T := Measure.Pinned.validAt e
  have a : Pf Γ E (T+1) := Force.ap ((basis e).here.refl _ _) v
  have j : Force.extend id Γ (E :: V :: Γ) :=
    Atoms.EqLogic.keep fun _ h => .tail _ (.tail _ h)
  have u : Pf (E::V::Γ) V 512 := get (.tail _ List.mem_cons_self)
  have q : Pf (E::V::Γ) E 512 := get List.mem_cons_self
  have out := Power.law (x:=t i.castSucc) (u:=t i.castSucc) (z:=t i.succ)
    ((basis e).map j) ((Union.preorderAt e).map j) (rows.map j) u q B
  exact pad ((out.inlineProof (Order.extra V a)).inlineProof v) (by decide)

end Upper
end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureFive
