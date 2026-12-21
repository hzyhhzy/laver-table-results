import Hub.CodeSiteMeasureRegressionRows
import Hub.CodeSiteRankPairLive
import Hub.CodeSiteMeasureGraphTwice
import Hub.CodeSiteMeasureMovesRead
import Hub.ForcingSignedForward
import Hub.CodeSiteRankCollectionLogic
import Hub.CodeSiteRankCollection
import Hub.CodeInitialExclusionTablesScope
import Hub.CodePermutationStep
import Hub.CodeSiteChooseFire
import Hub.ForcingMeasureRegistryMap
import Hub.ForcingCheckLowRules

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureGraphBounds
section


/-! Fix a level for the graph on the fifth power name.
Pay the comparison of the two name domains once before opening any row. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.SeedTests
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename two three)
open GraphKit (depth)
open Force (Pf T K named get pad comp carry)
open Measure.Pinned (targetSite)
open Prepared.Bearing.HeadSite (expanded)
open Order.Compose (Hit done)
open Atoms.Equation (openOne)
open Greatest.Permutation.Diagonal (components down)
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {Ω : List (HF.Formula 1)} {α : Fin 19 → Fin n}
  {S U V Y W M L H B k p q x y z δ : Fin n} {t : Fin 6 → Fin n}
  {ps : List (HF.Formula 5)} {Q : HF.Formula n}
open private Decide.Graph.activatePair from Hub.CodeFamilyCheckFirst
open Measure.Pinned (Registry downward)
variable {e : Fin n}

namespace Bounds

private theorem cross (reg : Registry Γ e) (dw : Pf Γ (downward e) 512)
    (im : Pf Γ (entry e U Y) 512) (l : Pf Γ (.mem x U) 512)
    (sz : depth Q ≤ 256)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ v, Pf Δ (entry (f e) (f x) v) 512 → Pf Δ (.mem v (f Y)) 640 →
        Pf Δ (rename f Q) d) : Pf Γ Q (max 520 d + 48) := by
  refine openOne (Measure.Pinned.Signed.belowImage dw im l) (of_decide_eq_true rfl) sz ?_
  intro Δ i h
  have v : Pf Δ (entry e.succ x.succ 0) 512 := pad h (by decide)
  exact go i 0 v (pad ((reg.map i).member (u:=U.succ) v (carry i im) (carry i l)) (by decide))

private theorem imageLow (reg : Registry Γ e) (dw : Pf Γ (downward e) 512)
    (fr : Decide.CheckRank.Frame Γ δ V) (im : Pf Γ (entry e U Y) 512)
    (low : Pf Γ (.mem Y V) (2^102)) (h : Pf Γ (Child U x) 512)
    (xy : Pf Γ (entry e x y) 512) : Pf Γ (.mem y V) T := by
  refine pad (openChild (d:=2^110) h (of_decide_eq_true rfl) ?_) (by decide)
  intro m Δ f i r c l _ o
  refine pad (Greatest.Permutation.byParts (Q:=.mem (f y) (f V)) (e:=2^109) o
    (of_decide_eq_true rfl) ?_) (by decide)
  intro m' Θ g j a b p
  have k := comp i j
  have eq := (fr.map k).ground.equality
  have left := eq.leftMem p.both
  have right := eq.rightMem p.outer
  refine pad (cross (Q:=.mem (g (f y)) (g (f V))) (d:=2^108)
    (reg.map k) (carry k dw) (carry k im) (pad (carry j l) (by decide))
    (of_decide_eq_true rfl) ?_) (by decide)
  intro m'' Ξ u w r' rr' rY
  have s := comp k w
  have mid := down (fr.map s) (carry s low) rY
  refine pad (cross (Q:=.mem (u (g (f y))) (u (g (f V)))) (d:=2^107)
    (reg.map s) (carry s dw) rr' (pad (carry w right) (by decide))
    (of_decide_eq_true rfl) ?_) (by decide)
  intro m₁ Λ v j' b' bb' br
  have endLow := down ((fr.map s).map j') (carry j' mid) br
  have endMem := (reg.map (comp s j')).member (carry (comp s j') xy) bb'
    (pad (carry (comp w j') left) (by decide))
  exact pad (down ((fr.map s).map j') endLow endMem) (by decide)

private theorem childOld (a : Collection.Domain Γ α W M L S)
    (low : Inside Γ (targetSite α) L U 0) (h : Pf Γ (Child U x) 512) :
    Inside Γ (targetSite α) L x (2^122) := by
  constructor
  · refine pad (openChild (d:=2^121) h (of_decide_eq_true rfl) ?_) (by decide)
    intro m Δ f i r c l _ p
    have fr := a.data.low.map i
    exact pad (components fr (down fr (carry i low.low) l) p).1 (by decide)
  · refine pad (openChild (d:=2^121) h (of_decide_eq_true rfl) ?_) (by decide)
    intro m Δ f i r c l z p
    have t := Decide.Graph.activatePair (targetSite (f ∘ α)) c z p l
    exact ((low.map i).child (a.data.map i) (p:=c) (y:=f x) (pad t (by decide))).live

theorem build (a : Collection.Domain Γ α W M L S)
    (e : Force.extend α (expanded (target (site Ω))) Γ)
    (ns : Pf Γ (entry (α 5) S (α 16)) 0)
    (im : Pf Γ (entry (α 5) U Y) 0) (old : Inside Γ (targetSite α) L U 0)
    (fr : Decide.CheckRank.Frame Γ δ V) (lt : Pf Γ (.mem δ (α 11)) 24)
    (l : Pf Γ (.mem U V) (2^102)) (r : Pf Γ (.mem Y V) (2^102)) :
    Bounds Γ α S U δ V := by
  refine ⟨fr,lt,?_⟩
  intro m Δ f i x h
  have g := comp e i
  have reg := (Measure.Pinned.registryAt _).map g
  have u := childOld (a.map i) (old.map i) h
  have mem := (a.map i).old u
  refine ⟨pad mem (by decide),⟨?_,pad u.live (by decide)⟩,?_⟩
  · refine pad (openChild (d:=2^110) h (of_decide_eq_true rfl) ?_) (by decide)
    intro k Ξ v j t c w _ o
    have b := fr.map (comp i j)
    exact pad (components b (down b (carry (comp i j) l) w) o).1 (by decide)
  · intro y j
    have dw : Pf Δ (downward (f (α 5))) 512 := pad (carry g (Measure.Pinned.downwardAt _)) (by decide)
    have l := imageLow (U:=f U) (Y:=f Y) reg dw (fr.map i) (pad (carry i im) (by decide)) (carry i r) h j
    have v := reg.member (u:=f S) (v:=f (α 16)) (pad j (by decide : 512 ≤ 2^125)) (pad (carry i ns) (by decide))
      (pad mem (by decide))
    exact ⟨l,pad v (by decide)⟩

end Bounds
open CodeInduction.ForcedFinish
open private Prepared.Bearing.matrixDepth from Hub.ForcingPinnedTest
open private Order.Given Order.Given.mk Order.Given.pf Order.Given.size Order.Given.left
  Order.Given.right Order.Given.split from Hub.CodeEquationForward
open private Line.rename_comp from Hub.ClassCost
open private setupLaws from Hub.CodeSearchProject
open private Symmetry.Image.pairIn from Hub.CodeJointProjectedRank

namespace Bounds

private theorem lastLimit (e : Force.extend α (expanded (target (site Ω))) Γ) :
    Pf Γ (Head.limitAt (α 11)) 512 := by
  have t := carry e (Prepared.Bearing.HeadSite.full _)
  rw [Line.rename_comp] at t
  have m := Order.Given.mk t ((GraphKit.depth_rename _ Prepared.Bearing.matrix).le.trans
    (Prepared.Bearing.matrixDepth.trans (by decide)))
  have s := Order.Given.left (Order.Given.split m)
  have s₁ := Order.Given.right (Order.Given.split s)
  have s₂ := Order.Given.right (Order.Given.split s₁)
  have s₃ := Order.Given.right (Order.Given.split s₂)
  have s₄ := Order.Given.right (Order.Given.split s₃)
  have a := Order.Given.right (Order.Given.split s₄)
  rw [GraphKit.Premise.atIndex,Line.rename_comp] at a
  have w := Order.Given.split (Order.Given.right (Order.Given.split a))
  have lim := Order.Given.left (Order.Given.split (Order.Given.left w))
  exact pad (Order.Given.pf lim) (by decide)

private theorem containPair (a : Decide.CheckRank.Frame Γ δ M)
    (lim : Pf Γ (Head.limitAt δ) 512) (small : Pf Γ (.mem z M) (2^223))
    (p : Pf Γ (VonNeumannArithmetic.ordered U Y z) 0)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ γ V, Decide.CheckRank.Frame Δ γ V → Pf Δ (.mem γ (f δ)) 24 →
      Pf Δ (.mem (f U) V) (2^102) → Pf Δ (.mem (f Y) V) (2^102) → Pf Δ .bot d) :
    Pf Γ .bot (max d (2^223)+2^111) := by
  let P := Head.limitAt δ
  let Q := HF.Formula.mem z M
  have i := Force.addContext Γ P
  have j := Force.addContext (P::Γ) Q
  have k := comp i j
  have result : Pf (Q :: P :: Γ) .bot (d+2^110) := by
    refine Union.chooseRegular (x:=z) (d:=d) (a.map k)
      (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self) ?_
    intro m Δ f a γ V fr h l
    have e := comp k a
    obtain ⟨u,y⟩ := components fr l (carry e p)
    exact go e γ V fr h (pad u (by decide)) (pad y (by decide))
  have b : Pf (P::Γ) .bot (max d (2^223)+2^110+3) :=
    ((Order.extra P small).cut result).enlarge (of_decide_eq_true rfl) (by omega)
  exact pad (b.inlineProof lim) (by omega)

theorem withStage (e : Force.extend α (expanded (target (site Ω))) Γ)
    (a : Collection.Domain Γ α W M L S)
    (l : Pf Γ (named (targetSite α) U) 512) (r : Pf Γ (named (targetSite α) Y) 512)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ γ V, Decide.CheckRank.Frame Δ γ V → Pf Δ (.mem γ (f (α 11))) 24 →
      Pf Δ (.mem (f U) V) (2^102) → Pf Δ (.mem (f Y) V) (2^102) → Pf Δ .bot d) :
    Pf Γ .bot (max d (2^223)+2^112) := by
  let Ξ := full (Joint.augment (baseList (site Ω)))
  let Λ := withCollection (Operation.base Ξ)
  have k := (setupLaws Λ).map (comp (Select.headExtension (setupTheory Λ)) e)
  refine pad (openOne (q:=.bot) (e:=max d (2^223)+2^111+100) (Decide.NumberCases.obtainZero k.nums.seed)
    (of_decide_eq_true rfl) (of_decide_eq_true rfl) ?_) (by omega)
  intro Θ i z
  refine pad (openOne (q:=.bot) (e:=max d (2^223)+2^111) (Order.makePairs (k.map i).pair U.succ Y.succ)
    (of_decide_eq_true rfl) (of_decide_eq_true rfl) ?_) (by omega)
  intro Ψ j o
  have t := comp i j
  have b := (a.map t).data
  have low := Symmetry.Image.pairIn (x:=U.succ.succ) (y:=Y.succ.succ) (z:=1) (j:=0)
    b.high (k.map t).pair (carry j z)
    (pad (carry t (Live.toHigh a.data l)) (by decide))
    (pad (carry t (Live.toHigh a.data r)) (by decide)) (pad o (by decide))
  exact containPair (d:=d) (U:=U.succ.succ) (Y:=Y.succ.succ) (z:=0)
    b.high (lastLimit (comp e t)) low o (fun v => go (comp t v))

end Bounds
open private shorten from Hub.ForcingMeasureSimplify

private theorem atGraph (a : Collection.Domain Γ α W M L S)
    (e : Force.extend α (expanded (target (site Ω))) Γ)
    (ns : Pf Γ (entry (α 5) S (α 16)) 0) (l : Inside Γ (targetSite α) L U 0)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ δ V, Bounds Δ (f ∘ α) (f S) (f U) δ V → Pf Δ .bot d) :
    Pf Γ .bot (max d (2^223)+2^119) := by
  have low := a.old l
  have down : Pf Γ (Measure.Pinned.downward (α 5)) (2^116) :=
    pad (carry e (Measure.Pinned.downwardAt _)) (by decide)
  have yes := Measure.Pinned.Signed.belowImage (x:=U) (H:=S) (H':=α 16)
    down (pad ns (by decide)) (pad low (by decide))
  refine pad (openOne (q:=.bot) (e:=max d (2^223)+2^112+2^118) yes (of_decide_eq_true rfl)
    (of_decide_eq_true rfl) ?_) (by omega)
  intro Δ i im
  have g := comp e i
  have reg := (Measure.Pinned.registryAt _).map g
  let P := named (targetSite (Fin.succ ∘ α)) 0
  have ny : Pf Δ P (max 560 (2^116)+74) :=
    reg.member (h:=2^116) (x:=U.succ) (u:=S.succ) (y:=0) (v:=(α 16).succ)
      (pad im (by decide)) (pad (carry i ns) (by decide)) (pad (carry i low) (by decide))
  have j := Force.addContext Δ P
  have z := comp i j
  have r : Pf (P::Δ) .bot (max d (2^223)+2^112) := by
    refine Bounds.withStage (U:=U.succ) (Y:=0) (d:=d) (comp e z) (a.map z)
      (pad (carry z l.live) (by decide)) (get List.mem_cons_self) ?_
    intro m Θ f t δ V h r u v
    have k := comp z t
    exact go k δ V (Bounds.build (Y:=f 0) (U:=f U.succ) (a.map k) (comp e k) (carry k ns)
      (carry (comp j t) im) (l.map k) h r u v)
  exact pad (r.inlineProof ny) (by omega)

theorem withBounds (h : Head ps Γ α W M L H t B k) (a : Collection.Domain Γ α W M L S)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ δ V, Bounds Δ (f ∘ α) (f S) (f (t 5)) δ V → Pf Δ .bot d) :
    Pf Γ .bot (max d (100*T)+2^210) := by
  have ns := Measure.Pinned.namesImage h.origin (x:=S) (pad a.namesAt (by decide))
  let P := entry (α 5) S (α 16)
  have i := Force.addContext Γ P
  have out : Pf (P::Γ) .bot (max d (100*T)+2^121) := by
    refine pad (shorten (d:=max d (2^223)+2^119) (α:=α) (x:=t 5) ((h.chain.inside 5).map i) ?_)
      (by unfold T; omega)
    intro Δ j l
    have z := comp i j
    exact atGraph (U:=t 5) (d:=d) (a.map z) (comp h.origin z) (carry j (get (u:=P) List.mem_cons_self)) l
      (fun u => go (comp z u))
  apply (ns.cut out).enlarge
  · exact of_decide_eq_true rfl
  · unfold T
    omega

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.SeedTests
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureGraphBounds

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureGraphTableBase
section



noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.SeedTests
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename two three)
open GraphKit (depth)
open Order.Compose (Hit Goal done)
open Force (Pf T K get ap pad carry comp named)
open Measure.Pinned (targetSite)
open Prepared.Bearing.HeadSite (expanded)
open Atoms.EqLogic (active)
open private Line.rename_and Line.rename_comp Line.rename_ex from Hub.ClassCost
open private Union.opening from Hub.CodeSiteRankUnionProjectionRow
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {Ω : List (HF.Formula 1)} {α : Fin 19 → Fin n}
  {U V W M G L δ S B x y z t e r p c N : Fin n}

def imageRow (U e N r : Fin n) :=
  ex (ex (andF (Child U.succ.succ 1)
    (andF (entry e.succ.succ 1 0)
      (andF (.mem 0 N.succ.succ) (Decide.Graph.tag 0 r.succ.succ)))))

namespace GraphTable

def image : BoundedName.Test 3 := ⟨imageRow 1 2 3 0,by decide,by decide +kernel⟩

theorem imageAt (σ : Fin 3 → Fin n) (r : Fin n) :
    image.atRow σ r = imageRow (σ 0) (σ 1) (σ 2) r := rfl

end GraphTable

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.SeedTests
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureGraphTableBase

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureGraphTable
section


noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.SeedTests
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename two three)
open GraphKit (depth)
open Order.Compose (Hit Goal done)
open Force (Pf T K get ap pad carry comp named)
open Measure.Pinned (targetSite)
open Prepared.Bearing.HeadSite (expanded)
open Atoms.EqLogic (active)
open private Line.rename_and Line.rename_comp Line.rename_ex from Hub.ClassCost
open private Union.opening from Hub.CodeSiteRankUnionProjectionRow
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {Ω : List (HF.Formula 1)} {α : Fin 19 → Fin n}
  {U V W M G L δ S B x y z t e r p c N : Fin n}

open Decide
open private setupLaws from Hub.CodeSearchProject
open private Family.readTag from Hub.CodeFamilyCleanValue
namespace GraphTable
open BoundedName
variable {Q : HF.Formula n} {C : Fin n} {P : BoundedName.Test 3}
local notation "op" => VonNeumannArithmetic.ordered

theorem openEdge (h : Hit Γ (edgeRow U e N r) 51) (sz : depth Q ≤ 430)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ x y z, Pf Δ (Child (f U) x) 24 → Pf Δ (entry (f e) x y) 48 →
      Pf Δ (PairName.pair x y z) 72 → Pf Δ (.mem z (f N)) 96 →
      Pf Δ (Graph.tag z (f r)) 96 → Pf Δ (rename f Q) d) :
    Pf Γ Q (max d 51+144) := by
  have j := h.opened
  have k := j.opened
  have u := k.opened
  have i := comp (Union.opening h) (comp (Union.opening j) (Union.opening k))
  have z := go i 2 1 0 u.left.pf u.right.left.pf u.right.right.left.pf
    u.right.right.right.left.pf u.right.right.right.right.pf
  have b := k.elim (p:=rename Fin.succ (rename Fin.succ Q)) (e:=d)
    (by rw [Line.rename_comp,Line.rename_comp]; exact done z)
    (by rw [GraphKit.depth_rename,GraphKit.depth_rename]; exact sz)
  have a := j.elim (p:=rename Fin.succ Q) (done b) ((GraphKit.depth_rename ..).le.trans sz)
  exact pad (h.elim (done a) sz) (by omega)

theorem openImage (h : Hit Γ (imageRow U e N r) 51) (sz : depth Q ≤ 430)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ x y, Pf Δ (Child (f U) x) 24 → Pf Δ (entry (f e) x y) 48 →
      Pf Δ (.mem y (f N)) 72 → Pf Δ (Graph.tag y (f r)) 72 → Pf Δ (rename f Q) d) :
    Pf Γ Q (max d 51+96) := by
  have j := h.opened
  have u := j.opened
  have i := comp (Union.opening h) (Union.opening j)
  have z := go i 1 0 u.left.pf u.right.left.pf u.right.right.left.pf u.right.right.right.pf
  have b := j.elim (p:=rename Fin.succ Q) (e:=d)
    (by rw [Line.rename_comp]; exact done z) ((GraphKit.depth_rename ..).le.trans sz)
  exact pad (h.elim (done b) sz) (by omega)

/-- Recover the name and the empty condition of the actual ordered row. -/
private theorem clean (E : Order.EqEnv Γ) (C : Fin n) (o : Pf Γ (op x c r) 24)
    (m : Pf Γ (.mem z N) 96) (h : Pf Γ (Graph.tag z r) 96) :
    Pf Γ (Family.entryClauses C N x c) 912 := by
  let P := HF.Formula.mem z N
  let Q := Graph.tag z r
  have v := Family.readTag (u:=z) (S:=N) (t:=r) ((E.push P).push Q) C
    (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self) (Order.extra Q (Order.extra P o))
  exact (v.inlineProof (Order.extra P h)).inlineProof m

private theorem legal (E : Order.EqEnv Γ) (C : Fin n) (o : Pf Γ (op x c r) 24)
    (sp : P = edge ∨ P = image) (h : Hit Γ (P.atRow (three U e N) r) 51) :
    Pf Γ (Family.entryClauses C N x c) (2^139) := by
  rcases sp with rfl | rfl
  · rw [edgeAt] at h
    refine pad (openEdge (d:=912) h (of_decide_eq_true rfl) ?_) (by decide)
    intro m Δ f i a b w _ _ _ l t
    exact clean (x:=f x) (r:=f r) (c:=f c) (E.map i) (f C) (carry i o) l t
  · rw [imageAt] at h
    refine pad (openImage (d:=912) h (of_decide_eq_true rfl) ?_) (by decide)
    intro m Δ f i a b _ _ l t
    exact clean (N:=f N) (z:=b) (x:=f x) (r:=f r) (c:=f c) (E.map i) (f C)
      (carry i o) (pad l (by decide)) (pad t (by decide))

private theorem allocate (e : Force.extend α (expanded (target (site Ω))) Γ)
    (P : BoundedName.Test 3) (sp : P = edge ∨ P = image) (paid : closedAtInput P.rule.sentence ∈ Ω)
    (un : Universe Γ α B W M) (a : Bounds Γ α S U δ V)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ G, Pf Δ (named (targetSite (f ∘ α)) G) 0 →
      Table Δ P (three (f U) (f (α 5)) (f (α 16))) (f V) G →
      Pf Δ .bot d) : Pf Γ .bot (max d T+256) := by
  let Λ := Prepared.Bearing.HeadSite.Five.initial (site Ω)
  have k := (setupLaws Λ).map (comp (Select.headExtension (setupTheory Λ)) e)
  refine pad (withTable (P:=P) (d:=max d T+160) (receipt e paid)
    List.mem_cons_self (three U (α 5) (α 16)) V ?_) (by omega)
  intro m Δ f i G tbl
  have b := un.map i
  have hi := CheckRank.subsetIn (a.frame.map i) b.data.high (carry i a.rise) tbl.subset
  have rows : Live.Rows Δ (targetSite (f ∘ α)) G := by
    refine tbl.live ?_
    intro l Θ g j x c r o h
    rw [SetArithmetic.three_map,SetArithmetic.three_map] at h
    exact legal (b.data.high.ground.equality.map j) _ o sp h
  have v := Live.ofRows b.data (k.map i).pair (k.map i).unions rows (pad hi (by decide))
  have j := Force.addContext Δ (named (targetSite (f ∘ α)) G)
  have u := tbl.map j
  rw [SetArithmetic.three_map,SetArithmetic.three_map] at u
  have w := go (comp i j) G (get List.mem_cons_self) u
  exact (v.cut w).enlarge (of_decide_eq_true rfl) (by unfold T; omega)

theorem withEdge (e : Force.extend α (expanded (target (site Ω))) Γ)
    (paid : closedAtInput edge.rule.sentence ∈ Ω) (un : Universe Γ α B W M)
    (a : Bounds Γ α S U δ V)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ G, Pf Δ (Force.named (targetSite (f ∘ α)) G) 0 →
      BoundedName.Table Δ edge (three (f U) (f (α 5)) (f (α 16))) (f V) G →
      Pf Δ .bot d) : Pf Γ .bot (max d T+256) :=
  allocate e edge (Or.inl rfl) paid un a go

theorem withImage (e : Force.extend α (expanded (target (site Ω))) Γ)
    (paid : closedAtInput image.rule.sentence ∈ Ω) (un : Universe Γ α B W M)
    (a : Bounds Γ α S U δ V)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ G, Pf Δ (Force.named (targetSite (f ∘ α)) G) 0 →
      BoundedName.Table Δ image (three (f U) (f (α 5)) (f (α 16))) (f V) G →
      Pf Δ .bot d) : Pf Γ .bot (max d T+256) :=
  allocate e image (Or.inr rfl) paid un a go

end GraphTable

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.SeedTests
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureGraphTable

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureGraphTableUse
section


noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.SeedTests
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename two three)
open GraphKit (depth)
open Order.Compose (Hit Goal done)
open Force (Pf T K get ap pad carry comp named)
open Measure.Pinned (targetSite)
open Prepared.Bearing.HeadSite (expanded)
open Atoms.EqLogic (active)
open private Line.rename_and Line.rename_comp Line.rename_ex from Hub.ClassCost
open private Union.opening from Hub.CodeSiteRankUnionProjectionRow
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {Ω : List (HF.Formula 1)} {α : Fin 19 → Fin n}
  {U V W M G L δ S B x y z t e r p c N : Fin n}

open Decide
open private setupLaws from Hub.CodeSearchProject
open private Family.readTag from Hub.CodeFamilyCleanValue
namespace GraphTable
open BoundedName
variable {Q : HF.Formula n} {C : Fin n} {P : BoundedName.Test 3}
local notation "op" => VonNeumannArithmetic.ordered

open private Graph.activatePair from Hub.CodeFamilyCheckFirst
open Atoms.Equation (openOne)

private def lastRow (U e N r x y z : Fin n) :=
  andF (Child U x) (andF (entry e x y) (andF (PairName.pair x y z)
    (andF (.mem z N) (Graph.tag z r))))

private theorem renameLastRow (f : Fin n → Fin m) (U e N r x y z : Fin n) :
    rename f (lastRow U e N r x y z) = lastRow (f U) (f e) (f N) (f r) (f x) (f y) (f z) := by
  simp only [lastRow,Line.rename_and,renChild,PairName.renPair]
  rfl

private def leftTwo (U e N r x y : Fin n) :=
  ex (lastRow U.succ e.succ N.succ r.succ x.succ y.succ 0)

private theorem renameLeftTwo (f : Fin n → Fin m) (U e N r x y : Fin n) :
    rename f (leftTwo U e N r x y) = leftTwo (f U) (f e) (f N) (f r) (f x) (f y) := by
  rw [leftTwo,Line.rename_ex,renameLastRow]
  rfl

private def leftOne (U e N r x : Fin n) :=
  ex (leftTwo U.succ e.succ N.succ r.succ x.succ 0)

private theorem renameLeftOne (f : Fin n → Fin m) (U e N r x : Fin n) :
    rename f (leftOne U e N r x) = leftOne (f U) (f e) (f N) (f r) (f x) := by
  rw [leftOne,Line.rename_ex,renameLeftTwo]
  rfl

private theorem last (ch : Pf Γ (Child U x) 512) (xy : Pf Γ (entry e x y) 512)
    (pr : Pf Γ (PairName.pair x y z) 512) (nz : Pf Γ (.mem z N) 0)
    (tag : Pf Γ (Graph.tag z r) 36) :
    Goal Γ (lastRow U e N r x y z) 608 := by
  exact ((done ch).leftRight ((done xy).leftRight ((done pr).leftRight
    ((done nz).leftRight (done tag))))).raise (by decide)

private theorem takeZ (h : Goal Γ (lastRow U e N r x y z) 608) :
    Goal Γ (leftTwo U e N r x y) 620 := by
  unfold leftTwo
  refine Goal.witness (d:=608) z ?_
  rw [renameLastRow]
  exact h

private theorem takeY (h : Goal Γ (leftTwo U e N r x y) 620) :
    Goal Γ (leftOne U e N r x) 632 := by
  unfold leftOne
  refine Goal.witness (d:=620) y ?_
  rw [renameLeftTwo]
  exact h

private theorem takeX (h : Goal Γ (leftOne U e N r x) 632) :
    Goal Γ (edgeRow U e N r) 644 := by
  change Goal Γ (ex (leftOne U.succ e.succ N.succ r.succ 0)) 644
  refine Goal.witness (d:=632) x ?_
  rw [renameLeftOne]
  exact h

private theorem size (U e N r : Fin n) : depth (edgeRow U e N r) ≤ 430 := by
  change depth (rename (Fin.cases r (three U e N)) edge.code) ≤ 430
  rw [GraphKit.depth_rename]
  exact edge.size.trans (by decide)

private theorem write (ch : Pf Γ (Child U x) 512) (xy : Pf Γ (entry e x y) 512)
    (pr : Pf Γ (PairName.pair x y z) 512) (nz : Pf Γ (.mem z N) T)
    (tag : Pf Γ (Graph.tag z r) 36) :
    Pf Γ (edgeRow U e N r) (2*T) := by
  let P := HF.Formula.mem z N
  have w := last (N:=N) (Order.extra P ch) (Order.extra P xy) (Order.extra P pr)
    (get List.mem_cons_self) (Order.extra P tag)
  have p := takeX (takeY (takeZ w)) (size ..)
  exact pad (p.inlineProof nz) (by decide)

theorem insert (e : Force.extend α (expanded (target (site Ω))) Γ)
    (a : Bounds Γ α S U δ V)
    (tbl : BoundedName.Table Γ edge (three U (α 5) (α 16)) V G)
    (p : Fin n) (ch : Pf Γ (Child U x) 512) (xy : Pf Γ (entry (α 5) x y) 512)
    (nz : Inside Γ (targetSite α) V z T) (pr : Pf Γ (PairName.pair x y z) 512) :
    Pf Γ (Atoms.EqLogic.active (targetSite α) p z G) (8*T) := by
  let Λ := Prepared.Bearing.HeadSite.Five.initial (site Ω)
  have k := (setupLaws Λ).map (comp (Select.headExtension (setupTheory Λ)) e)
  refine pad (openOne (q:=Atoms.EqLogic.active (targetSite α) p z G) (e:=4*T) (NumberCases.obtainZero k.nums.seed)
    (of_decide_eq_true rfl) ((Atoms.EqLogic.activeDepth ..).trans (by decide)) ?_) (by decide)
  intro Δ i ε
  refine pad (openOne (q:=Atoms.EqLogic.active (targetSite (Fin.succ ∘ α)) p.succ z.succ G.succ)
    (e:=3*T) (Order.makePairs (k.map i).pair z.succ 0)
    (of_decide_eq_true rfl) ((Atoms.EqLogic.activeDepth ..).trans (by decide)) ?_) (by decide)
  intro Θ j row
  have l := comp i j
  have b := a.frame.map l
  have tag := Graph.tagIntro (y:=z.succ.succ) (c:=1) (t:=0) (carry j ε) row
  have m := CheckRank.tagIn (d:=T) b.ground (pad b.reg (by decide)) (pad b.lev (by decide))
    (carry l nz.low) (pad tag (by decide))
  have h := write (U:=U.succ.succ) (e:=(α 5).succ.succ) (N:=(α 16).succ.succ)
    (x:=x.succ.succ) (y:=y.succ.succ) (z:=z.succ.succ) (r:=0) (carry l ch) (carry l xy)
    (carry l pr) (carry l nz.live) tag
  have hit := (tbl.map l).put (e:=2*T) m (by rw [edgeAt]; exact h)
  exact pad (Graph.activatePair (c:=1) (t:=0) (y:=z.succ.succ) (z:=G.succ.succ) (targetSite (Fin.succ ∘ Fin.succ ∘ α))
    p.succ.succ (carry j ε) row hit) (by decide)

/-- Opening the row selected by the active-entry proof identifies the
    pair name in the filter with the actual argument of that proof. -/
private theorem key (E : Order.EqEnv Γ) (o : Pf Γ (op z c r) 24)
    (tag : Pf Γ (Graph.tag t r) 96) : Pf Γ (.eq t z) 720 := by
  have k := Hit.mk tag (of_decide_eq_true rfl)
  have i := Union.opening k
  let P := op t.succ 0 r.succ
  let Q := op z.succ c.succ r.succ
  have u := (((E.map i).push P).push Q).injective (x:=t.succ) (y:=0)
    (u:=z.succ) (v:=c.succ) (w:=r.succ) (.tail _ List.mem_cons_self) List.mem_cons_self
  have h : Pf _ Q 24 := carry i o
  have v := (u.1.inlineProof (Order.extra P h)).inlineProof k.opened.right.pf
  exact pad (k.elim (p:=.eq t z) (done v) (of_decide_eq_true rfl)) (by decide)

private theorem transport (E : Order.EqEnv Γ) (eq : Pf Γ (.eq t z) 720)
    (h : Pf Γ (PairName.pair x y t) 72) (l : Pf Γ (.mem t N) 96) :
    Pf Γ (PairName.pair x y z) 2200 ∧ Pf Γ (.mem z N) 2200 := by
  have v : ∀ i, Pf Γ (.eq (three x y t i) (three x y z i)) 720 :=
    Fin.cases (pad (E.refl x) (by decide)) (Fin.cases (pad (E.refl y) (by decide))
      (Fin.cases eq (fun i => i.elim0)))
  have m := E.substitute (PairName.pair (0 : Fin 3) 1 2)
    ((PairName.pairDepth ..).trans (by decide)) _ _ v
  rw [PairName.renPair,PairName.renPair] at m
  have s := PairName.pairDepth (0 : Fin 3) 1 2
  exact ⟨pad (ap m h) (by omega),pad (ap (E.mem eq (E.refl N)) l) (by decide)⟩

theorem read (a : Bounds Γ α S U δ V)
    (tbl : BoundedName.Table Γ edge (three U (α 5) (α 16)) V G)
    (obs : Pf Γ (Atoms.EqLogic.active (targetSite α) p z G) 512)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ x y, Pf Δ (Child (f U) x) 512 → Pf Δ (entry (f (α 5)) x y) 512 →
      Pf Δ (PairName.pair x y (f z)) 512 →
      Pf Δ (Force.named (targetSite (f ∘ α)) (f z)) 512 →
      Pf Δ .bot d) : Pf Γ .bot (max d T+3000) := by
  refine pad (tbl.readActive (d:=max d T+1200) obs (of_decide_eq_true rfl) ?_) (by omega)
  intro m Δ f i c r o _ _ h
  rw [SetArithmetic.three_map,edgeAt] at h
  refine pad (openEdge (Q:=.bot) (d:=max d T+500) h (of_decide_eq_true rfl) ?_) (by omega)
  intro l Θ g j x y t ch xy pr nz tag
  have E := a.frame.ground.equality.map (comp i j)
  have u := key (c:=g c) (z:=g (f z)) (r:=g r) E (carry j o) tag
  obtain ⟨b,v⟩ := transport E u pr nz
  let P := PairName.pair x y (g (f z))
  let Q := HF.Formula.mem (g (f z)) (g (f (α 16)))
  have κ : Force.extend id Θ (Q :: P :: Θ) := Atoms.EqLogic.keep fun _ h => .tail _ (.tail _ h)
  have w := go (comp (comp i j) κ) x y
    (pad (Order.extra Q (Order.extra P ch)) (by decide))
    (pad (Order.extra Q (Order.extra P xy)) (by decide))
    (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
  have v₀ := (Order.extra P v).cut w
  apply (b.cut v₀).enlarge
  · have s := PairName.pairDepth x y (g (f z))
    simp only [price,K,depth]
    omega
  unfold T
  omega

end GraphTable

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.SeedTests
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureGraphTableUse

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureGraphBuild
section








/-! # The trace of the ground embedding on the fifth power

Choose one regular level containing all relevant names and images.
Separate its tagged pair rows. Opening an entry of this fixed name
recovers a literal row. Every active child supplies such a row, and
the equality transfer then handles arbitrary old names. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.SeedTests
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename two three)
open GraphKit (depth)
open Force (Pf T K tr named get pad comp carry edge)
open Atoms.EqLogic (memAt eqAt)
open Measure.Pinned (targetSite validAt)
open Prepared.Bearing.HeadSite (expanded)
open private Listing.basis from Hub.CodeSiteBuildRows
open private Listing.atomicAt from Hub.CodeSiteBuildRows
open private Force.trRename from Hub.CodeSiteTagRank

variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {Ω : List (HF.Formula 1)} {α : Fin 19 → Fin n}
  {S U G W M L H B p q x y z : Fin n} {t : Fin 6 → Fin n}

attribute [local irreducible] Force.tr Force.checkAt memAt eqAt

open Force (carryValid carryEdge carryTr)
open Atoms.EqLogic (carryEq)

variable {ps : List (HF.Formula 5)} {k δ V : Fin n}

private abbrev Table (Γ : List (HF.Formula n)) (α : Fin 19 → Fin n) (U V G : Fin n) :=
  BoundedName.Table Γ GraphTable.edge (three U (α 5) (α 16)) V G

private theorem moveTable (tab : Table Γ α U V G) (i : Force.extend f Γ Δ) :
    Table Δ (f ∘ α) (f U) (f V) (f G) := by
  have moved := BoundedName.Table.map tab i
  rw [SetArithmetic.three_map] at moved
  exact moved

private theorem supply (a : Head ps Γ α W M L H t B k)
    (dom : Collection.Domain Γ α W M L S)
    (bounds : Bounds Γ α S (t 5) δ V) (tab : Table Γ α (t 5) V G) :
    OnActive Γ α S (t 5) G := by
  intro m Δ f d i p x vp act go
  have h := a.map i
  obtain ⟨_,sel,_⟩ := h.chain.link 4
  have E := (bounds.map i).frame.ground.equality
  have obs := childOfActive sel E act
  have house := (h.chain.inside 5).child (dom.map i).data act
  have inL : Inside Δ (targetSite (f ∘ α)) (f L) x T :=
    ⟨pad house.low (by decide),pad house.live (by decide)⟩
  let P := Child (f (t 5)) x
  have l := Force.addContext Δ P
  have out : Pf (P::Δ) .bot (max d (20*T) + 2^180 + 8*T) := by
    have fresh := comp i l
    refine (dom.map fresh).withImage (d:=max d (20*T)+2^180) (comp a.origin fresh)
      (inL.map l) ?_
    intro r Ξ g j y sx xy ny
    have b := comp fresh j
    have child := carry j (get (u:=P) (d:=512) List.mem_cons_self)
    unfold P at child
    rw [renChild] at child
    obtain ⟨_,xV,ys⟩ := bounds.children b (g x) child
    have yV := ys y (pad xy (by decide))
    have head := a.map b
    refine PairName.withName (d:=d) head.origin head.un (bounds.map b).frame
      (bounds.map b).rise xV yV ?_
    intro r' Θ u o z zV pr
    have c := comp b o
    have link := comp l (comp j o)
    have vp' := carryValid link vp
    have head' := a.map c
    have child' := carry o child
    have xy' := carry o xy
    rw [renChild] at child'
    rw [Decide.Graph.entryEq] at xy'
    have active := GraphTable.insert head'.origin (bounds.map c) (moveTable tab c)
      (u (g p)) child' (pad xy' (by decide)) zV (pad pr (by decide))
    have live := carry o xV.live
    have image := pad (carry o ny) (show 0 ≤ T by decide)
    have ord := PairName.force head'.origin head'.un (pad vp' (by decide))
      live image zV.live (pad pr (by decide))
    have entry' := entryOfActive (Listing.basis head'.origin) vp' zV.live active ord
    exact go link (u y) (pad (carry o sx) (by decide)) (pad xy' (by decide))
      live image entry'
  exact pad (out.inlineProof obs) (by unfold T; omega)

private theorem resolve (a : Head ps Γ α W M L H t B k)
    (bounds : Bounds Γ α S (t 5) δ V) (tab : Table Γ α (t 5) V G) :
    Resolve Γ α S (t 5) G := by
  intro m Δ f d i p x y vp nx ny entry' go
  have D := Listing.basis (comp a.origin i)
  refine pad (openActiveEntry (d:=max d T+3000) D vp entry' ?_) (by unfold T; omega)
  intro l Ξ g j r v z vr rp nv left act vz
  have ij := comp i j
  refine GraphTable.read (d:=d) (bounds.map ij) (moveTable tab ij) act ?_
  intro r' Θ u o first second child link pr nz
  have io := comp ij o
  have jo := comp j o
  have head := a.map io
  obtain ⟨old,lx,ys⟩ := bounds.children io first child
  have ly := ys second link
  have C := Listing.basis head.origin
  have v' := carryValid o vr
  have right := PairName.force head.origin head.un (pad v' (by decide))
    lx.live ly.live (pad nz (by decide)) (pad pr (by decide))
  have same := carryEq o vz
  have left' := carryTr o left
  rw [SetArithmetic.three_map] at left'
  have pair := matchPair C v' (carry jo nx) (carry jo ny) lx.live ly.live
    (pad (carry o nv) (by decide)) (pad nz (by decide)) left' right (pad same (by decide))
  have membership := Decide.childMember C v' (activeOfChild child _ _)
  exact go jo (u r) first second v' (carryEdge o rp) old (pad link (by decide))
    lx.live ly.live (pad membership (by decide)) (pad pair.1 (by decide)) (pad pair.2 (by decide))

theorem withGraph (a : Head ps Γ α W M L H t B k)
    (dom : Collection.Domain Γ α W M L S) (jump : Atomic Γ α S)
    (paid : closedAtInput GraphTable.edge.rule.sentence ∈ Funded.inputs ps)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ G, GraphOn Δ (f ∘ α) (f S) (f (t 5)) G → Pf Δ .bot d) :
    Pf Γ .bot (max d (100*T) + 2^215) := by
  refine pad (withBounds (d:=max d T+256) a dom ?_) (by unfold T; omega)
  intro m Δ f i δ V bounds
  have h := a.map i
  refine GraphTable.withEdge (d:=d) h.origin paid h.un bounds ?_
  intro l Ξ g j G live tab
  have ij := comp i j
  have head := a.map ij
  have nG := pad live (show 0 ≤ 512 by decide)
  have fn := Resolve.singleValued (resolve head (bounds.map j) tab) head.origin (jump.map ij)
  refine go ij G ⟨nG,fn,?_,resolve head (bounds.map j) tab⟩
  exact OnActive.rows (supply head (dom.map ij) (bounds.map j) tab)
    head.origin (jump.map ij) nG

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.SeedTests
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureGraphBuild

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureSeedTrace
section





/-! # A fixed trace, seed and restriction before both selections

Each extension receives the same graph, the image of ℓ, the seed
and its order isomorphism. In particular the test at the selected
measure can use the seed's original bound by the image of ℓ.
-/
set_option pp.maxSteps 1100
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.SeedTests
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename two three)
open Superhuge (bijective subset both)
open GraphKit (depth depth_and depth_ex depth_rename)
open Measure.Pinned (targetSite validAt)
open Force (Pf T Site tr named carry pad comp Bundle)
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {α : Fin 19 → Fin n} {f : Fin n → Fin m} {w : Site n}
  {p J j l u s x y i z W M L H B k : Fin n}
  {ps : List (HF.Formula 5)} {t : Fin 6 → Fin n}

variable {S : Fin n} {ρ : Fin 7 → Fin n}

attribute [local irreducible] Force.tr

open Measure.Seed.Support.Pick (assign)

theorem Trace.fromGraph (paid : ∀ q ∈ Image.filters, q ∈ ps)
    (edge : closedAtInput GraphTable.edge.rule.sentence ∈ Funded.inputs ps)
    (atoms : ∀ {n} {Γ : List (HF.Formula n)} {α : Fin 19 → Fin n} {W M L H t B k S},
      Head ps Γ α W M L H t B k → Collection.Domain Γ α W M L S → Atomic Γ α S)
    (remaining : Remaining ps) : Trace ps := by
  intro n₀ Γ₀ α₀ W₀ M₀ L₀ H₀ t₀ B₀ k₀ a₀ go
  refine pad (a₀.firstCheck (d:=320*T+2^240) ?_) (by decide)
  intro n Γ e₀ i₀ m₀ ck₀ sm₀
  let a := a₀.map i₀
  let α := e₀ ∘ α₀
  let W := e₀ W₀
  let M := e₀ M₀
  let L := e₀ L₀
  let H := e₀ H₀
  let t := e₀ ∘ t₀
  let B := e₀ B₀
  let k := e₀ k₀
  refine pad (Collection.withDomainCut (d:=320*T+2^230) a.origin a.un a.high ?_) (by decide)
  intro m Δ f i S dom
  have b := a.map i
  have A := atoms b dom
  refine pad (withGraph (d:=320*T+2^220) b dom A edge ?_) (by decide)
  intro r Θ g h J graph
  have ih := comp i h
  have dom' := dom.map h
  have A' := A.map h
  refine pad (Image.withSeed (d:=320*T+12010) paid (a.map ih) dom' A' graph ?_) (by decide)
  intro l Ξ u v y s j ny link wit
  have full := comp ih v
  have rows := graph.map v
  refine go (comp i₀ full) (u J) s j (pad rows.live (by decide)) (pad wit.seed (by decide))
    (pad wit.restriction (by decide)) ?_
  intro l' Ψ z e Z D frame
  let ρ := assign (z ∘ slots (u (g (f B))) (u (g (f k))) (u (g (f (t 0)))) (u J) s) Z D
  have ve := comp v e
  have c : TraceFrame ps Ψ (z ∘ u ∘ g ∘ f ∘ α) (z (u (g (f W)))) (z (u (g (f M))))
      (z (u (g (f L)))) (z (u (g (f H)))) (z ∘ u ∘ g ∘ f ∘ t)
      ρ (z j) (z (u (g S))) (z y) :=
    ⟨frame,dom'.map ve,⟨z (u (g (f m₀))),ck₀.map (comp full e),sm₀.map (comp full e)⟩,
      A'.map ve,rows.map e,carry e ny,carry e link,wit.map e⟩
  exact c.tests (remaining c)

theorem Trace.fromSigned (paid : ∀ q ∈ Image.filters, q ∈ ps)
    (edge : closedAtInput GraphTable.edge.rule.sentence ∈ Funded.inputs ps)
    (run : Collection.Cross.Run) (rooms : Collection.Cross.ReadyRooms (Funded.inputs ps))
    (payment : Collection.Payment (Funded.inputs ps)) (remaining : Remaining ps) :
    Trace ps := by
  refine Trace.fromGraph paid edge ?_ remaining
  intro n Γ α W M L H t B k S h dom
  exact atomic run rooms payment h.origin dom

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.SeedTests
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureSeedTrace

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureMovesDown
section



/-! # Downward preservation of the bijection test

The range clause has two witnesses. The first is bounded by its own
membership conjunct before a representative for the second is chosen.
Thus the domain and codomain remain present in the old assignment
at both calls to existential elimination. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Collection
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open GraphKit (depth)
open Force (T pad tr)
open Decide

variable {r : Nat} {B : HF.Formula r} {Ω : List (HF.Formula 1)}
attribute [local irreducible] tr

namespace Cross

open Atoms.EqLogic (memAt)
open private atomicAt from Hub.CodeSiteBuildRows
attribute [local irreducible] memAt

private theorem firstShows (i j : Fin r) (small : depth B ≤ 1000) :
    ShowsMember (andF (.mem i j) B) i j (3*T) := by
  intro n Γ w p σ s v _ yes
  have m := firstAt s.order v (of_decide_eq_true rfl) small yes
  rw [atomicAt] at m
  exact pad m (by decide)

private theorem totalDown (g a b : Fin r) (i j : Fin (r+2)) :
    Down (.all (.imp (.mem 0 a.succ)
      (ex (andF (.mem 0 b.succ.succ) (entry g.succ.succ i j))))) (36*T) := by
  intro n Γ α D S p c σ s pt ns yes
  have guard : Guard (andF (.mem 0 b.succ.succ) (entry g.succ.succ i j)) :=
    guardShows (j:=b.succ) (firstShows (B:=entry g.succ.succ i j) 0 b.succ.succ (of_decide_eq_true rfl)) (by decide)
  exact pad (downAll (downImp (upMem 0 a.succ)
    (downEx guard (downAnd (downMem 0 b.succ.succ) (downEntry g.succ.succ i j)
      (of_decide_eq_true rfl)) (of_decide_eq_true rfl))
      (of_decide_eq_true rfl)) (of_decide_eq_true rfl) s pt ns yes) (by decide)

private def rangeAt (g a b : Fin r) : HF.Formula r :=
  .all (.imp (.mem 0 g.succ) (ex (ex (andF (.mem 1 a.succ.succ.succ)
      (andF (.mem 0 b.succ.succ.succ) (VonNeumannArithmetic.ordered 1 0 2))))))

private theorem rangeDown (g a b : Fin r) : Down (rangeAt g a b) (36*T) := by
  intro n Γ α D S p c σ s pt ns yes
  let O := VonNeumannArithmetic.ordered (1 : Fin (r+3)) 0 2
  let P := andF (.mem 0 b.succ.succ.succ) O
  let Q := andF (.mem 1 a.succ.succ.succ) P
  have hx : Guard (ex Q) :=
    guardShows (j:=a.succ)
      (ShowsMember.existsAt (G:=Q) (i:=(0 : Fin (r+2))) (j:=a.succ.succ)
        (firstShows (B:=P) 1 a.succ.succ.succ (of_decide_eq_true rfl)) (of_decide_eq_true rfl))
      (by decide)
  have hy : Guard Q :=
    guardShows (j:=b.succ.succ)
      (ShowsMember.right (A:=.mem 1 a.succ.succ.succ)
        (firstShows (B:=O) 0 b.succ.succ.succ (of_decide_eq_true rfl)) (of_decide_eq_true rfl))
      (by decide)
  have body : Down Q (34*T) :=
    Down.raise (downAnd (downMem 1 a.succ.succ.succ)
      (downAnd (downMem 0 b.succ.succ.succ) (downOrdered 1 0 2)
        (of_decide_eq_true rfl)) (of_decide_eq_true rfl)) (by decide)
  exact pad (downAll (downImp (upMem 0 g.succ)
    (downEx hx (downEx hy body (of_decide_eq_true rfl)) (of_decide_eq_true rfl))
    (of_decide_eq_true rfl)) (of_decide_eq_true rfl) s pt ns yes) (by decide)

private theorem singleDown (g : Fin r) (i j u v x y : Fin (r+3)) :
    Down (.all (.all (.all (.imp (entry g.succ.succ.succ i j)
      (.imp (entry g.succ.succ.succ u v) (.eq x y)))))) (38*T) := by
  intro n Γ α D S p c σ s pt ns yes
  exact pad (downAll (downAll (downAll
    (downImp (upEntry g.succ.succ.succ i j)
      (downImp (upEntry g.succ.succ.succ u v) (downEq x y) (of_decide_eq_true rfl))
      (of_decide_eq_true rfl)) (of_decide_eq_true rfl)) (of_decide_eq_true rfl))
      (of_decide_eq_true rfl) s pt ns yes) (by decide)

theorem downBijection (g a b : Fin r) : Down (Superhuge.bijective g a b) (39*T) := by
  intro n Γ α D S p c σ s pt ns yes
  exact pad (downAnd
    (downAnd (singleDown g 2 1 2 0 1 0)
      (downAnd (totalDown g a b 1 0) (rangeDown g a b) (of_decide_eq_true rfl))
      (of_decide_eq_true rfl))
    (downAnd (totalDown g b a 0 1) (singleDown g 2 0 1 0 2 1)
      (of_decide_eq_true rfl)) (of_decide_eq_true rfl)
    s pt ns yes) (by decide)

theorem downBij (paid : Payment Ω) : DownBij Ω := by
  intro n Γ α e W M L S a D p c desc q σ live yes
  have s : State Γ α D S := ⟨⟨Ω,W,M,L,paid,e,a⟩,desc,⟨σ 0,live 0⟩⟩
  exact pad (Down.take (downBijection (0 : Fin 3) 1 2) (σ:=σ) (by decide +kernel)
    s q live yes) (by decide)

end Cross

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Collection
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureMovesDown

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteRankCollectionRoomTable
section




/-! # Separation of the two atomic tables at the old level -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Collection.Cross
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_ex depth_rename)
open Order.Compose (Hit Goal done iffF sub)
open Force (Pf K T Site get ap pad carry comp)
open private Line.rename_and Line.rename_comp Line.rename_ex
  from Hub.ClassCost
open private GraphKit.Table.testF from Hub.GraphNameSet
open Greatest.Permutation (pairInj openPair changeFirst)
open Greatest.Permutation.Reverse (pairClosure pairClosureOf)
open Q5Bounds.Choice.SetForcing (atomic)
open Q5Bounds.Choice.SetForcing.Atomic (five mapFive)
open GraphKit.Table (hasF specF specF_depth)
open Measure.Pinned
local notation "op" => VonNeumannArithmetic.ordered
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {φ : HF.Formula 5} {E : Site n}
  {C D L X Y p x y u w : Fin n}

namespace AtomicTable

def lookup (φ : HF.Formula 5) (C D p x y : Fin n) := rename (five p x y C D) φ

def facts (φ : HF.Formula 5) (C D w p x y u : Fin n) : HF.Formula n :=
  andF (op p x u) (andF (op u y w) (lookup φ C D p x y))

def test (φ : HF.Formula 5) (C D w : Fin n) : HF.Formula n :=
  ex (ex (ex (ex (facts φ C.succ.succ.succ.succ D.succ.succ.succ.succ
    w.succ.succ.succ.succ 3 2 1 0))))

def describe (φ : HF.Formula 5) (C D L X : Fin n) : HF.Formula n :=
  .all (iffF (.mem 0 X.succ) (andF (.mem 0 L.succ) (test φ C.succ D.succ 0)))

theorem renameLookup (f : Fin n → Fin m) :
    rename f (lookup φ C D p x y) = lookup φ (f C) (f D) (f p) (f x) (f y) := by
  rw [lookup,Line.rename_comp,mapFive]
  rfl

theorem renameFacts (f : Fin n → Fin m) :
    rename f (facts φ C D w p x y u) = facts φ (f C) (f D) (f w) (f p) (f x) (f y) (f u) := by
  simp only [facts,Line.rename_and,renameLookup]
  rfl

theorem renameTest (f : Fin n → Fin m) :
    rename f (test φ C D w) = test φ (f C) (f D) (f w) := by
  simp only [test,Line.rename_ex,renameFacts]
  rfl

theorem renameDescribe (f : Fin n → Fin m) :
    rename f (describe φ C D L X) = describe φ (f C) (f D) (f L) (f X) := by
  simp only [describe,iffF,Line.rename_and,rename,renameTest]
  rfl

theorem factsSize (s : depth φ ≤ 86) (C D w p x y u : Fin n) :
    depth (facts φ C D w p x y u) ≤ 120 := by
  have a := Decide.Graph.ordDepth p x u
  have b := Decide.Graph.ordDepth u y w
  simp only [facts,depth_and,lookup,depth_rename]
  omega

theorem testSize (s : depth φ ≤ 86) (C D w : Fin n) : depth (test φ C D w) ≤ 160 := by
  have t := factsSize s C.succ.succ.succ.succ D.succ.succ.succ.succ w.succ.succ.succ.succ 3 2 1 0
  simp only [test,depth_ex]
  omega

theorem describeSize (s : depth φ ≤ 86) (C D L X : Fin n) :
    depth (describe φ C D L X) ≤ 190 := by
  have h := testSize s C.succ D.succ 0
  simp only [describe,iffF,depth_and,depth]
  omega

structure Rows (Γ : List (HF.Formula n)) (φ : HF.Formula 5) (C D L X : Fin n) : Prop where
  small : depth φ ≤ 86
  law : Pf Γ (describe φ C D L X) 0

theorem Rows.map (h : Rows Γ φ C D L X) (i : Force.extend f Γ Δ) :
    Rows Δ φ (f C) (f D) (f L) (f X) :=
  ⟨h.small,by rw [← renameDescribe]; exact carry i h.law⟩

theorem Rows.atRow (h : Rows Γ φ C D L X) (w : Fin n) :
    Hit Γ (iffF (.mem w X) (andF (.mem w L) (test φ C D w))) 2 := by
  have p := Hit.mk h.law ((describeSize h.small ..).trans (by decide))
  unfold describe at p
  have q := p.atSlot w
  simp only [iffF,Line.rename_and,rename,renameTest] at q
  exact q

theorem Rows.subset (h : Rows Γ φ C D L X) : Pf Γ (sub X L) 96 := by
  have i := Order.added (.mem 0 X.succ) Γ
  have t := (((h.map i).atRow 0).left.ap (get (d:=0) List.mem_cons_self)).left.pf
  exact pad ((done t).imp.all (of_decide_eq_true rfl)) (by decide)

theorem Rows.put (h : Rows Γ φ C D L X) (l : Pf Γ (.mem w L) e)
    (a : Pf Γ (op p x u) d) (b : Pf Γ (op u y w) d)
    (t : Pf Γ (lookup φ C D p x y) d) :
    Pf Γ (.mem w X) (max d e+512) := by
  have g : Goal Γ (facts φ C D w p x y u) (d+48) :=
    ((done a).leftRight ((done b).leftRight (done t))).raise (by omega)
  have r : Goal Γ (test φ C D w) (d+96) := by
    unfold test
    refine Goal.witness (d:=d+84) p ?_
    rw [Line.rename_ex]
    refine Goal.witness (d:=d+72) x ?_
    simp only [Line.rename_ex]
    refine Goal.witness (d:=d+60) y ?_
    rw [Line.rename_ex]
    refine Goal.witness (d:=d+48) u ?_
    simp only [renameFacts]
    exact g
  have z := (h.atRow w).right
  exact pad (ap z.pf (((done l).leftRight r) z.assume.size)) (by omega)

theorem withRows (ready : GroundRules.Ready Γ rules) (C D L : Fin n)
    (s : depth φ ≤ 86) {sz : depth (GraphKit.Table.testF φ) ≤ 1000}
    (use : GroundRules.Rule.separate (GraphKit.Table.testF φ) (by decide) sz ∈ rules)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ X, Rows Δ φ (f C) (f D) (f L) X → Pf Δ .bot d) :
    Pf Γ .bot (d+160) := by
  let P := describe φ C.succ D.succ L.succ 0
  have small : depth (ex P) ≤ 430 := by
    have a : depth P ≤ 190 := describeSize s ..
    rw [depth_ex]; omega
  have t : Pf Γ (ex P) 6 := by
    have h := ready.separate use L (two C D)
    change Pf Γ (rename (Fin.cases L (two C D)) (PathSeparate.schema (test φ 1 2 0))) _ at h
    simp only [PathSeparate.schema,Line.rename_ex,Line.rename_and,rename,renameTest] at h
    exact h
  have r := go (Order.added P Γ) 0 ⟨s,get List.mem_cons_self⟩
  exact pad (t.exE (q:=.bot) r (Order.room small) (of_decide_eq_true rfl)) (by omega)

end AtomicTable
end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Collection.Cross
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteRankCollectionRoomTable

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteRankCollectionRoomRead
section


/-! # Decoding a separated atomic row -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Collection.Cross
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_ex depth_rename)
open Order.Compose (Hit Goal done iffF sub)
open Force (Pf K T Site get ap pad carry comp)
open private Line.rename_and Line.rename_comp Line.rename_ex
  from Hub.ClassCost
open private GraphKit.Table.testF from Hub.GraphNameSet
open Greatest.Permutation (pairInj openPair changeFirst)
open Greatest.Permutation.Reverse (pairClosure pairClosureOf)
open Q5Bounds.Choice.SetForcing (atomic)
open Q5Bounds.Choice.SetForcing.Atomic (five mapFive)
open GraphKit.Table (hasF specF specF_depth)
open Measure.Pinned
local notation "op" => VonNeumannArithmetic.ordered
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {φ : HF.Formula 5} {E : Site n}
  {C D L X Y p x y u w : Fin n}

namespace AtomicTable
open Greatest.Permutation (openAt)

private theorem decode {a b c v : Fin n} (s : depth φ ≤ 86) (E : Order.EqEnv Γ)
    (t : Pf Γ (facts φ C D w a b c v) 0) (px : Pf Γ (op p x u) 24)
    (uy : Pf Γ (op u y w) 24) : Pf Γ (lookup φ C D p x y) 18000 := by
  have h := Hit.mk t ((factsSize s ..).trans (by decide))
  unfold facts at h
  obtain ⟨vu,cy⟩ := pairInj E h.right.left.pf uy
  have first : Pf Γ (op a b u) 13000 :=
    pad (changeFirst E (op 1 2 0) (by decide) (two a b) vu h.left.pf) (by decide)
  obtain ⟨ap₁,bx⟩ := pairInj E first px
  have all : ∀ j, Pf Γ (.eq (five a b c C D j) (five p x y C D j)) 14000 :=
    Fin.cases (pad ap₁ (by decide)) (Fin.cases (pad bx (by decide))
      (Fin.cases (pad cy (by decide)) (fun k => pad (E.refl (two C D k)) (by decide))))
  exact pad (ap (E.substitute φ (s.trans (by decide)) _ _ all) h.right.right.pf) (by omega)

private theorem evaluate (s : depth φ ≤ 86) (E : Order.EqEnv Γ)
    (t : Pf Γ (test φ C D w) 51) (px : Pf Γ (op p x u) 24)
    (uy : Pf Γ (op u y w) 24) : Pf Γ (lookup φ C D p x y) 18500 := by
  have sz : depth (lookup φ C D p x y) ≤ 4000 := (depth_rename ..).le.trans (s.trans (by decide))
  have fs := factsSize s C.succ.succ.succ.succ D.succ.succ.succ.succ w.succ.succ.succ.succ 3 2 1 0
  unfold test at t
  refine pad (openPair (Q:=lookup φ C D p x y) (e:=18096) t
    (by rw [depth_ex,depth_ex]; omega) sz ?_) (by decide)
  intro Δ i t₁
  rw [renameLookup]
  refine openPair (e:=18000) t₁ (fs.trans (by decide))
    ((depth_rename ..).le.trans (s.trans (by decide))) ?_
  intro Θ j t₂
  rw [renameLookup]
  have k := comp i j
  exact decode (u:=u.succ.succ.succ.succ) s (E.map k) t₂ (carry k px) (carry k uy)

theorem Rows.read (h : Rows Γ φ C D L X) (E : Order.EqEnv Γ)
    (inTable : Pf Γ (hasF X p x y) 0) : Pf Γ (lookup φ C D p x y) 19000 := by
  have sz : depth (lookup φ C D p x y) ≤ 5000 :=
    (depth_rename ..).le.trans (h.small.trans (by decide))
  refine pad (openAt (Q:=lookup φ C D p x y) (e:=18548) inTable
    (of_decide_eq_true rfl) sz ?_) (by decide)
  intro Δ i a
  rw [renameLookup]
  have ha := Hit.mk a (by exact of_decide_eq_true rfl)
  refine openAt (e:=18500) ha.right.pf (of_decide_eq_true rfl)
    ((depth_rename ..).le.trans (h.small.trans (by decide))) ?_
  intro Θ j b
  rw [renameLookup]
  have hb := Hit.mk b (by exact of_decide_eq_true rfl)
  have k := comp i j
  have row := (((h.map k).atRow 0).left.ap hb.right.pf).right
  exact evaluate (w:=0) (u:=1) h.small (E.map k) row.pf (carry j ha.left.pf) hb.left.pf

end AtomicTable
end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Collection.Cross
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteRankCollectionRoomRead

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteRankCollectionRoomSpec
section


/-! # Every triple of a condition and two names fits in the old level -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Collection.Cross
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_ex depth_rename)
open Order.Compose (Hit Goal done iffF sub)
open Force (Pf K T Site get ap pad carry comp)
open private Line.rename_and Line.rename_comp Line.rename_ex
  from Hub.ClassCost
open private GraphKit.Table.testF from Hub.GraphNameSet
open Greatest.Permutation (pairInj openPair changeFirst)
open Greatest.Permutation.Reverse (pairClosure pairClosureOf)
open Q5Bounds.Choice.SetForcing (atomic)
open Q5Bounds.Choice.SetForcing.Atomic (five mapFive)
open GraphKit.Table (hasF specF specF_depth)
open Measure.Pinned
local notation "op" => VonNeumannArithmetic.ordered
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {φ : HF.Formula 5} {E : Site n}
  {C D L X Y p x y u w : Fin n}

namespace AtomicTable
open Greatest.Permutation (openAt)

structure Bounds (Γ : List (HF.Formula n)) (E : Site n) (L : Fin n) : Prop where
  eqs : Order.EqEnv Γ
  pair : Order.pairLaw n ∈ Γ
  closed : Pf Γ (pairClosure L) (2^234)
  carrier : Pf Γ (sub E.carrier L) (2^234)
  order : Pf Γ (sub E.order L) (2^234)
  names : Pf Γ (sub E.names L) (2^234)

theorem Bounds.map (a : Bounds Γ E L) (i : Force.extend f Γ Δ) :
    Bounds Δ (E.map f) (f L) :=
  ⟨a.eqs.map i,Decide.Graph.carryPair i a.pair,carry i a.closed,
    carry i a.carrier,carry i a.order,carry i a.names⟩

theorem close (h : Pf Γ (pairClosure L) (2^234)) (o : Pf Γ (op x y w) 0)
    (l : Pf Γ (.mem x L) (2^234+8)) (r : Pf Γ (.mem y L) (2^234+8)) :
    Pf Γ (.mem w L) (2^234+10) := by
  have a : Hit Γ (pairClosure L) (2^234) := ⟨h,of_decide_eq_true rfl⟩
  have b : Hit Γ ((op x y w).imp ((HF.Formula.mem x L).imp
      ((HF.Formula.mem y L).imp (.mem w L)))) (2^234+6) :=
    ((a.atSlot x).atSlot y).atSlot w
  exact (((b.ap o).ap l).ap r).pf

private theorem bound (a : Pf Γ (sub X L) (2^234)) (i : Pf Γ (.mem x X) 0) :
    Pf Γ (.mem x L) (2^234+8) := by
  have t : Hit Γ (sub X L) (2^234) := ⟨a,of_decide_eq_true rfl⟩
  exact pad ((t.atSlot x).ap i).pf (by decide)

private theorem triple (h : Bounds Γ E L) (px : Pf Γ (op p x u) 0)
    (uy : Pf Γ (op u y w) 0) (vp : Pf Γ (.mem p E.carrier) 0)
    (vx : Pf Γ (.mem x E.names) 0) (vy : Pf Γ (.mem y E.names) 0) :
    Pf Γ (.mem w L) (2^234+12) := by
  have l := close h.closed px (bound h.carrier vp) (bound h.names vx)
  have r := bound h.names vy
  have a : Hit Γ (pairClosure L) (2^234) := ⟨h.closed,of_decide_eq_true rfl⟩
  have b : Hit Γ ((op u y w).imp ((HF.Formula.mem u L).imp
      ((HF.Formula.mem y L).imp (.mem w L)))) (2^234+6) :=
    ((a.atSlot u).atSlot y).atSlot w
  exact (((b.ap uy).ap l).ap r).pf

private theorem insert (a : Bounds Γ E L) (h : Rows Γ φ E.carrier E.order L X)
    (vp : Pf Γ (.mem p E.carrier) 0) (vx : Pf Γ (.mem x E.names) 0)
    (vy : Pf Γ (.mem y E.names) 0) (t : Pf Γ (lookup φ E.carrier E.order p x y) 0) :
    Pf Γ (hasF X p x y) (2^234+1000) := by
  refine pad (openAt (Q:=hasF X p x y) (e:=2^234+648)
    (Order.makePairs a.pair p x) (of_decide_eq_true rfl) (of_decide_eq_true rfl) ?_) (by decide)
  intro Δ i px
  refine openAt (Q:=hasF X.succ p.succ x.succ y.succ) (e:=2^234+600) (Order.makePairs (a.map i).pair 0 y.succ)
    (of_decide_eq_true rfl) (of_decide_eq_true rfl) ?_
  intro Θ j uy
  have k := comp i j
  have l := triple (p:=p.succ.succ) (x:=x.succ.succ) (y:=y.succ.succ) (u:=1) (w:=0)
    (a.map k) (carry j px) uy (carry k vp) (carry k vx) (carry k vy)
  have q := carry k t
  rw [renameLookup] at q
  have m := (h.map k).put (w:=0) (u:=1) (p:=p.succ.succ) (x:=x.succ.succ) (y:=y.succ.succ)
    (d:=0) l (carry j px) uy q
  change Pf Θ (hasF X.succ.succ p.succ.succ x.succ.succ y.succ.succ) _
  have g : Goal Θ (entry X.succ.succ 1 y.succ.succ) (2^234+560) := by
    refine Goal.witness (d:=2^234+548) 0 ?_
    exact (done uy).leftRight (done m)
  have z : Goal Θ (hasF X.succ.succ p.succ.succ x.succ.succ y.succ.succ) (2^234+596) := by
    refine Goal.witness (d:=2^234+584) 1 ?_
    exact (done (carry j px)).leftRight g
  exact z.raise (by decide) (of_decide_eq_true rfl)

private theorem iffTable (a : Bounds Γ E L) (h : Rows Γ φ E.carrier E.order L X)
    (vp : Pf Γ (.mem p E.carrier) 0) (vx : Pf Γ (.mem x E.names) 0)
    (vy : Pf Γ (.mem y E.names) 0) :
    Goal Γ (iffF (hasF X p x y) (lookup φ E.carrier E.order p x y)) (2^234+1040) := by
  have i := Force.addContext Γ (hasF X p x y)
  have j := Force.addContext Γ (lookup φ E.carrier E.order p x y)
  have l := (h.map i).read (p:=p) (x:=x) (y:=y) (a.map i).eqs (get List.mem_cons_self)
  have r := insert (p:=p) (x:=x) (y:=y) (a.map j) (h.map j) (carry j vp)
    (carry j vx) (carry j vy) (get List.mem_cons_self)
  exact ((done l).imp.leftRight (done r).imp).raise (by decide)

theorem Rows.spec (h : Rows Γ φ E.carrier E.order L X) (a : Bounds Γ E L) :
    Pf Γ (Signed.spec φ E X) (2^235) := by
  have s : depth (Signed.spec φ E X) ≤ 430 := by
    have z := h.small
    rw [Signed.spec,depth_rename,specF_depth]
    omega
  suffices g : Goal Γ (Signed.spec φ E X) (2^235) from g s
  let P := HF.Formula.mem 0 E.carrier.succ
  let Q := HF.Formula.mem 0 E.names.succ.succ
  let R := HF.Formula.mem 0 E.names.succ.succ.succ
  have i := Order.added P Γ
  have j := Order.added Q (P :: Γ.map (rename Fin.succ))
  have k := Order.added R (Q :: (P :: Γ.map (rename Fin.succ)).map (rename Fin.succ))
  have t := comp i (comp j k)
  have r := iffTable (p:=2) (x:=1) (y:=0) (a.map t) (h.map t)
    (get (.tail _ (.tail _ List.mem_cons_self))) (get (.tail _ List.mem_cons_self))
    (get List.mem_cons_self)
  simp only [Signed.spec,specF,Superhuge.both,Line.rename_and,rename,Line.rename_comp,mapFive]
  exact r.imp.all.imp.all.imp.all.raise (by decide)

end AtomicTable
end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Collection.Cross
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteRankCollectionRoomSpec

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteRankCollectionRoomBounds
section



/-! # The three old site components are subsets of the separating level -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Collection.Cross
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_ex depth_rename)
open Order.Compose (Hit Goal done iffF sub)
open Force (Pf K T Site get ap pad carry comp)
open private Line.rename_and Line.rename_comp Line.rename_ex
  from Hub.ClassCost
open private GraphKit.Table.testF from Hub.GraphNameSet
open Greatest.Permutation (pairInj openPair changeFirst)
open Greatest.Permutation.Reverse (pairClosure pairClosureOf)
open Q5Bounds.Choice.SetForcing (atomic)
open Q5Bounds.Choice.SetForcing.Atomic (five mapFive)
open GraphKit.Table (hasF specF specF_depth)
open Measure.Pinned
local notation "op" => VonNeumannArithmetic.ordered
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {φ : HF.Formula 5} {E : Site n}
  {C D L X Y p x y u w : Fin n}

namespace AtomicTable
open Order.Compose (memOfIn)
open GraphKit.Orders (edgeF)
open Prepared.Bearing.HeadSite (expanded)
open private Prepared.Bearing.HeadSite.Five.inRank
  from Hub.CodeSiteChooseFire
open private Decide.NameChild.atName Decide.NameChild.eligible
  from Hub.CodeFamilyCleanValue
open private Order.spec from Hub.CodeSetOrderPairs
open private setupLaws from Hub.CodeSearchProject
variable {Ω : List (HF.Formula 1)} {α : Fin 19 → Fin n}
  {W M S b : Fin n}

private theorem carrierBound (a : Domain Γ α W M L S) : Pf Γ (sub (α 3) L) (2^234) := by
  have k := a.map (Order.added (.mem 0 (α 3).succ) Γ)
  have l := Prepared.Bearing.HeadSite.Five.inRank (D:=(α 3).succ) (s:=(α 9).succ) (y:=0)
    (pad k.carrier (by decide)) (get List.mem_cons_self)
  have v := memOfIn k.data.low.layer.unif k.data.low.lev l
  exact pad ((done v).imp.all (of_decide_eq_true rfl)) (by decide)

private theorem namesBound (a : Domain Γ α W M L S) : Pf Γ (sub S L) (2^234) := by
  have k := a.map (Order.added (.mem 0 S.succ) Γ)
  have l := (Decide.NameChild.atName k.namesAt 0).left.ap (get (d:=0) List.mem_cons_self)
  have v := memOfIn k.data.low.layer.unif k.data.low.lev l.left.pf
  exact pad ((done v).imp.all (of_decide_eq_true rfl)) (by decide)

private theorem edgeIn (a : Decide.CheckRank.Frame Γ b L) (c : Pf Γ (pairClosure L) (2^222))
    (r : Pf Γ (rename (two w b) edgeF) 155) : Pf Γ (.mem w L) (2^222+106) := by
  rw [Order.renameEdge] at r
  let q := Order.body b w
  have t := Hit.mk r ((Order.bodyDepth b w).trans (by decide))
  have k := comp (Order.added (ex q) Γ) (Order.added q _)
  have v := t.opened.opened
  have u := a.map k
  have i := memOfIn u.layer.unif u.lev (Hierarchy.FirstHead.inFirst v.right.left.pf)
  have j := memOfIn u.layer.unif u.lev (Hierarchy.FirstHead.inFirst v.right.right.pf)
  have h : Hit _ (pairClosure L.succ.succ) (2^222) := ⟨carry k c,of_decide_eq_true rfl⟩
  have z : Hit _ ((op 1 0 w.succ.succ).imp ((HF.Formula.mem 1 L.succ.succ).imp
      ((HF.Formula.mem 0 L.succ.succ).imp (.mem w.succ.succ L.succ.succ)))) (2^222+6) :=
    ((h.atSlot 1).atSlot 0).atSlot w.succ.succ
  have l := (((z.ap v.left.pf).ap i).ap j).pf
  have m := t.opened.pf.exE (q:=.mem w.succ L.succ) l
    (Order.room t.opened.size) (of_decide_eq_true rfl)
  exact pad (t.pf.exE (q:=.mem w L) m (Order.room t.size) (of_decide_eq_true rfl)) (by decide)

private theorem orderBound (a : Decide.CheckRank.Frame Γ b L)
    (c : Pf Γ (pairClosure L) (2^220+80)) (desc : Pf Γ (Order.describes edgeF D b) 0) :
    Pf Γ (sub D L) (2^234) := by
  have k := Order.added (.mem 0 D.succ) Γ
  have h := carry k desc
  rw [Order.describes,Line.rename_comp,SetArithmetic.two_map] at h
  have l := (Order.spec (P:=edgeF) (C:=D.succ) (s:=b.succ)
    (pad h (by decide)) 0 GraphKit.Orders.dep_edge).1
  have t := edgeIn (w:=0) (a.map k) (pad (carry k c) (by decide))
    (ap l (get (d:=0) List.mem_cons_self))
  exact pad ((done t).imp.all (of_decide_eq_true rfl)) (by decide)

theorem bounds (e : Force.extend α (expanded (target (site Ω))) Γ)
    (a : Domain Γ α W M L S) (desc : Pf Γ (Order.describes edgeF D (α 9)) 0) :
    Bounds Γ (sourceSite α D S) L := by
  let Λ := Prepared.Bearing.HeadSite.Five.initial (site Ω)
  have laws := (setupLaws Λ).map (comp (Select.headExtension (setupTheory Λ)) e)
  have c := pairClosureOf a.data.low laws.pair (Decide.NumberCases.obtainZero laws.nums.seed)
  exact ⟨a.data.low.ground.equality,laws.pair,pad c (by decide),
    carrierBound a,orderBound a.data.low c desc,namesBound a⟩

end AtomicTable
end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Collection.Cross
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteRankCollectionRoomBounds

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteRankCollectionRoomLinked
section



/-! # Both separation tables and their two images in a common extension -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Collection.Cross
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_ex depth_rename)
open Order.Compose (Hit Goal done iffF sub)
open Force (Pf K T Site get ap pad carry comp)
open private Line.rename_and Line.rename_comp Line.rename_ex
  from Hub.ClassCost
open private GraphKit.Table.testF from Hub.GraphNameSet
open Greatest.Permutation (pairInj openPair changeFirst)
open Greatest.Permutation.Reverse (pairClosure pairClosureOf)
open Q5Bounds.Choice.SetForcing (atomic)
open Q5Bounds.Choice.SetForcing.Atomic (five mapFive)
open GraphKit.Table (hasF specF specF_depth)
open Measure.Pinned
local notation "op" => VonNeumannArithmetic.ordered
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {φ : HF.Formula 5} {E : Site n}
  {C D L X Y p x y u w : Fin n}

open Q5Bounds.DoughertyJech.Embeddings
open GraphKit.Orders (edgeF)
open Prepared.Bearing.HeadSite (expanded)
variable {Ω : List (HF.Formula 1)} {α : Fin 19 → Fin n}
  {W M S H U V b Z : Fin n}

namespace AtomicTable

theorem inBox
    (all : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
       ∀ X, Pf Δ (Relations.subF (f L) X) 96 → Pf Δ (.mem X (f U)) (10*T))
    (h : Pf Γ (sub X L) (2^234)) : Pf Γ (.mem X U) (11*T) := by
  have k := all (Force.addContext Γ (sub X L)) X (get List.mem_cons_self)
  exact pad (k.inlineProof h) (by decide)

private theorem withTarget (s : Signed.Scope Γ b H U V (10*T))
    (x : Pf Γ (.mem X U) (10*T))
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ Z, Pf Δ (entry (f b) (f X) Z) 0 → Pf Δ .bot d) :
    Pf Γ .bot (max d (10*T)+64) := by
  have t := Signed.belowImage s.tags.down s.linked x
  have r := go (Order.added (entry b.succ X.succ 0) Γ) 0 (get List.mem_cons_self)
  exact pad (t.exE (q:=.bot) r (of_decide_eq_true rfl) (of_decide_eq_true rfl)) (by omega)

theorem withTables (ready : GroundRules.Ready Γ rules) (C D : Fin n)
    (s : Signed.Scope Γ b H U V (10*T))
    (all : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
       ∀ X, Pf Δ (Relations.subF (f L) X) 96 → Pf Δ (.mem X (f U)) (10*T))
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ X Y Z W, Rows Δ atomic.equal (f C) (f D) (f L) X →
      Rows Δ atomic.member (f C) (f D) (f L) Y →
      Pf Δ (.mem X (f U)) (11*T) → Pf Δ (.mem Y (f U)) (11*T) →
      Pf Δ (entry (f b) X Z) (11*T) → Pf Δ (entry (f b) Y W) (11*T) →
      Pf Δ .bot d) : Pf Γ .bot (max d (11*T) + T) := by
  have eqs : depth atomic.equal ≤ 86 := by
    have t := GraphKit.Table.equal_depth
    rw [specF_depth] at t
    omega
  have mem : depth atomic.member ≤ 86 := by
    have t := GraphKit.Table.member_depth
    rw [specF_depth] at t
    omega
  have er : Paid.equality ∈ rules := .tail _ (.tail _ (.tail _ (.tail _ (.head _))))
  have mr : Paid.membership ∈ rules := .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
  refine pad (withRows (d:=max d (10*T)+288) ready C D L eqs
    (sz:=(testSize (n:=3) eqs 1 2 0).trans (by decide)) er ?_) (by unfold T; omega)
  intro m Δ f i X ex
  refine withRows (d:=max d (10*T)+128) (ready.map i) (f C) (f D) (f L) mem
    (sz:=(testSize (n:=3) mem 1 2 0).trans (by decide)) mr ?_
  intro l Θ g j Y my
  have k := comp i j
  have lx := all k (g X) (ex.map j).subset
  have ly := all k Y my.subset
  refine pad (withTarget (d:=max d (10*T)+64) (s.map k) lx ?_) (by omega)
  intro o Ξ p r Z xz
  refine withTarget (d:=d) (s.map (comp k r)) (X:=p Y) (carry r ly) ?_
  intro a Φ q t W yw
  have z := comp r t
  exact go (comp k z) (q (p (g X))) (q (p Y)) (q Z) W (ex.map (comp j z)) (my.map z)
    (pad (carry z lx) (by decide)) (pad (carry z ly) (by decide))
    (pad (carry t xz) (by decide)) (pad yw (by decide))

end AtomicTable
end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Collection.Cross
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteRankCollectionRoomLinked

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteRankCollectionRooms
section



/-! # Linked signed computations on the two orders -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Collection.Cross
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_ex depth_rename)
open Order.Compose (Hit Goal done iffF sub)
open Force (Pf K T Site get ap pad carry comp)
open private Line.rename_and Line.rename_comp Line.rename_ex
  from Hub.ClassCost
open private GraphKit.Table.testF from Hub.GraphNameSet
open Greatest.Permutation (pairInj openPair changeFirst)
open Greatest.Permutation.Reverse (pairClosure pairClosureOf)
open Q5Bounds.Choice.SetForcing (atomic)
open Q5Bounds.Choice.SetForcing.Atomic (five mapFive)
open GraphKit.Table (hasF specF specF_depth)
open Measure.Pinned
local notation "op" => VonNeumannArithmetic.ordered
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {φ : HF.Formula 5} {E : Site n}
  {C D L X Y p x y u w : Fin n}

open Q5Bounds.DoughertyJech.Embeddings
open GraphKit.Orders (edgeF)
open Prepared.Bearing.HeadSite (expanded)
variable {Ω : List (HF.Formula 1)} {α : Fin 19 → Fin n}
  {W M S H U V b Z : Fin n}

abbrev roomHeight := 11*T+30+(122+2*2^16)+747
theorem withRooms (e : Force.extend α (expanded (target (site Ω))) Γ)
    (paid : Payment Ω) (a : Domain Γ α W M L S) (desc : Pf Γ (Order.describes edgeF D (α 9)) 0)
    (u : Signed.Scope Γ (α 5) H U V (10*T))
    (all : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
       ∀ X, Pf Δ (Relations.subF (f L) X) 96 → Pf Δ (.mem X (f U)) (10*T))
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ X Y Z W,
      Signed.Room Δ ((sourceSite α D S).map f) (f U) X Y roomHeight →
      Signed.Room Δ ((targetSite α).map f) (f V) Z W roomHeight →
      Pf Δ (.mem (f (α 3)) (f U)) (11*T) → Pf Δ (.mem (f D) (f U)) (11*T) →
      Pf Δ (.mem (f S) (f U)) (11*T) → Pf Δ (.mem X (f U)) (11*T) → Pf Δ (.mem Y (f U)) (11*T) →
      Pf Δ (entry (f (α 5)) (f (α 3)) (f ((targetSite α).carrier))) (11*T) →
      Pf Δ (entry (f (α 5)) (f D) (f ((targetSite α).order))) (11*T) →
      Pf Δ (entry (f (α 5)) (f S) (f ((targetSite α).names))) (11*T) →
      Pf Δ (entry (f (α 5)) X Z) (11*T) → Pf Δ (entry (f (α 5)) Y W) (11*T) →
      Pf Δ .bot d) : Pf Γ .bot (max d (11*T) + T) := by
  have h := AtomicTable.bounds e a desc
  have c := AtomicTable.inBox all h.carrier
  have r := AtomicTable.inBox all h.order
  have s := AtomicTable.inBox all h.names
  have cc := carrierImage e
  have dd := orderImage e (x:=D) (pad desc (by decide))
  have ss := namesImage e (x:=S) (pad a.namesAt (by decide))
  refine AtomicTable.withTables (paidAt e paid) (α 3) D u all ?_
  intro m Δ f i X Y Z Q eqRow memRow lx ly xz yq
  have v := (u.map i).grow (d:=11*T) (by decide)
  have b := h.map i
  have ex : Pf Δ (Signed.spec atomic.equal ((sourceSite α D S).map f) X) (11*T) :=
    pad (eqRow.spec b) (by decide)
  have my : Pf Δ (Signed.spec atomic.member ((sourceSite α D S).map f) Y) (11*T) :=
    pad (memRow.spec b) (by decide)
  have l : T+635 ≤ 11*T := by decide
  obtain ⟨left,right⟩ := v.tags.rooms (E:=(sourceSite α D S).map f) (F:=(targetSite α).map f)
    (X:=X) (Y:=Y) (Z:=Z) (W:=Q) (by decide) v.small v.linked
    (pad (carry i cc) l) (pad (carry i dd) l) (pad (carry i ss) l)
    xz yq v.left.ok (carry i c) (carry i r) (carry i s) lx ly ex my
  exact go i X Y Z Q left right (carry i c) (carry i r) (carry i s) lx ly
    (pad (carry i cc) l) (pad (carry i dd) l) (pad (carry i ss) l) xz yq

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Collection.Cross
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteRankCollectionRooms

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteRankCollectionLevelsBase
section



noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Collection.Cross
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename two)
open GraphKit (depth closedF)
open Order.Compose (Hit Goal done level)
open Force (Pf T get ap pad carry comp)
open Measure.Pinned
open Prepared.Bearing.HeadSite (expanded graphSlots)
open Q5Bounds.DoughertyJech.Embeddings
open private Line.rename_and Line.rename_comp from Hub.ClassCost
open private Union.opening from Hub.CodeSiteRankUnionProjectionRow
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {Ω : List (HF.Formula 1)} {α : Fin 19 → Fin n}
  {U V W M H L S x y z t e : Fin n}

structure Levels (Γ : List (HF.Formula n)) (e L H U V : Fin n) : Prop where
  box : Signed.Absolute.Box Γ H T
  left : Signed.Absolute.Box Γ U T
  witness : ∃ Y, Pf Γ (entry e H Y) T
  linked : Pf Γ (entry e U V) T
  small : Pf Γ (.mem U H) T
  subs : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ X, Pf Δ (Relations.subF (f U) X) 96 → Pf Δ (.mem X (f H)) T
  lift : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ X, Pf Δ (Relations.subF (f L) X) 96 → Pf Δ (.mem X (f U)) T
end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Collection.Cross
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteRankCollectionLevelsBase

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteRankCollectionFlags
section





/-! The two truth markers are the empty set and its ordered self-pair.
Both lie below the critical rank, so the graph fixes each marker. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Collection.Cross
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename two)
open GraphKit (depth)
open Order.Compose (Hit renLevel renReg)
open Force (Pf T get ap pad carry comp)
open Decide
open Measure.Pinned
open Prepared.Bearing.HeadSite (expanded graphSlots)
open Atoms.Equation (openOne)
open private Line.rename_comp from Hub.ClassCost
open private Prepared.Bearing.HeadSite.Five.Arrows Prepared.Bearing.HeadSite.Five.arrows
    Prepared.Bearing.HeadSite.Five.fixes Prepared.Bearing.HeadSite.Five.Arrows.fixed
  from Hub.CodeSiteChooseFire
open private setupLaws from Hub.CodeSearchProject
open private Hierarchy.FirstHead.CheckLow.Build.emptySub
  from Hub.ForcingCheckLowRules
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {Ω : List (HF.Formula 1)} {α : Fin 19 → Fin n}
  {U V W M H L S x z t : Fin n}

private theorem fixedAt (e : Force.extend α (expanded (target (site Ω))) Γ)
    (h : Pf Γ (.mem x (α 12)) (2^122)) : Pf Γ (entry (α 5) x x) (8*T) := by
  have k := carry e (Prepared.Bearing.HeadSite.full _)
  rw [Line.rename_comp] at k
  let P := rename (α ∘ graphSlots) Prepared.Bearing.matrix
  have a := Prepared.Bearing.HeadSite.Five.arrows (j:=α ∘ graphSlots)
    (get (Γ:=P :: Γ) List.mem_cons_self)
  have r : Pf Γ (Prepared.Bearing.HeadSite.Five.fixes (α 5) (α 12)) (24+512) :=
    (Prepared.Bearing.HeadSite.Five.Arrows.fixed a).inlineProof k
  have g := Hit.mk r (show depth (Prepared.Bearing.HeadSite.Five.fixes (α 5) (α 12)) ≤ 430
    from of_decide_eq_true rfl)
  exact pad ((g.atSlot x).ap h).pf (by decide)

private theorem fixedBits (e : Force.extend α (expanded (target (site Ω))) Γ)
    (a : Domain Γ α W M L S) (h : Pf Γ (empty z) 0) (p : Pf Γ (VonNeumannArithmetic.ordered z z t) 0) :
    Pf Γ (entry (α 5) z z) (8*T) ∧ Pf Γ (entry (α 5) t t) (8*T) := by
  have r := carry e (bounds _).lower
  have l := carry e (bounds _).levelAt
  rw [renReg] at r
  rw [renLevel] at l
  have k := a.data.low.ground
  have base := CheckRank.emptyIn k r l (pad h (by decide))
  have tag := CheckRank.tagIn (d:=2^121) k (pad r (by decide)) (pad l (by decide))
    (pad base (by decide)) (pad (Graph.tagIntro h p) (by decide))
  exact ⟨fixedAt e (pad base (by decide)),fixedAt e (pad tag (by decide))⟩

private theorem pairFlag (A : Order.EqEnv Γ) (p : Pf Γ (VonNeumannArithmetic.ordered z z t) 0) :
    Pf Γ (Signed.flag t true) (8*T) := by
  refine pad (Greatest.Permutation.byParts (Q:=Signed.flag t true) (e:=120) p
    (of_decide_eq_true rfl) ?_) (by decide)
  intro m Δ f i r s v
  have h := (A.map i).rightMem v.outer
  let P := empty (f t)
  have base : Pf (P :: Δ) P 0 := get List.mem_cons_self
  have u := Hit.mk base
    (show depth P ≤ 430 from of_decide_eq_true rfl)
  exact pad ((u.atSlot s).ap (Order.extra P h)).pf.impI (by decide)

theorem withTags (e : Force.extend α (expanded (target (site Ω))) Γ)
    (a : Domain Γ α W M L S) (b : Levels Γ (α 5) L H U V)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      Signed.Tags Δ (f (α 5)) (f H) (8*T) → Pf Δ .bot d) :
    Pf Γ .bot (d+2000) := by
  let Ξ := full (Joint.augment (baseList (site Ω)))
  let Λ := withCollection (Operation.base Ξ)
  have k := (setupLaws Λ).map (comp (Select.headExtension (setupTheory Λ)) e)
  refine pad (openOne (q:=.bot) (e:=d+800) (NumberCases.obtainZero k.nums.seed)
    (of_decide_eq_true rfl) (of_decide_eq_true rfl) ?_) (by omega)
  intro Θ i z
  refine pad (openOne (q:=.bot) (e:=d) (Order.makePairs (k.map i).pair 0 0)
    (of_decide_eq_true rfl) (of_decide_eq_true rfl) ?_) (by omega)
  intro Ψ j t
  have r := comp i j
  have l := comp e r
  have u : Pf Ψ (empty 1) 0 := carry j z
  have p : Pf Ψ (VonNeumannArithmetic.ordered 1 1 0) 0 := t
  obtain ⟨y,hy⟩ := b.witness
  have down : Pf Ψ (Measure.Pinned.downward (α 5).succ.succ) 192 :=
    carry l (Measure.Pinned.downwardAt _)
  have box := b.box.map r
  refine go r ⟨(Measure.Pinned.registryAt _).map l,box.grow (by decide),by decide,
    (k.map r).pair,⟨y.succ.succ,pad (carry r hy) (by decide)⟩,pad down (by decide),?_⟩
  have zero := b.subs r 1 (pad (Hierarchy.FirstHead.CheckLow.Build.emptySub
    (pad u (by decide)) U.succ.succ) (by decide))
  have one := box.pair zero zero (pad p (by decide))
  obtain ⟨g,h⟩ := fixedBits l (a.map r) u p
  intro bit
  cases bit with
  | false => exact ⟨1,1,pad zero (by decide),g,pad u (by decide),pad u (by decide)⟩
  | true =>
    have v := pairFlag box.eqs p
    exact ⟨0,0,pad one (by decide),h,v,v⟩

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Collection.Cross
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteRankCollectionFlags

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteRankCollectionBoxes
section





/-! # One pair of graph-linked ranks for the signed computations

The rank containing the old name set also contains each relation used
by its membership tables. Move the closure law for this rank, leaving
the quantifiers in that law bound, before building the target room. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Collection.Cross
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename two)
open GraphKit (depth closedF)
open Order.Compose (Hit Goal done level)
open Force (Pf T get ap pad carry comp)
open Measure.Pinned
open Prepared.Bearing.HeadSite (expanded graphSlots)
open Q5Bounds.DoughertyJech.Embeddings
open private renameId from Hub.CodeSetBlock
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {Ω : List (HF.Formula 1)} {α : Fin 19 → Fin n}
  {U V W M H L S x y z t e : Fin n}

def WithScope (Ω : List (HF.Formula 1)) : Prop :=
  ∀ {n} {Γ : List (HF.Formula n)} {α : Fin 19 → Fin n}, Force.extend α (expanded (target (site Ω))) Γ →
    ∀ {W M L S}, Domain Γ α W M L S → ∀ {d : Nat},
      (∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ H U V, Signed.Scope Δ (f (α 5)) H U V (10*T) →
      (∀ {l} {Θ : List (HF.Formula l)} {g : Fin m → Fin l}, Force.extend g Δ Θ →
        ∀ X, Pf Θ (Relations.subF (g (f L)) X) 96 → Pf Θ (.mem X (g U)) (10*T)) →
      Pf Δ (.mem (f S) H) (10*T) → Pf Δ .bot d) →
    Pf Γ .bot (max d (18*T)+2*T)

theorem WithScope.boxes (h : WithScope Ω) : Boxes Ω := by
  intro n Γ α e W M L S a d go
  refine h e a ?_
  intro m Δ f i H U V src _ ls
  exact go i H src.tags ls

private theorem tagsWide (b : Signed.Tags Γ e H (8*T)) : Signed.Tags Γ e H (10*T) := by
  obtain ⟨y,hy⟩ := b.witness
  have le : 8*T ≤ 10*T := by decide
  refine ⟨b.graph,b.box.grow le,by decide,b.pair,⟨y,pad hy le⟩,pad b.down le,?_⟩
  intro j
  obtain ⟨i,k,lo,edge,src,dst⟩ := b.bits j
  exact ⟨i,k,pad lo le,pad edge le,pad src le,pad dst le⟩

private theorem closedTarget (a : Levels Γ e L H U V) (b : Signed.Tags Γ e H (8*T)) :
    Signed.Absolute.Box Γ V (10*T) := by
  have i : Force.extend id Γ Γ := by intro v hv; rwa [renameId]
  have uv : Pf Γ (entry e U V) (8*T) := pad a.linked (by decide)
  obtain ⟨_,_,test,_⟩ := b.tableTests
  have out : Pf Γ (closedF V) (8*T+(122+2*2^16)) :=
    test i (d:=8*T) (x:=U) (x':=V) (y:=U) (y':=V) (z:=U) (z':=V) (w:=U) (w':=V)
      le_rfl (pad a.small (by decide)) uv uv uv uv (pad a.left.ok (by decide))
  exact ⟨a.box.eqs,pad out (by decide),by decide⟩

theorem Levels.toScope (b : Levels Γ e L H U V) (p : GroundRules.Ready Γ rules)
    (tags : Signed.Tags Γ e H (8*T)) : Signed.Scope Γ e H U V (10*T) := by
  refine ⟨tagsWide tags,b.left.grow (by decide),closedTarget b tags,
    pad b.linked (by decide),pad b.small (by decide),by decide,p,?_⟩
  intro m Δ f j X h
  exact pad (b.subs j X h) (by decide)

private theorem oldSubset (a : Domain Γ α W M L S) : Pf Γ (Relations.subF L S) (2*T) := by
  let j := Order.added (.mem 0 S.succ) Γ
  have p := inside (x:=0) (a.map j) (get (d:=0) List.mem_cons_self)
  have q : Goal Γ (Relations.subF L S) (max 0 T + 300 + 2 + 4) := (done p).imp.all
  exact pad (q (of_decide_eq_true rfl)) (by decide)

theorem Levels.names (b : Levels Γ e L H U V) (a : Domain Γ α W M L S) :
    Pf Γ (.mem S H) (10*T) := by
  let i := Force.addContext Γ (Relations.subF L S)
  have z : Pf (Relations.subF L S :: Γ) (.mem S U) T :=
    b.lift i S (get List.mem_cons_self)
  have t := (b.box.push (Relations.subF L S)).below (Order.extra _ b.small) z
  exact pad (t.inlineProof (oldSubset a)) (by decide)

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Collection.Cross
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteRankCollectionBoxes
