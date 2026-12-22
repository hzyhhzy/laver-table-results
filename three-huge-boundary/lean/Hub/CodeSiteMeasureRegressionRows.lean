import Hub.CodeSiteMeasureMovesRead
import Hub.CodeSiteRankCollectionLogic
import Hub.CodeSiteMeasureGraphTwice
import Hub.ForcingMeasureSimplify
import Hub.CodeSiteRankPairLive
import Hub.CodeSiteRankPowerEntry

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureRegressionRows
section


/-! # Evaluating a transferred regressive graph at the seed

A hit may use a different image of the set from the one used by the
transfer. Functionality puts the seed in the chosen image. Regression
there supplies the value, and the actual trace row supplies its witness.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.SeedTests
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Measure (Pr take ap move specialize)
open Measure.Seed
open Superhuge (subset mapOn notF)
open SetArithmetic (rename two three)
open GraphKit (depth)
open Force (Pf T Site tr Bundle pad carry comp named)
open private Force.trRename from Hub.CodeSiteTagRank
attribute [local irreducible] Force.tr

variable {n m d h : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {w : Site n} {p q J s a g a' g' : Fin n} {ρ : Fin 7 → Fin n} {f : Fin n → Fin m}

/-- Identify a hit with membership in a given image by functionality. -/
theorem hitOnRow (eq : Order.EqEnv Γ) (fn : Pr Γ (functional J) 0)
    (row : Pr Γ (entry J a a') 0) (yes : Pr Γ (hit J s a) 0) :
    Pr Γ (.mem s a') 85 := by
  let P := andF (entry J.succ a.succ 0) (.mem s.succ 0)
  let Θ := P :: Γ.map (rename Fin.succ)
  have e := Order.added P Γ
  have f : Pr Θ (functional J.succ) 0 := move e fn
  have r : Pr Θ (entry J.succ a.succ a'.succ) 0 := move e row
  have t : Pr Θ P 0 := take List.mem_cons_self
  have use : Pr Θ (.imp (entry J.succ a.succ 0)
      (.imp (entry J.succ a.succ a'.succ) (.eq 0 a'.succ))) 6 :=
    specialize (specialize (specialize f a.succ (of_decide_eq_true rfl)) 0
      (of_decide_eq_true rfl)) a'.succ (of_decide_eq_true rfl)
  have same := ap (ap use (t.left (of_decide_eq_true rfl))) r
  have id := Order.AtRank.refl (k:=Measure.R) (by decide) (eq.map e) s.succ
  have mem := ap (Order.AtRank.mem (by decide) (eq.map e) id same)
    (t.right (of_decide_eq_true rfl))
  have found : Pr Γ (ex P) 0 := yes
  exact found.exE (q:=.mem s a') mem (of_decide_eq_true rfl) (of_decide_eq_true rfl)

namespace Regression
open Q5Bounds.Frontend.SetProof.Order (closed)

private theorem traceOnRow {t : Fin n} (row : Pr Γ (entry J g g') 0)
    (value : Pr Γ (entry g' s t) 24) : Pr Γ (traceEntry J s g t) 60 := by
  let Q := andF (entry J.succ g.succ 0) (entry 0 s.succ t.succ)
  have pair := row.andI value (by regress_bound)
  exact Deriv.exI (p:=Q) g' pair (by unfold Q; regress_bound)

private theorem readRegression (row : Pr Γ (entry J g g') 0)
    (reg : Pr Γ (regressiveAt a' g') 0) (mem : Pr Γ (.mem s a') 85) :
    Pr Γ (seedValue J s g) 144 := by
  let P := andF (.mem 0 s.succ) (entry g'.succ s.succ 0)
  let Θ := P :: Γ.map (rename Fin.succ)
  have atS : Pr Γ (.imp (.mem s a') (ex P)) 2 :=
    specialize reg s (of_decide_eq_true rfl)
  have found : Pr Θ P 0 := take List.mem_cons_self
  have r : Pr Θ (entry J.succ g.succ g'.succ) 0 := move (Order.added P Γ) row
  have value := traceOnRow (t:=0) (s:=s.succ) r (found.right (by regress_bound))
  let Q := andF (.mem 0 s.succ) (traceEntry J.succ s.succ g.succ 0)
  have witness : Pr Θ Q 84 :=
    (found.left (by regress_bound)).andI value (by regress_bound)
  have exQ := witness.exFresh (by unfold Q; regress_bound)
  exact (ap atS mem).exE (q:=ex Q) exQ (by unfold P; regress_bound)
    (by unfold Q; regress_bound)

-- The common tuple names J, s, A, g, the image of A and the image of g.
private def tests : List (HF.Formula 6) :=
  [closed 6 Order.eqRefl, closed 6 Order.eqSymm, closed 6 Order.eqTrans, closed 6 Order.eqMem,
   functional 0, entry 0 2 4, entry 0 3 5, regressiveAt 4 5, hit 0 1 2]

private theorem small : ∀ q ∈ tests, depth q ≤ 2^220 := by
  simp only [tests,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  decide +kernel

private theorem evaluate : Pr tests (seedValue 0 1 3) 144 := by
  have eq : Order.EqEnv tests :=
    ⟨List.get_mem tests (0 : Fin 9),List.get_mem tests (1 : Fin 9),
      List.get_mem tests (2 : Fin 9),List.get_mem tests (3 : Fin 9)⟩
  have mem := hitOnRow (J:=0) (a:=2) (a':=4) (s:=1) eq
    (take (List.get_mem tests (4 : Fin 9))) (take (List.get_mem tests (5 : Fin 9)))
    (take (List.get_mem tests (8 : Fin 9)))
  exact readRegression (g':=5) (take (List.get_mem tests (6 : Fin 9)))
    (take (List.get_mem tests (7 : Fin 9))) mem

open private closedAt from Hub.ForcingMeasureSimplify

theorem atImages (laws : Force.Laws Γ w) (eq : ForcedUnique.Equalities Γ w p h)
    (vp : Pf Γ (Force.valid w p) T) (room : 2*T ≤ h)
    (nJ : Pf Γ (named w J) T) (ns : Pf Γ (named w s) T)
    (na : Pf Γ (named w a) T) (ng : Pf Γ (named w g) T)
    (na' : Pf Γ (named w a') T) (ng' : Pf Γ (named w g') T)
    (fn : Pf Γ (tr w p (fun _ => J) (functional (0 : Fin 1))) h)
    (left : Pf Γ (tr w p (three J a a') (entry 0 1 2)) h)
    (right : Pf Γ (tr w p (three J g g') (entry 0 1 2)) h)
    (law : Pf Γ (tr w p (two a' g') (regressiveAt 0 1)) h)
    (yes : Pf Γ (tr w p (three J s a) (hit 0 1 2)) h) :
    Pf Γ (tr w p (three J s g) (seedValue 0 1 2)) (h+2880) := by
  let σ : Fin 6 → Fin n := Fin.cases J (Fin.cases s (Fin.cases a (three g a' g')))
  have env : Bundle.Ready Γ w p σ tests h := by
    refine ⟨⟨fun q m => ?_⟩,vp,Fin.cases nJ (Fin.cases ns (Fin.cases na
      (Fin.cases ng (Fin.cases na' (fun _ => ng')))))⟩
    simp only [tests,List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact closedAt eq.refl
    · exact closedAt eq.symm
    · exact closedAt eq.trans
    · exact closedAt eq.mem
    · rw [show functional (0 : Fin 6) = rename (fun _ => 0) (functional (0 : Fin 1))
        from rfl,Force.trRename]
      exact fn
    · rw [show entry (0 : Fin 6) 2 4 = rename (three 0 2 4) (entry 0 1 2)
        from rfl,Force.trRename,SetArithmetic.three_map]
      exact left
    · rw [show entry (0 : Fin 6) 3 5 = rename (three 0 3 5) (entry 0 1 2)
        from rfl,Force.trRename,SetArithmetic.three_map]
      exact right
    · rw [show regressiveAt (4 : Fin 6) 5 = rename (two 4 5) (regressiveAt 0 1)
        from rfl,Force.trRename,SetArithmetic.two_map]
      exact law
    · rw [show hit (0 : Fin 6) 1 2 = rename (three 0 1 2) (hit 0 1 2)
        from rfl,Force.trRename,SetArithmetic.three_map]
      exact yes
  have out := env.force evaluate le_rfl small laws room
  rw [show seedValue (0 : Fin 6) 1 3 = rename (three 0 1 3) (seedValue 0 1 2)
    from rfl,Force.trRename,SetArithmetic.three_map] at out
  exact out

end Regression
end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.SeedTests
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureRegressionRows

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureRegression
section



/-! # Regression from two local image rows

Only the values of the set and its regressive graph must be chosen at
a refinement. The seed, trace and original parameters stay fixed. The
transfer assumption concerns just the regressive formula on that pair.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.SeedTests
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Measure (Pr take ap move specialize)
open Measure.Seed
open Superhuge (subset mapOn notF)
open SetArithmetic (rename two three)
open GraphKit (depth)
open Force (Pf T Site tr Bundle pad carry comp named)
open private Force.trRename from Hub.CodeSiteTagRank
attribute [local irreducible] Force.tr

variable {n m d h : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {w : Site n} {p q J s a g a' g' : Fin n} {ρ : Fin 7 → Fin n} {f : Fin n → Fin m}

open Measure.Pinned (targetSite)
open Force (carryValid carryEdge carryTr)
open private Listing.basis from Hub.CodeSiteBuildRows
open private Union.botAt from Hub.CodeSiteRankPowerEntry

variable {ps : List (HF.Formula 5)} {α : Fin 19 → Fin n}
  {W M L H j : Fin n} {t : Fin 6 → Fin n}

/-- A transfer on the linked names A and g. No property of the seed is
required to obtain either image or the regressive law on that pair. -/
structure RegressionImages (Γ : List (HF.Formula n)) (w : Site n)
    (p J a g a' g' : Fin n) : Prop where
  liveA : Pf Γ (named w a') T
  liveG : Pf Γ (named w g') T
  left : Pf Γ (tr w p (three J a a') (entry 0 1 2)) (320*T)
  right : Pf Γ (tr w p (three J g g') (entry 0 1 2)) (320*T)
  law : Pf Γ (tr w p (two a' g') (regressiveAt 0 1)) (320*T)

def DenseRegression (Γ : List (HF.Formula n)) (w : Site n)
    (p : Fin n) (ρ : Fin 7 → Fin n) : Prop :=
  ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ q a g, Pf Δ (Force.valid (w.map f) q) 512 → Pf Δ (Force.edge (w.map f) q (f p)) 512 →
    Pf Δ (named (w.map f) a) 512 → Pf Δ (named (w.map f) g) 512 →
    Pf Δ (tr (w.map f) q (two a (f (ρ 4))) (subset 0 1)) (3*T) →
    Pf Δ (tr (w.map f) q (three g a (f (ρ 2))) (mapOn 0 1 2)) (3*T) →
    Pf Δ (tr (w.map f) q (two a g) (regressiveAt 0 1)) (3*T) →
    (∀ {l} {Ξ : List (HF.Formula l)} {k : Fin m → Fin l}, Force.extend k Δ Ξ →
      ∀ r a' g', Pf Ξ (Force.valid ((w.map f).map k) r) T →
      Pf Ξ (Force.edge ((w.map f).map k) r (k q)) T →
      RegressionImages Ξ ((w.map f).map k) r (k (f (ρ 5))) (k a) (k g) a' g' →
      Pf Ξ .bot (320*T+5000)) →
    Pf Δ .bot (320*T+7800)

theorem DenseRegression.map (r : DenseRegression Γ w p ρ) (i : Force.extend f Γ Δ) :
    DenseRegression Δ (w.map f) (f p) (f ∘ ρ) :=
  fun j => r (comp i j)

namespace Regression

private theorem below (c : Frame ps Γ α W M L H t ρ j)
    (fn : Pf Γ (tr (targetSite α) (α 13) (fun _ => ρ 5) (functional (0 : Fin 1))) (320*T))
    (vq : Pf Γ (Force.valid (targetSite α) q) 512)
    (qp : Pf Γ (Force.edge (targetSite α) q (α 13)) 512)
    (na : Pf Γ (named (targetSite α) a) 512) (ng : Pf Γ (named (targetSite α) g) 512)
    (yes : Pf Γ (tr (targetSite α) q (three (ρ 5) (ρ 6) a) (hit 0 1 2)) (3*T))
    (no : Pf Γ (tr (targetSite α) q (three (ρ 5) (ρ 6) g) (notF (seedValue 0 1 2))) (3*T))
    {r : Fin n} (vr : Pf Γ (Force.valid (targetSite α) r) T)
    (rq : Pf Γ (Force.edge (targetSite α) r q) T)
    (images : RegressionImages Γ (targetSite α) r (ρ 5) a g a' g') :
    Pf Γ .bot (320*T+5000) := by
  have A := Listing.basis c.head.origin
  have v := pad vq (show 512 ≤ T by decide)
  have rp := Force.join A.order c.ready.live v vr rq (pad qp (by decide))
  have f := Force.down A.order (by decide +kernel) c.ready.live vr rp fn
  have y := Force.down A.order (by decide +kernel) v vr (pad rq (by decide)) yes
  have eq := ForcedUnique.equalities (h:=320*T+1000) A c.head.un.closure vr (by decide)
  have value := atImages (s:=ρ 6) (J:=ρ 5) (a:=a) (g:=g) A.order eq vr (by decide)
    (c.ready.names 5) (c.ready.names 6) (pad na (by decide)) (pad ng (by decide))
    images.liveA images.liveG (pad f (by decide +kernel)) (pad images.left (by decide))
    (pad images.right (by decide)) (pad images.law (by decide)) (pad y (by decide +kernel))
  have fail := Force.mp (a:=seedValue 0 1 2) (b:=.bot) (e:=320*T+1000+2880)
    (by decide +kernel) no (pad vr (by decide)) (pad rq (by decide)) value
  rw [Union.botAt] at fail
  exact pad fail (by decide)

private theorem atPair (c : Frame ps Γ α W M L H t ρ j)
    (fn : Pf Γ (tr (targetSite α) (α 13) (fun _ => ρ 5) (functional (0 : Fin 1))) (320*T))
    (images : DenseRegression Γ (targetSite α) (α 13) ρ)
    (na : Pf Γ (named (targetSite α) a) 512) (ng : Pf Γ (named (targetSite α) g) 512) :
    Pf Γ (tr (targetSite α) (α 13) (Fin.cases g (Fin.cases a ρ)) claim) (320*T+11000) := by
  let σ : Fin 9 → Fin n := Fin.cases g (Fin.cases a ρ)
  have live : ∀ i, Pf Γ (named (targetSite α) (σ i)) T :=
    Fin.cases (pad ng (by decide)) (Fin.cases (pad na (by decide)) c.ready.names)
  have laws : Force.Laws Γ (targetSite α) := (Listing.basis c.head.origin).order
  refine pad (fromDenialAt (h:=320*T+8000) laws c.ready.live live ?_ (by decide)) (by decide)
  refine pad (Decide.belowI (a:=bad) (b:=.bot) (d:=320*T+7800) (by decide +kernel) ?_) (by decide)
  intro m Δ f i q vq qp badAt
  rw [Union.botAt]
  have names : ∀ b, Pf Δ (named ((targetSite α).map f) ((f ∘ σ) b)) T :=
    fun b => carry i (live b)
  obtain ⟨ad,gm,rg,yes,no⟩ := parts (laws.map i) (pad vq (by decide)) names badAt
  refine images i q (f a) (f g) vq qp (carry i na) (carry i ng) ad gm rg ?_
  intro l Ξ k e r a' g' vr rq rows
  let j := comp i e
  have y := carryTr e yes
  have z := carryTr e no
  rw [SetArithmetic.three_map] at y z
  exact below (a:=k (f a)) (g:=k (f g)) (c.map j) (carryTr j fn)
    (carryValid e vq) (carryEdge e qp) (carry j na) (carry j ng) y z vr rq rows

end Regression

theorem Frame.regressionAt (c : Frame ps Γ α W M L H t ρ j)
    (fn : Pf Γ (tr (targetSite α) (α 13) (fun _ => ρ 5) (functional (0 : Fin 1))) (320*T))
    (images : DenseRegression Γ (targetSite α) (α 13) ρ) :
    Pf Γ (tr (targetSite α) (α 13) ρ (transferRegression 4 5 6 2)) (320*T+11360) := by
  change Pf Γ (tr _ _ ρ (.all (.all Regression.claim))) _
  refine pad (Decide.forallI (d:=320*T+11006) (by decide +kernel) ?_) (by decide)
  intro m Δ f i a na
  refine Decide.forallI (d:=320*T+11000) (by decide +kernel) ?_
  intro l Ξ k e g ng
  let j := comp i e
  rw [show k ∘ Fin.cases a (f ∘ ρ) = Fin.cases (k a) (k ∘ f ∘ ρ) from
    funext (fun v => Fin.cases rfl (fun _ => rfl) v)]
  exact Regression.atPair (a:=k a) (g:=g) (c.map j) (carryTr j fn)
    (images.map j) (carry e na) ng

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.SeedTests
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureRegression

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureGraphRegressive
section



/-! # Regressive functions on the two literal arguments

The output witness is bounded by the current argument of the function.
This gives a representative in the old domain before the graph-entry
test descends to the cut. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.SeedTests
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic CodeInduction
open SetArithmetic (rename two three)
open GraphKit (depth)
open Force (Pf T Site pad tr edge)
open Atoms.EqLogic (memAt)
open Measure.Pinned (targetSite)
open Measure.Seed (regressiveAt)
open Prepared.Bearing.HeadSite (expanded)
open Collection (Domain Payment)
open Collection.Cross (Run ReadyRooms Down ShowsMember Guard downAll downImp upMem downAnd
  downEx downEntry downMem guardShows)
open private assigned linkedAt from Hub.CodeSiteMeasureMovesRead
open private Listing.atomicAt from Hub.CodeSiteBuildRows
open private Force.trRename from Hub.CodeSiteTagRank

variable {n : Nat} {Γ : List (HF.Formula n)}
  {Ω : List (HF.Formula 1)} {α : Fin 19 → Fin n} {S W M L p x y a b : Fin n}

attribute [local irreducible] Force.tr memAt

private theorem witnessCondition :
    ShowsMember (andF (.mem 0 1) (entry 3 1 0) : HF.Formula 5) 0 1 (3*T) := by
  intro n Γ w p σ s vp _ yes
  have t := Decide.firstAt s.order vp (by decide) (by decide) yes
  rw [Listing.atomicAt] at t
  exact pad t (by decide)

theorem downRegressive : Down (regressiveAt (0 : Fin 3) 1) (35*T) := by
  intro n Γ α D S p c σ s pt ns yes
  have guard : Guard (andF (.mem 0 1) (entry 3 1 0) : HF.Formula 5) :=
    guardShows (j:=(0 : Fin 4)) witnessCondition (by decide)
  exact pad (Collection.Cross.downAll (downImp (upMem (r:=4) 0 1)
    (downEx guard (downAnd (downMem (r:=5) 0 1) (downEntry 3 1 0)
      (by decide)) (by decide))
    (by decide)) (by decide) s pt ns yes) (by decide)

private theorem pairAt (w : Site n) (p x y : Fin n) :
    tr w p (three x y x) (regressiveAt 0 1) = tr w p (two x y) (regressiveAt 0 1) := by
  change tr w p (three x y x) (rename (two 0 1) (regressiveAt 0 1)) = _
  rw [Force.trRename,SetArithmetic.two_map]
  rfl

theorem regressiveAtTransfer (run : Run) (rooms : ReadyRooms Ω) (paid : Payment Ω)
    (e : Force.extend α (expanded (target (site Ω))) Γ) (g : Domain Γ α W M L S)
    (v : Pf Γ (Force.valid (targetSite α) p) T)
    (l : Pf Γ (edge (targetSite α) p (α 13)) (4*T))
    (nx : Pf Γ (.mem x S) T) (ny : Pf Γ (.mem y S) T)
    (jx : Pf Γ (entry (α 5) x a) T) (jy : Pf Γ (entry (α 5) y b) T)
    (yes : Pf Γ (tr (targetSite α) p (two x y) (regressiveAt 0 1)) (80*T)) :
    Pf Γ (tr (targetSite α) p (two a b) (regressiveAt 0 1)) (270*T) := by
  rw [← pairAt] at yes ⊢
  exact run.send (σ:=three x y x) (τ:=three a b a) rooms paid e g v l
    (assigned nx ny) (linkedAt jx jy) (by decide) downRegressive (by decide) yes

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.SeedTests
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureGraphRegressive

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureRegressionTransfer
section





/-! # Regressive functions on the two selected images

Choose the two representatives successively. Their image links are
literal, so the transfer of the regressive law applies after changing
both arguments by their forced equalities. The two trace entries use
the original names and persist to the common refinement.
-/
set_option pp.maxSteps 1300
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.SeedTests
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename two three)
open Measure.Pinned (targetSite)
open Force (Pf T Site tr named edge pad carry comp carryValid carryEdge carryTr)
open Atoms.EqLogic (memAt eqAt carryEq carryActive)
open private Listing.basis from Hub.CodeSiteBuildRows

variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {ps : List (HF.Formula 5)} {α : Fin 19 → Fin n}
  {S W M L H p q r s a g x y b u j J : Fin n} {t : Fin 6 → Fin n} {ρ : Fin 7 → Fin n}
attribute [local irreducible] Force.tr memAt eqAt

open Measure.Seed (regressiveAt)
open Collection.Cross (Run ReadyRooms)
open private Force.trRename from Hub.CodeSiteTagRank
open private Listing.atomicAt from Hub.CodeSiteBuildRows
variable {b' : Fin n}

namespace Regression

private theorem atTwo (w : Site n) (p x y z : Fin n) :
    tr w p (three x y z) (regressiveAt 0 1) = tr w p (two x y) (regressiveAt 0 1) := by
  change tr w p (three x y z) (rename (two 0 1) (regressiveAt 0 1)) = _
  rw [Force.trRename,SetArithmetic.two_map]
  rfl

private theorem bothRows (c : TraceFrame ps Γ α W M L H t ρ j S u)
    (run : Run) (rooms : ReadyRooms (Funded.inputs ps)) (paid : Collection.Payment (Funded.inputs ps))
    (vq : Pf Γ (Force.valid (targetSite α) q) 512)
    (qp : Pf Γ (edge (targetSite α) q (α 13)) 512)
    (na : Pf Γ (named (targetSite α) a) 512) (ng : Pf Γ (named (targetSite α) g) 512)
    (reg : Pf Γ (tr (targetSite α) q (two a g) (regressiveAt 0 1)) (3*T))
    (vr : Pf Γ (Force.valid (targetSite α) r) 512)
    (vs : Pf Γ (Force.valid (targetSite α) s) 512)
    (sr : Pf Γ (edge (targetSite α) s r) 512)
    (sq : Pf Γ (edge (targetSite α) s q) (T+5))
    (left : Representative Γ α S (ρ 5) r a x b)
    (right : Representative Γ α S (ρ 5) s g y b') :
    RegressionImages Γ (targetSite α) s (ρ 5) a g b b' := by
  have A := Listing.basis c.frame.head.origin
  have v := pad vs (show 512 ≤ T by decide)
  have z := pad vq (show 512 ≤ T by decide)
  have sp := Foundation.chain A c.frame.ready.live z v sq qp
  have row := Collection.advance A vr vs sr left.row (by decide +kernel)
  have ax := Foundation.descendEq A vr vs sr left.same
  have slots := Collection.relate A vs (pad na (by decide)) (pad ng (by decide))
    (pad na (by decide)) left.live right.live (pad ax (by decide)) (pad right.same (by decide))
  have law := Force.down A.order (by decide +kernel) z v sq reg
  rw [← atTwo _ _ _ _ a] at law
  have moved := Collection.changeSlots (P:=regressiveAt 0 1) A vs slots (by decide +kernel) law
  rw [atTwo] at moved
  have sent := regressiveAtTransfer run rooms paid c.frame.head.origin c.dom v
    (pad sp (by decide)) left.old right.old left.link right.link (pad moved (by decide +kernel))
  exact ⟨left.image,right.image,pad row (by decide),pad right.row (by decide),pad sent (by decide)⟩

private theorem nextMember {w : Site n} (A : Foundation.Data Γ w)
    (vq : Pf Γ (Force.valid w q) 512) (vr : Pf Γ (Force.valid w r) 512)
    (rq : Pf Γ (edge w r q) 512) (mem : Pf Γ (memAt w q g x) (55*T)) :
    Pf Γ (memAt w r g x) (60*T) := by
  have h : Pf Γ (tr w q (two g x) (.mem 0 1)) (55*T) := by
    rw [Listing.atomicAt]
    exact mem
  have k := Force.down A.order (by decide) (pad vq (by decide))
    (pad vr (by decide)) (pad rq (by decide)) h
  rw [Listing.atomicAt] at k
  exact pad k (by decide)

end Regression

theorem TraceFrame.denseRegression (c : TraceFrame ps Γ α W M L H t ρ j S u)
    (run : Run) (rooms : ReadyRooms (Funded.inputs ps)) (paid : Collection.Payment (Funded.inputs ps)) :
    DenseRegression Γ (targetSite α) (α 13) ρ := by
  intro m Δ f i q a g vq qp na ng sub fn reg go
  let h := c.map i
  have ma := h.frame.subsetFifth vq qp na sub
  have mg := h.frame.mapFifth vq qp na ng sub fn
  refine pad (h.withRepresentative (d:=320*T+7000) vq (pad qp (by decide)) na
    (pad ma (by decide)) ?_) (by decide)
  intro l Ξ k e r x b vr rq left
  let h' := h.map e
  have A := Listing.basis h'.frame.head.origin
  have rp := Collection.nextEdge A (carryValid e vq) vr h'.frame.ready.live rq (carryEdge e qp)
  have mg' := Regression.nextMember A (carryValid e vq) vr rq (Foundation.carryMem e mg)
  refine pad (h'.withRepresentative (d:=320*T+6000) vr (pad rp (by decide)) (carry e ng)
    mg' ?_) (by decide)
  intro n' Ψ z u' s y b' vs sr right
  let eu := comp e u'
  let now := h.map eu
  have D := Listing.basis now.frame.head.origin
  have sq := Collection.nextEdge D (carryValid u' vr) vs (pad (carryValid eu vq) (by decide))
    sr (carryEdge u' rq)
  have reg' := carryTr eu reg
  rw [SetArithmetic.two_map] at reg'
  have rows := Regression.bothRows now run rooms paid (carryValid eu vq) (carryEdge eu qp)
    (carry eu na) (carry eu ng) reg' (carryValid u' vr) vs sr sq (left.map u') right
  let P := edge (targetSite (z ∘ k ∘ f ∘ α)) s (z (k q))
  have ex := Force.addContext Ψ P
  have out := go (comp eu ex) s (z b) b' (pad (Order.extra P vs) (by decide))
    (Force.get List.mem_cons_self) ⟨Order.extra P rows.liveA, Order.extra P rows.liveG,
      Order.extra P rows.left, Order.extra P rows.right, Order.extra P rows.law⟩
  apply (sq.cut out).enlarge _ (by decide)
  exact of_decide_eq_true rfl

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.SeedTests
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureRegressionTransfer

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureSeedPure
section


/-! # Restricting the graph to the seed in the pure calculus

Use each pair already witnessing a trace entry as the witness to the
corresponding restricted entry. Thus no pairing axiom or uniqueness
argument for the selected pairs is needed here.
-/
set_option pp.maxSteps 1100
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.SeedTests.Image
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

open Measure (Pr take move ap specialize)
open Measure.Seed (entDepth ordDepth)

local macro "seed_cost" : tactic =>
  `(tactic| (simp only [price, Measure.R, total, injective, fromIndex, row, imageLaw,
    restrictionLaw, subset, both, preserves, bijective, Superhuge.mapOn, functional,
    twoStep, entDepth, ordDepth, depth_rename, depth_ex, depth_and, depth] <;> decide +kernel))

structure Facts (Γ : List (HF.Formula n)) (J l u s j : Fin n) : Prop where
  fn : Pr Γ (functional J) 0
  inj : Pr Γ (injective J) 0
  ord : Pr Γ (preserves J) 0
  all : Pr Γ (total J l u) 0
  im : Pr Γ (imageLaw s J l u) 0
  rest : Pr Γ (restrictionLaw j J l s) 0

namespace Facts

theorem map (h : Facts Γ J l u s j) (e : Force.extend f Γ Δ) :
    Facts Δ (f J) (f l) (f u) (f s) (f j) :=
  ⟨move e h.fn,move e h.inj,move e h.ord,move e h.all,move e h.im,move e h.rest⟩

private theorem imageAt (h : Facts Γ J l u s j) (y : Fin n) :
    Pr Γ (both (.mem y s) (andF (.mem y u) (fromIndex J l y))) 2 :=
  specialize h.im y (by seed_cost)

private theorem restAt (h : Facts Γ J l u s j) (z : Fin n) :
    Pr Γ (both (.mem z j) (andF (.mem z J) (row l s z))) 2 :=
  specialize h.rest z (by seed_cost)

theorem bound (h : Facts Γ J l u s j) : Pr Γ (subset s u) 60 := by
  let a := HF.Formula.mem 0 s.succ
  have b := (h.map (Order.added a Γ)).imageAt 0
  have p : Pr (a :: Γ.map (rename Fin.succ)) a 0 := take List.mem_cons_self
  have c := ap (b.left (by seed_cost)) p
  exact (c.left (by seed_cost)).impI.allI.enlarge (by unfold a; seed_cost) (by decide)

theorem sub (h : Facts Γ J l u s j) : Pr Γ (subset j J) 60 := by
  let a := HF.Formula.mem 0 j.succ
  have b := (h.map (Order.added a Γ)).restAt 0
  have p : Pr (a :: Γ.map (rename Fin.succ)) a 0 := take List.mem_cons_self
  have c := ap (b.left (by seed_cost)) p
  exact (c.left (by seed_cost)).impI.allI.enlarge (by unfold a; seed_cost) (by decide)

private theorem noStrays (h : Facts Γ J l u s j) :
    Pr Γ (.all (.imp (.mem 0 j.succ) (row l.succ s.succ 0))) 60 := by
  let a := HF.Formula.mem 0 j.succ
  have b := (h.map (Order.added a Γ)).restAt 0
  have p : Pr (a :: Γ.map (rename Fin.succ)) a 0 := take List.mem_cons_self
  have c := ap (b.left (by seed_cost)) p
  exact (c.right (by seed_cost)).impI.allI.enlarge (by unfold a; seed_cost) (by decide)

private theorem rowIntro (il : Pr Γ (.mem i l) 24) (ys : Pr Γ (.mem y s) 100)
    (ord : Pr Γ (VonNeumannArithmetic.ordered i y z) 24) : Pr Γ (row l s z) 172 := by
  have inner := il.andI (ys.andI ord (by seed_cost)) (by seed_cost)
  have val : Pr Γ (ex (andF (.mem i.succ l.succ)
      (andF (.mem 0 s.succ) (VonNeumannArithmetic.ordered i.succ 0 z.succ)))) 160 :=
    Deriv.exI y inner (by seed_cost)
  exact Deriv.exI i val (by seed_cost)

private theorem keep (h : Facts Γ J l u s j) (il : Pr Γ (.mem i l) 24)
    (ys : Pr Γ (.mem y s) 100) (old : Pr Γ (entry J i y) 24) :
    Pr Γ (entry j i y) 300 := by
  let A := andF (VonNeumannArithmetic.ordered i.succ y.succ 0) (.mem 0 J.succ)
  have e := Order.added A Γ
  have pair : Pr (A :: Γ.map (rename Fin.succ)) A 0 := take List.mem_cons_self
  have o := pair.left (by seed_cost)
  have r := rowIntro (i:=i.succ) (y:=y.succ) (l:=l.succ) (s:=s.succ) (z:=0)
    (move e il) (move e ys) o
  have test := (pair.right (by seed_cost)).andI r (by seed_cost)
  have mem := ap (((h.map e).restAt 0).right (by seed_cost)) test
  have result := (o.andI mem (by seed_cost)).exFresh (by seed_cost)
  exact Measure.pad (old.exE (q:=entry j i y) result (by seed_cost) (by seed_cost)) (by decide)

private theorem hit (h : Facts Γ J l u s j) (il : Pr Γ (.mem i l) 24)
    (yu : Pr Γ (.mem y u) 24) (old : Pr Γ (entry J i y) 24) :
    Pr Γ (.mem y s) 100 := by
  have fromI : Pr Γ (fromIndex J l y) 60 :=
    Deriv.exI i (il.andI old (by seed_cost)) (by seed_cost)
  have b := (h.imageAt y).right (by seed_cost)
  exact Measure.pad (ap b (yu.andI fromI (by seed_cost))) (by decide)

private theorem totalNew (h : Facts Γ J l u s j) : Pr Γ (total j l s) 400 := by
  let a := HF.Formula.mem 0 l.succ
  let Ψ := a :: Γ.map (rename Fin.succ)
  let P := andF (.mem 0 u.succ.succ) (entry J.succ.succ 1 0)
  have il : Pr Ψ a 24 := take List.mem_cons_self
  have c := h.map (Order.added a Γ)
  have val : Pr Ψ (ex P) 25 := ap (specialize c.all 0 (by seed_cost)) il
  have e := Order.added P Ψ
  have b := c.map e
  have found : Pr (P :: Ψ.map (rename Fin.succ)) P 0 := take List.mem_cons_self
  have old := found.right (by seed_cost)
  have ys := b.hit (i:=1) (y:=0) (move e il) (found.left (by seed_cost)) old
  have kept := b.keep (i:=1) (y:=0) (move e il) ys old
  have ans : Pr (P :: Ψ.map (rename Fin.succ))
      (andF (.mem 0 s.succ.succ) (entry j.succ.succ 1 0)) 324 :=
    ys.andI kept (by seed_cost)
  have done : Pr Ψ (ex (andF (.mem 0 s.succ.succ) (entry j.succ.succ 1 0))) 384 :=
    val.exE (ans.exFresh (by seed_cost)) (by unfold P; seed_cost) (by seed_cost)
  exact done.impI.allI.enlarge (by unfold a; seed_cost) (by decide)

private theorem onto (h : Facts Γ J l u s j) :
    Pr Γ (.all (.imp (.mem 0 s.succ) (fromIndex j.succ l.succ 0))) 400 := by
  let a := HF.Formula.mem 0 s.succ
  let Ψ := a :: Γ.map (rename Fin.succ)
  let P := andF (.mem 0 l.succ.succ) (entry J.succ.succ 0 1)
  have ys : Pr Ψ a 0 := take List.mem_cons_self
  have c := h.map (Order.added a Γ)
  have data := ap ((c.imageAt 0).left (by seed_cost)) ys
  have src : Pr Ψ (ex P) 51 := data.right (by seed_cost)
  have e := Order.added P Ψ
  have found : Pr (P :: Ψ.map (rename Fin.succ)) P 0 := take List.mem_cons_self
  have il := found.left (by seed_cost)
  have kept := (c.map e).keep (i:=0) (y:=1) il
    (Measure.pad (move e ys) (by decide)) (found.right (by seed_cost))
  have ans : Pr (P :: Ψ.map (rename Fin.succ))
      (andF (.mem 0 l.succ.succ) (entry j.succ.succ 0 1)) 324 :=
    il.andI kept (by seed_cost)
  have done : Pr Ψ (fromIndex j.succ l.succ 0) 384 :=
    src.exE (ans.exFresh (by seed_cost)) (by unfold P; seed_cost) (by seed_cost)
  exact done.impI.allI.enlarge (by unfold a; seed_cost) (by decide)

private theorem liftEntry (h : Facts Γ J l u s j) (r : Pr Γ (entry j x y) 0) :
    Pr Γ (entry J x y) 160 := by
  let A := andF (VonNeumannArithmetic.ordered x.succ y.succ 0) (.mem 0 j.succ)
  have t : Pr (A :: Γ.map (rename Fin.succ)) A 0 := take List.mem_cons_self
  have b := (h.map (Order.added A Γ)).restAt 0
  have z := ap (b.left (by seed_cost)) (t.right (by seed_cost))
  have ent := (t.left (by seed_cost)).andI (z.left (by seed_cost)) (by seed_cost)
  exact Measure.pad (r.exE (q:=entry J x y) (ent.exFresh (by seed_cost))
    (by seed_cost) (by seed_cost)) (by decide)

private theorem twoRows {a b : Fin n} {P : HF.Formula n} (h : Facts Γ J l u s j)
    (rule : Pr Γ (.imp (entry J x y) (.imp (entry J a b) P)) 8)
    (size : depth P ≤ 1024) : Pr Γ (.imp (entry j x y) (.imp (entry j a b) P)) 166 := by
  let r := entry j x y
  let t := entry j a b
  have m := comp (Force.addContext Γ r) (Force.addContext (r :: Γ) t)
  have c := h.map m
  have p : Pr (t :: r :: Γ) r 0 := take (.tail _ List.mem_cons_self)
  have q : Pr (t :: r :: Γ) t 0 := take List.mem_cons_self
  have f := rule.weaken (Θ:=t :: r :: Γ) (fun _ h => .tail _ (.tail _ h))
  have z := ap (ap f (c.liftEntry (x:=x) (y:=y) p)) (c.liftEntry (x:=a) (y:=b) q)
  exact z.impI.impI.enlarge (by
    simp only [r,t,price,Measure.R,entDepth,depth]
    omega) (by decide)

private theorem fresh (h : Facts Γ J l u s j) :
    Facts (Γ.map (rename Fin.succ)) J.succ l.succ u.succ s.succ j.succ :=
  h.map (f:=Fin.succ) (fun _ h => List.mem_map_of_mem h)

private theorem fnNew (h : Facts Γ J l u s j) : Pr Γ (functional j) 180 := by
  have a := h.fresh.fresh.fresh
  have rule := specialize (specialize (specialize a.fn 2 (by seed_cost))
    1 (by seed_cost)) 0 (by seed_cost)
  have f := a.twoRows (x:=2) (y:=1) (a:=2) (b:=0) (P:=.eq 1 0)
    (Measure.pad rule (by decide)) (by seed_cost)
  exact f.allI.allI.allI.enlarge (by seed_cost) (by decide)

private theorem injNew (h : Facts Γ J l u s j) : Pr Γ (injective j) 180 := by
  have a := h.fresh.fresh.fresh
  have rule := specialize (specialize (specialize a.inj 2 (by seed_cost))
    1 (by seed_cost)) 0 (by seed_cost)
  have f := a.twoRows (x:=2) (y:=0) (a:=1) (b:=0) (P:=.eq 2 1)
    (Measure.pad rule (by decide)) (by seed_cost)
  exact f.allI.allI.allI.enlarge (by seed_cost) (by decide)

theorem ordNew (h : Facts Γ J l u s j) : Pr Γ (preserves j) 190 := by
  have a := h.fresh.fresh.fresh.fresh
  have rule := specialize (specialize (specialize (specialize a.ord 3
    (by seed_cost)) 2 (by seed_cost)) 1 (by seed_cost)) 0 (by seed_cost)
  have f := a.twoRows (x:=3) (y:=1) (a:=2) (b:=0) (P:=both (.mem 3 2) (.mem 1 0))
    rule (by seed_cost)
  exact f.allI.allI.allI.allI.enlarge (by seed_cost) (by decide)

theorem bijNew (h : Facts Γ J l u s j) : Pr Γ (bijective j l s) 472 := by
  have m := h.fnNew.andI (h.totalNew.andI h.noStrays (by seed_cost)) (by seed_cost)
  exact m.andI (h.onto.andI h.injNew (by seed_cost)) (by seed_cost)

/-- Both points belong to the old domain. Restricting the two consecutive
rows therefore shows that the increasing enumeration takes i to l in two steps. -/
theorem pointed (h : Facts Γ J l u s j) (il : Pr Γ (.mem i l) 0)
    (yl : Pr Γ (.mem y l) 0) (yu : Pr Γ (.mem y u) 0) (lu : Pr Γ (.mem l u) 0)
    (a : Pr Γ (entry J i y) 0) (b : Pr Γ (entry J y l) 0) :
    Pr Γ (Two.orderType s i) 544 := by
  have ymem := h.hit (Measure.pad il (by decide)) (Measure.pad yu (by decide))
    (Measure.pad a (by decide))
  have lmem := h.hit (Measure.pad yl (by decide)) (Measure.pad lu (by decide))
    (Measure.pad b (by decide))
  have ent₁ := h.keep (Measure.pad il (by decide)) ymem (Measure.pad a (by decide))
  have ent₂ := h.keep (Measure.pad yl (by decide)) lmem (Measure.pad b (by decide))
  have ent : Pr Γ (twoStep j i l) 336 := by
    unfold twoStep
    exact Deriv.exI y (ent₁.andI ent₂ (by seed_cost)) (by seed_cost)
  have inner : Pr Γ (ex (andF (bijective 0 l.succ s.succ)
      (andF (preserves 0) (twoStep 0 i.succ l.succ)))) 508 := by
    unfold twoStep at ent ⊢
    exact Deriv.exI j (h.bijNew.andI (h.ordNew.andI ent (by seed_cost)) (by seed_cost)) (by seed_cost)
  unfold Two.orderType
  exact Deriv.exI l (lmem.andI inner (by seed_cost)) (by
    unfold Two.increasing twoStep
    seed_cost)

end Facts
end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.SeedTests.Image
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureSeedPure

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureSeed
section


/-! # Selecting the trace image before selecting the measure

Freeze the image in the image of ℓ, and the restriction in the trace.
The same choice of graph and range then works in each later extension.
-/
set_option pp.maxSteps 1100
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.SeedTests.Image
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

open Measure.Seed.Support.Pick (args argsMap)
open private Measure.Seed.Support.Pick.argsLive
  from Hub.ForcingMeasureMonotone
open private Listing.basis from Hub.CodeSiteBuildRows
open private Force.trRename from Hub.CodeSiteTagRank
open Force (carryTr)
open Measure (take)
attribute [local irreducible] Force.tr

private def tests : List (HF.Formula 5) :=
  [functional 0,injective 0,preserves 0,total 0 1 2,imageLaw 3 0 1 2,restrictionLaw 4 0 1 3]

private theorem testFacts : Facts tests 0 1 2 3 4 :=
  ⟨take (List.get_mem tests (0 : Fin 6)),take (List.get_mem tests (1 : Fin 6)),
   take (List.get_mem tests (2 : Fin 6)),take (List.get_mem tests (3 : Fin 6)),
   take (List.get_mem tests (4 : Fin 6)),take (List.get_mem tests (5 : Fin 6))⟩

private theorem testSize : ∀ q ∈ tests, depth q ≤ 2^220 := by
  simp only [tests,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  decide +kernel

private def inputSlots (J l u s j : Fin n) : Fin 5 → Fin n :=
  Fin.cases J (Fin.cases l (three u s j))

private theorem imageTest
    (vp : Pf Γ (Force.valid w p) T)
    (h : Pf Γ (Select.frozen w s (args u l J u) imageQ) 0) :
    Pf Γ (tr w p (inputSlots J l u s j) (imageLaw 3 0 1 2)) (319*T) := by
  have q := Select.frozenAt (by decide +kernel : depth imageQ ≤ 900) h
    (Force.sameContext Γ) vp
  rw [show imageLaw (3 : Fin 5) 0 1 2 =
    rename (Fin.cases 3 (args 2 1 0 2)) (.all (Select.iffAt imageQ)) from rfl,Force.trRename,
    show inputSlots J l u s j ∘ Fin.cases 3 (args 2 1 0 2) =
      Fin.cases s (args u l J u) from funext
      (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl fun _ => rfl)))))]
  exact pad q (by decide)

private theorem restrictionTest
    (vp : Pf Γ (Force.valid w p) T)
    (h : Pf Γ (Select.frozen w j (args J l s J) restrictionQ) 0) :
    Pf Γ (tr w p (inputSlots J l u s j) (restrictionLaw 4 0 1 3)) (319*T) := by
  have q := Select.frozenAt (by decide +kernel : depth restrictionQ ≤ 900) h
    (Force.sameContext Γ) vp
  rw [show restrictionLaw (4 : Fin 5) 0 1 3 =
    rename (Fin.cases 4 (args 0 1 3 0)) (.all (Select.iffAt restrictionQ)) from rfl,Force.trRename,
    show inputSlots J l u s j ∘ Fin.cases 4 (args 0 1 3 0) =
      Fin.cases j (args J l s J) from funext
      (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl fun _ => rfl)))))]
  exact pad q (by decide)

private def pointedTests : List (HF.Formula 7) :=
  .mem 0 3 :: .mem 1 3 :: .mem 1 4 :: .mem 3 4 :: entry 2 0 1 :: entry 2 1 3 ::
  tests.map (rename (Fin.succ ∘ Fin.succ))

private theorem rawPoint : Measure.Pr pointedTests (Two.orderType 5 0) 544 := by
  have i : Force.extend (Fin.succ ∘ Fin.succ) tests pointedTests :=
    fun _ k => (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (List.mem_map_of_mem k)))))))
  exact (testFacts.map i).pointed
    (take List.mem_cons_self)
    (take (.tail _ List.mem_cons_self))
    (take (.tail _ (.tail _ List.mem_cons_self)))
    (take (.tail _ (.tail _ (.tail _ List.mem_cons_self))))
    (take (.tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self)))))
    (take (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self))))))

private theorem smallPoint : ∀ q ∈ pointedTests, depth q ≤ 2^220 := by
  intro q h
  simp only [pointedTests,List.mem_cons] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|h
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  obtain ⟨r,j,rfl⟩ := List.mem_map.mp h
  rw [depth_rename]; exact testSize _ j

private theorem keepPoint
    (laws : Force.Laws Γ (targetSite α))
    (env : Bundle.Ready Γ (targetSite α) (α 13) (inputSlots J l u s j) tests (319*T)) :
    Points Γ α J l u s := by
  intro m Δ f i x y nx ny il yl yu lu a c
  let σ : Fin 7 → Fin m := Fin.cases x (Fin.cases y (f ∘ inputSlots J l u s j))
  have b := env.map i
  have r : Bundle.Ready Δ (targetSite (f ∘ α)) (f (α 13)) σ pointedTests (319*T) := by
    refine ⟨⟨fun q h => ?_⟩,b.live,Fin.cases nx (Fin.cases ny b.names)⟩
    simp only [pointedTests,List.mem_cons] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|h
    · rw [show HF.Formula.mem (0 : Fin 7) 3 = rename (two 0 3) (.mem 0 1)
        from rfl,Force.trRename,SetArithmetic.two_map]
      exact il
    · rw [show HF.Formula.mem (1 : Fin 7) 3 = rename (two 1 3) (.mem 0 1)
        from rfl,Force.trRename,SetArithmetic.two_map]
      exact yl
    · rw [show HF.Formula.mem (1 : Fin 7) 4 = rename (two 1 4) (.mem 0 1)
        from rfl,Force.trRename,SetArithmetic.two_map]
      exact yu
    · rw [show HF.Formula.mem (3 : Fin 7) 4 = rename (two 3 4) (.mem 0 1)
        from rfl,Force.trRename,SetArithmetic.two_map]
      exact lu
    · rw [show entry (2 : Fin 7) 0 1 = rename (three 2 0 1) (entry 0 1 2)
        from rfl,Force.trRename,SetArithmetic.three_map]
      exact a
    · rw [show entry (2 : Fin 7) 1 3 = rename (three 2 1 3) (entry 0 1 2)
        from rfl,Force.trRename,SetArithmetic.three_map]
      exact c
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp h
    rw [Force.trRename]
    exact b.lookup q hq
  have e := r.force rawPoint le_rfl smallPoint (laws.map i) (by decide)
  rw [show Two.orderType (5 : Fin 7) 0 = rename (two 5 0) (Two.orderType 0 1)
    from rfl,Force.trRename,SetArithmetic.two_map] at e
  exact pad e (by decide)

private theorem witnessAt
    (laws : Force.Laws Γ (targetSite α))
    (vp : Pf Γ (Force.valid (targetSite α) (α 13)) T)
    (nj : Pf Γ (named (targetSite α) J) 512) (nl : Pf Γ (named (targetSite α) l) 512)
    (nu : Pf Γ (named (targetSite α) u) 512)
    (ns : Pf Γ (named (targetSite α) s) 512) (nr : Pf Γ (named (targetSite α) j) 512)
    (im : Pf Γ (Select.frozen (targetSite α) s (args u l J u) imageQ) 0)
    (rest : Pf Γ (Select.frozen (targetSite α) j (args J l s J) restrictionQ) 0)
    (fn : Pf Γ (tr (targetSite α) (α 13) (fun _ => J) (functional (0 : Fin 1))) (319*T))
    (inj : Pf Γ (tr (targetSite α) (α 13) (fun _ => J) (injective (0 : Fin 1))) (319*T))
    (ord : Pf Γ (tr (targetSite α) (α 13) (fun _ => J) (preserves (0 : Fin 1))) (319*T))
    (all : Pf Γ (tr (targetSite α) (α 13) (three J l u) (total 0 1 2)) (319*T)) :
    Witness Γ α J l u s j := by
  have env : Bundle.Ready Γ (targetSite α) (α 13) (inputSlots J l u s j) tests (319*T) := by
    refine ⟨⟨fun q mem => ?_⟩,vp,?_⟩
    · simp only [tests,List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with rfl | rfl | rfl | rfl | rfl | rfl
      · rw [show functional (0 : Fin 5) =
          rename (fun _ => 0) (functional (0 : Fin 1)) from rfl,Force.trRename]
        exact fn
      · rw [show injective (0 : Fin 5) =
          rename (fun _ => 0) (injective (0 : Fin 1)) from rfl,Force.trRename]
        exact inj
      · rw [show preserves (0 : Fin 5) =
          rename (fun _ => 0) (preserves (0 : Fin 1)) from rfl,Force.trRename]
        exact ord
      · rw [show total (0 : Fin 5) 1 2 = rename (three 0 1 2) (total 0 1 2)
          from rfl,Force.trRename,SetArithmetic.three_map]
        exact all
      · exact imageTest vp im
      · exact restrictionTest vp rest
    · exact Fin.cases (pad nj (by decide)) (Fin.cases (pad nl (by decide))
        (Fin.cases (pad nu (by decide)) (Fin.cases (pad ns (by decide))
          (Fin.cases (pad nr (by decide)) (fun i => i.elim0)))))
  have b := env.force testFacts.bijNew le_rfl testSize laws (by decide)
  have v := env.force testFacts.sub le_rfl testSize laws (by decide)
  have o := env.force testFacts.ordNew le_rfl testSize laws (by decide)
  have c := env.force testFacts.bound le_rfl testSize laws (by decide)
  rw [show bijective (4 : Fin 5) 1 3 = rename (three 4 1 3) (bijective 0 1 2)
    from rfl,Force.trRename,SetArithmetic.three_map] at b
  rw [show subset (4 : Fin 5) 0 = rename (two 4 0) (subset 0 1)
    from rfl,Force.trRename,SetArithmetic.two_map] at v
  rw [show preserves (4 : Fin 5) = rename (fun _ => 4) (preserves (0 : Fin 1))
    from rfl,Force.trRename] at o
  rw [show subset (3 : Fin 5) 2 = rename (two 3 2) (subset 0 1)
    from rfl,Force.trRename,SetArithmetic.two_map] at c
  exact ⟨keepPoint laws env,ns,nr,pad b (by decide),pad v (by decide),pad o (by decide),pad c (by decide)⟩

private theorem filterReceipt {q : HF.Formula 5} (h : q ∈ ps) :
    closedAtInput (Filter.law q) ∈ Joint.augment (baseList (site (Funded.inputs ps))) := by
  have a : q ∈ Funded.predicates ps :=
    List.mem_append_right _ (.tail _ (.tail _ (.tail _ (.tail _ h))))
  have b : closedAtInput (Filter.law q) ∈ Funded.inputs ps :=
    Mono.Extra.contains _ _ q a
  exact .tail _ (.tail _ (.tail _ (.tail _ (List.mem_append_right _
    (Lookup.retained (.tail _ (.tail _ b)))))))

theorem withWitness (paid : ∀ q ∈ filters, q ∈ ps)
    (a : Head ps Γ α W M L H t B k) (J u : Fin n)
    (nj : Pf Γ (named (targetSite α) J) 512) (nu : Pf Γ (named (targetSite α) u) 512)
    (fn : Pf Γ (tr (targetSite α) (α 13) (fun _ => J) (functional (0 : Fin 1))) (319*T))
    (inj : Pf Γ (tr (targetSite α) (α 13) (fun _ => J) (injective (0 : Fin 1))) (319*T))
    (ord : Pf Γ (tr (targetSite α) (α 13) (fun _ => J) (preserves (0 : Fin 1))) (319*T))
    (all : Pf Γ (tr (targetSite α) (α 13) (three J (t 0) u) (total 0 1 2)) (319*T))
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ s j, Witness Δ (f ∘ α) (f J) (f (t 0)) (f u) s j → Pf Δ .bot d) :
    Pf Γ .bot (max (55*T+10) d+96) := by
  have r : Orders (Joint.augment (baseList (site (Funded.inputs ps)))) :=
    seedOrders [] (endowed (Funded.inputs ps))
  have nl := pad a.right.live (show 0 ≤ 512 by decide)
  have im : imageQ ∈ filters := List.mem_cons_self
  have rs : restrictionQ ∈ filters := .tail _ List.mem_cons_self
  refine pad (r.withFrozenAtHead (P:=imageQ) (u:=.bot) (d:=max (55*T+10) d+48)
    (small _ im) (filterReceipt (paid _ im)) a.origin
    (args u (t 0) J u) (Measure.Seed.Support.Pick.argsLive nu nl nj nu) (of_decide_eq_true rfl) ?_) (by omega)
  intro m Δ f e s ns frozen
  refine r.withFrozenAtHead (P:=restrictionQ) (u:=.bot) (d:=d)
    (small _ rs) (filterReceipt (paid _ rs)) (comp a.origin e)
    (args (f J) (f (t 0)) s (f J))
    (Measure.Seed.Support.Pick.argsLive (carry e nj) (carry e nl) ns (carry e nj)) (of_decide_eq_true rfl) ?_
  intro m' Θ g h j nr restricted
  have eh := comp e h
  have origin := comp a.origin eh
  have all' := carryTr eh all
  rw [SetArithmetic.three_map] at all'
  have kept := carry h frozen
  rw [Select.frozenMap,argsMap,argsMap] at kept
  rw [argsMap] at restricted
  exact go eh (g s) j (witnessAt (α:=g ∘ f ∘ α) (Listing.basis origin).order
    (validAt origin) (carry eh nj) (carry eh nl) (carry eh nu) (carry h ns) nr
    kept restricted (carryTr eh fn) (carryTr eh inj) (carryTr eh ord) all')

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.SeedTests.Image
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureSeed

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureSeedOrder
section



/-! # The trace reflects equality and compares membership

The two literal representatives of a repeated output are equal at
the common refinement. Reflect this equality to the inputs. For
membership, use the same refinement for both entries and transport
the corresponding membership test to their literal representatives.
-/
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
  {S U G W M L H B p q x y z t' : Fin n} {t : Fin 6 → Fin n}

attribute [local irreducible] Force.tr Force.checkAt memAt eqAt

open Force (carryValid carryEdge carryTr ap)
open private Foundation.symmetric from Hub.CodeForceCongruence

private theorem equalInputs (h : Resolve Γ α S U G)
    (e : Force.extend α (expanded (target (site Ω))) Γ)
    (jump : Atomic Γ α S)
    (vp : Pf Γ (Force.valid (targetSite α) p) 512)
    (pin : Pf Γ (edge (targetSite α) p (α 13)) (T+5))
    (nx : Pf Γ (named (targetSite α) x) T)
    (ny : Pf Γ (named (targetSite α) y) T)
    (nz : Pf Γ (named (targetSite α) z) T)
    (first : Pf Γ (tr (targetSite α) p (three G x z) (entry 0 1 2)) (2*T))
    (second : Pf Γ (tr (targetSite α) p (three G y z) (entry 0 1 2)) (2*T)) :
    Pf Γ (tr (targetSite α) p (two x y) (.eq 0 1)) (300*T) := by
  refine pad (Decide.regular (d:=290*T) (σ:=two x y) (Listing.basis e) vp
    (.eq 0 1) (by decide) ?_) (by decide)
  intro m Δ f i q vq qp no
  rw [SetArithmetic.two_map] at no
  have e' := comp e i
  have A := Listing.basis e'
  have v := carryValid i vp
  have link := Foundation.chain A (validAt e') (pad v (by decide)) (pad vq (by decide)) qp
    (carryEdge i pin)
  have l := carryTr i first
  have r := carryTr i second
  rw [SetArithmetic.three_map] at l r
  have ll := Force.down A.order (by decide) (pad v (by decide)) (pad vq (by decide))
    (pad qp (by decide)) l
  have rr := Force.down A.order (by decide) (pad v (by decide)) (pad vq (by decide))
    (pad qp (by decide)) r
  refine pad (Resolve.twice (h.map i) (d:=280*T) e' vq (pad link (by decide)) (carry i nx)
    (carry i nz) (carry i ny) (carry i nz) (pad ll (by decide)) (pad rr (by decide)) ?_)
    (by decide)
  intro l Ξ g j r a b c v vr rq pin' sa sc ab cv xa zb yc zv _ _ _ _
  have ij := comp i j
  have D := Listing.basis (comp e ij)
  have flip := ap (Foundation.symmetric D (pad vr (by decide)) (g (f z)) b) zb
  have same := ap (ap (ap (D.here.trans r b (g (f z)) v) vr) flip) zv
  have pre := jump.eqBack ij r a c b v (pad vr (by decide)) pin' sa sc ab cv (pad same (by decide))
  have rev := ap (Foundation.symmetric D (pad vr (by decide)) (g (f y)) c) yc
  have matchLeft := ap (ap (ap (D.here.trans r (g (f x)) a c) vr) xa) pre
  have result := ap (ap (ap (D.here.trans r (g (f x)) c (g (f y))) vr) matchLeft) rev
  have reject := Decide.carryNotEq (w:=(targetSite α).map f) j no
  exact pad (Decide.denyEq vr rq reject result) (by decide)

theorem Resolve.injectiveAt (h : Resolve Γ α S U G)
    (e : Force.extend α (expanded (target (site Ω))) Γ) (jump : Atomic Γ α S) :
    Pf Γ (tr (targetSite α) (α 13) (fun _ => G) (Image.injective (0 : Fin 1))) (319*T) := by
  unfold Image.injective
  refine pad (Decide.forallI (d:=300*T+32) (by decide) ?_) (by decide)
  intro m Δ f i x nx
  refine Decide.forallI (d:=300*T+26) (by decide) ?_
  intro l Ξ g j y ny
  refine Decide.forallI (d:=300*T+20) (by decide) ?_
  intro k Θ u a z nz
  refine Decide.belowI (d:=300*T+10) (by decide) ?_
  intro r Λ b c p vp pp first
  refine Decide.belowI (d:=300*T) (by decide) ?_
  intro s Δ' t d q vq qp second
  rw [entryAtSlots] at first second
  rw [eqAtSlots]
  have cd := comp c d
  have acd := comp a cd
  have jacd := comp j acd
  have all := comp i jacd
  have e' := comp e all
  have A := Listing.basis e'
  have va := pad (carryValid d vp) (show 512 ≤ T by decide)
  have link := Force.join A.order (validAt e') va (pad vq (by decide))
    (pad qp (by decide)) (pad (carryEdge d pp) (by decide))
  have r := carryTr d first
  rw [SetArithmetic.three_map] at r
  have p' := Force.down A.order (by decide) va (pad vq (by decide)) (pad qp (by decide)) r
  exact equalInputs (h.map all) e' (jump.map all) vq link
    (pad (carry jacd nx) (by decide)) (pad (carry acd ny) (by decide))
    (pad (carry cd nz) (by decide)) (pad p' (by decide)) (pad second (by decide))

private theorem transportHere {w : Force.Site n} {e : Nat} (A : Foundation.Data Γ w)
    (vp : Pf Γ (Force.valid w p) 512) (vq : Pf Γ (Force.valid w q) 512)
    (edge : Pf Γ (edge w q p) e) (h : Pf Γ (memAt w p x y) d) :
    Pf Γ (memAt w q x y) (max T (max d e)+4) := by
  have rule := (Force.Laws.here A.order).down (r:=2) (.mem 0 1) p q (two x y)
  unfold memAt at h ⊢
  exact pad (e:=max T (max d e)+4) (ap (ap (ap (ap rule vp) vq) edge) h)
    (by unfold T; omega)

private theorem compareRows (back : Bool) (h : Resolve Γ α S U G)
    (e : Force.extend α (expanded (target (site Ω))) Γ)
    (jump : Atomic Γ α S)
    (vp : Pf Γ (Force.valid (targetSite α) p) 512)
    (pin : Pf Γ (edge (targetSite α) p (α 13)) (T+10))
    (nx : Pf Γ (named (targetSite α) x) T)
    (ny : Pf Γ (named (targetSite α) y) T)
    (nz : Pf Γ (named (targetSite α) z) T)
    (nt : Pf Γ (named (targetSite α) t') T)
    (first : Pf Γ (tr (targetSite α) p (three G x y) (entry 0 1 2)) (3*T))
    (second : Pf Γ (tr (targetSite α) p (three G z t') (entry 0 1 2)) (3*T))
    (hyp : Pf Γ (memAt (targetSite α) p (if back then y else x) (if back then t' else z)) 512) :
    Pf Γ (tr (targetSite α) p (two (if back then x else y) (if back then z else t'))
      (.mem 0 1)) (300*T) := by
  refine pad (Decide.regular (d:=290*T)
    (σ:=two (if back then x else y) (if back then z else t')) (Listing.basis e) vp
    (.mem 0 1) (by decide) ?_) (by decide)
  intro m Δ f i q vq qp no
  rw [SetArithmetic.two_map] at no
  have e' := comp e i
  have A := Listing.basis e'
  have v := carryValid i vp
  have link := Foundation.chain A (validAt e') (pad v (by decide)) (pad vq (by decide)) qp
    (carryEdge i pin)
  have l := carryTr i first
  have r := carryTr i second
  rw [SetArithmetic.three_map] at l r
  have ll := Force.down A.order (by decide) (pad v (by decide)) (pad vq (by decide))
    (pad qp (by decide)) l
  have rr := Force.down A.order (by decide) (pad v (by decide)) (pad vq (by decide))
    (pad qp (by decide)) r
  refine pad (Resolve.twice (h.map i) (d:=280*T) e' vq (pad link (by decide)) (carry i nx)
    (carry i ny) (carry i nz) (carry i nt) (pad ll (by decide)) (pad rr (by decide)) ?_)
    (by decide)
  intro l Ξ g j r a b c v vr rq pin' sa sc ab cv xa yb zc tv _ _ _ _
  have ij := comp i j
  have D := Listing.basis (comp e ij)
  have rp := Foundation.chain D (pad (carryValid ij vp) (by decide))
    (pad (carryValid j vq) (by decide)) (pad vr (by decide)) rq (carryEdge j qp)
  have original := transportHere D (carryValid ij vp) vr rp (Foundation.carryMem ij hyp)
  have reject := Decide.carryNotMem (w:=(targetSite α).map f) j no
  cases back
  · have src := Decide.transport D vr xa zc original
    have img := jump.mem ij r a c b v (pad vr (by decide)) pin' sa sc ab cv (pad src (by decide))
    have by' := ap (Foundation.symmetric D (pad vr (by decide)) (g (f y)) b) yb
    have vt := ap (Foundation.symmetric D (pad vr (by decide)) (g (f t')) v) tv
    exact pad (Decide.denyMem vr rq reject (Decide.transport D vr by' vt img)) (by decide)
  · have img := Decide.transport D vr yb tv original
    have src := jump.memBack ij r a c b v (pad vr (by decide)) pin' sa sc ab cv (pad img (by decide))
    have ax := ap (Foundation.symmetric D (pad vr (by decide)) (g (f x)) a) xa
    have cz := ap (Foundation.symmetric D (pad vr (by decide)) (g (f z)) c) zc
    exact pad (Decide.denyMem vr rq reject (Decide.transport D vr ax cz src)) (by decide)

private theorem memAtSlots {l : Nat} (w : Force.Site n) (p : Fin n) (σ : Fin l → Fin n) (i j : Fin l) :
    tr w p σ (.mem i j) = tr w p (two (σ i) (σ j)) (.mem 0 1) := by
  change tr w p σ (rename (two i j) (.mem 0 1)) = _
  rw [Force.trRename,SetArithmetic.two_map]

private theorem direction {l : Nat} (back : Bool) (σ : Fin l → Fin n)
    (a b c d : Fin l) (h : Resolve Γ α S U G)
    (e : Force.extend α (expanded (target (site Ω))) Γ)
    (jump : Atomic Γ α S)
    (vp : Pf Γ (Force.valid (targetSite α) p) 512)
    (pin : Pf Γ (edge (targetSite α) p (α 13)) (T+5))
    (nx : Pf Γ (named (targetSite α) (σ a)) T)
    (ny : Pf Γ (named (targetSite α) (σ b)) T)
    (nz : Pf Γ (named (targetSite α) (σ c)) T)
    (nt : Pf Γ (named (targetSite α) (σ d)) T)
    (first : Pf Γ (tr (targetSite α) p (three G (σ a) (σ b)) (entry 0 1 2)) (2*T))
    (second : Pf Γ (tr (targetSite α) p (three G (σ c) (σ d)) (entry 0 1 2)) (2*T)) :
    Pf Γ (tr (targetSite α) p σ (.imp (.mem (if back then b else a) (if back then d else c))
      (.mem (if back then a else b) (if back then c else d)))) (300*T+10) := by
  refine Decide.belowI (d:=300*T) (by simp only [depth]; decide) ?_
  intro m Δ f i q vq qp hyp
  rw [Listing.atomicAt] at hyp
  rw [memAtSlots]
  have e' := comp e i
  have A := Listing.basis e'
  have v := carryValid i vp
  have link := Foundation.chain A (validAt e') (pad v (by decide)) (pad vq (by decide)) qp
    (carryEdge i pin)
  have l := carryTr i first
  have r := carryTr i second
  rw [SetArithmetic.three_map] at l r
  have ll := Force.down A.order (by decide) (pad v (by decide)) (pad vq (by decide))
    (pad qp (by decide)) l
  have rr := Force.down A.order (by decide) (pad v (by decide)) (pad vq (by decide))
    (pad qp (by decide)) r
  have main := compareRows back (h.map i) e' (jump.map i) vq link
    (carry i nx) (carry i ny) (carry i nz) (carry i nt) (pad ll (by decide)) (pad rr (by decide))
  cases back <;> exact main hyp

private theorem compareBoth {l : Nat} (σ : Fin l → Fin n) (a b c d : Fin l)
    (h : Resolve Γ α S U G)
    (e : Force.extend α (expanded (target (site Ω))) Γ)
    (jump : Atomic Γ α S)
    (vp : Pf Γ (Force.valid (targetSite α) p) 512)
    (pin : Pf Γ (edge (targetSite α) p (α 13)) (T+5))
    (nx : Pf Γ (named (targetSite α) (σ a)) T)
    (ny : Pf Γ (named (targetSite α) (σ b)) T)
    (nz : Pf Γ (named (targetSite α) (σ c)) T)
    (nt : Pf Γ (named (targetSite α) (σ d)) T)
    (first : Pf Γ (tr (targetSite α) p (three G (σ a) (σ b)) (entry 0 1 2)) (2*T))
    (second : Pf Γ (tr (targetSite α) p (three G (σ c) (σ d)) (entry 0 1 2)) (2*T)) :
    Pf Γ (tr (targetSite α) p σ (Superhuge.both (.mem a c) (.mem b d))) (301*T) := by
  refine pad (Decide.both (d:=300*T+10) (Listing.basis e).order vp (by simp only [depth]; decide)
    (by simp only [depth]; decide) ?_ ?_) (by decide)
  · exact direction false σ a b c d h e jump vp pin nx ny nz nt first second
  · exact direction true σ a b c d h e jump vp pin nx ny nz nt first second

theorem Resolve.preservesAt (h : Resolve Γ α S U G)
    (e : Force.extend α (expanded (target (site Ω))) Γ) (jump : Atomic Γ α S) :
    Pf Γ (tr (targetSite α) (α 13) (fun _ => G) (preserves (0 : Fin 1))) (319*T) := by
  unfold preserves
  refine pad (Decide.forallI (d:=301*T+38) (by decide) ?_) (by decide)
  intro m Δ f i x nx
  refine Decide.forallI (d:=301*T+32) (by decide) ?_
  intro l Ξ g j z nz
  refine Decide.forallI (d:=301*T+26) (by decide) ?_
  intro k Θ u a y ny
  refine Decide.forallI (d:=301*T+20) (by decide) ?_
  intro n₁ Ψ v b t' nt
  refine Decide.belowI (d:=301*T+10) (by decide) ?_
  intro r Λ o c p vp pp first
  refine Decide.belowI (d:=301*T) (by decide) ?_
  intro s Δ' t d q vq qp second
  rw [entryAtSlots] at first second
  have cd := comp c d
  have bcd := comp b cd
  have abcd := comp a bcd
  have jabcd := comp j abcd
  have all := comp i jabcd
  have e' := comp e all
  have A := Listing.basis e'
  have va := pad (carryValid d vp) (show 512 ≤ T by decide)
  have link := Force.join A.order (validAt e') va (pad vq (by decide))
    (pad qp (by decide)) (pad (carryEdge d pp) (by decide))
  have r := carryTr d first
  rw [SetArithmetic.three_map] at r
  have p' := Force.down A.order (by decide) va (pad vq (by decide)) (pad qp (by decide)) r
  refine compareBoth _ 3 1 2 0 (h.map all) e' (jump.map all) vq link ?_ ?_ ?_ ?_ ?_ ?_
  · exact pad (carry jabcd nx) (by decide)
  · exact pad (carry bcd ny) (by decide)
  · exact pad (carry abcd nz) (by decide)
  · exact pad (carry cd nt) (by decide)
  · exact pad p' (by decide)
  · exact pad second (by decide)

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.SeedTests
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureSeedOrder

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureSeedBuild
section





/-! # The seed image of the checked ordinal

Allocate the image of the checked ordinal before opening either of
the two filters. All later tests keep that image and the two witnesses.
-/
set_option pp.maxSteps 1100
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.SeedTests.Image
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

attribute [local irreducible] Force.tr

theorem withSeed {S : Fin n} (paid : ∀ q ∈ filters, q ∈ ps)
    (a : Head ps Γ α W M L H t B k) (dom : Collection.Domain Γ α W M L S)
    (atom : Atomic Γ α S) (graph : GraphOn Γ α S (t 5) J)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ u s j, Pf Δ (named (targetSite (f ∘ α)) u) 0 →
      Pf Δ (entry (f (α 5)) (f (t 0)) u) 0 →
      Witness Δ (f ∘ α) (f J) (f (t 0)) u s j → Pf Δ .bot d) :
    Pf Γ .bot (max d (56*T)+300) := by
  refine pad (dom.withImageCut (d:=max (55*T+10) d + 96) (R:=t 0) a.origin
    ⟨pad a.right.low (by decide),pad a.right.live (by decide)⟩ ?_) (by unfold T; omega)
  intro m Δ f i u _ link live
  have head := a.map i
  have rows := graph.map i
  have transfer := atom.map i
  have src := forcedTotal head (dom.map i) transfer rows (pad link (by decide))
    (pad live (by decide))
  refine withWitness (d:=d) paid head (f J) u rows.live (pad live (by decide))
    (pad rows.fn (by decide)) (Resolve.injectiveAt rows.resolve head.origin transfer)
    (Resolve.preservesAt rows.resolve head.origin transfer) src ?_
  intro m' Θ g h s j w
  exact go (comp i h) (g u) s j (carry h live) (carry h link) w

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.SeedTests.Image
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureSeedBuild

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureSeedRemaining
section



/-! # Finishing the trace tests from their transferred data

Two dense transfer statements and the nine listed tests remain after
the seed, its restriction and the zero row have been constructed.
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

structure Residue (Γ : List (HF.Formula n)) (α : Fin 19 → Fin n)
    (ρ : Fin 7 → Fin n) : Prop where
  images : DenseImages Γ (targetSite α) (α 13) ρ
  regression : DenseRegression Γ (targetSite α) (α 13) ρ
  others : Bundle Γ (targetSite α) (α 13) ρ other (320*T+11840)

def Remaining (ps : List (HF.Formula 5)) : Prop :=
  ∀ {n} {Γ : List (HF.Formula n)} {α : Fin 19 → Fin n} {W M L H t ρ j S u},
    TraceFrame ps Γ α W M L H t ρ j S u → Residue Γ α ρ

theorem TraceFrame.tests (a : TraceFrame ps Γ α W M L H t ρ j S u)
    (r : Residue Γ α ρ) : Tests Γ α ρ j :=
  ⟨a.witness.bij,a.witness.sub,a.witness.ord,a.function,a.zero,r.images,
    a.frame.regressionAt a.function r.regression,r.others⟩

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.SeedTests
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureSeedRemaining

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureGraphRows
section


/-! # Rows of the trace for arbitrary old input names

A forced membership admits an active child at a strengthening. The
literal row there supplies a graph entry. Equality transfer and
congruence carry it back to the chosen input and image names. -/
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
open private Line.Ground.depth_bound from Hub.ClassCost
open Foundation (carryMem)
open private Union.botAt from Hub.CodeSiteRankPowerEntry

/-- An active child has a literal row, without refining the condition. -/
def OnActive (Γ : List (HF.Formula n)) (α : Fin 19 → Fin n) (S U G : Fin n) : Prop :=
  ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m} {d}, Force.extend f Γ Δ →
    ∀ p a, Pf Δ (Force.valid (targetSite (f ∘ α)) p) 512 →
      Pf Δ (Atoms.EqLogic.active (targetSite (f ∘ α)) p a (f U)) 512 →
      (∀ {l} {Ξ : List (HF.Formula l)} {g : Fin m → Fin l}, Force.extend g Δ Ξ →
        ∀ b, Pf Ξ (.mem (g a) (g (f S))) T → Pf Ξ (entry (g (f (α 5))) (g a) b) T →
        Pf Ξ (named (targetSite (g ∘ f ∘ α)) (g a)) T →
        Pf Ξ (named (targetSite (g ∘ f ∘ α)) b) T →
        Pf Ξ (tr (targetSite (g ∘ f ∘ α)) (g p) (three (g (f G)) (g a) b)
          (entry 0 1 2)) (30*T) → Pf Ξ .bot d) → Pf Δ .bot (max d (40*T) + 12*T)

private theorem asRow {l : Nat} (w : Force.Site n) (p : Fin n) (σ : Fin l → Fin n) (g i j : Fin l) :
    tr w p σ (entry g i j) = tr w p (three (σ i) (σ j) (σ g)) Collection.row := by
  change tr w p σ (rename (three i j g) Collection.row) = _
  rw [Force.trRename,SetArithmetic.three_map]

variable {a b : Fin n}

private theorem byNames {w : Force.Site n} (A : Foundation.Data Γ w)
    (v : Pf Γ (Force.valid w p) 512) (ng : Pf Γ (named w G) T)
    (nx : Pf Γ (named w x) T) (ny : Pf Γ (named w y) T)
    (na : Pf Γ (named w a) T) (nb : Pf Γ (named w b) T)
    (xa : Pf Γ (eqAt w p x a) 512) (yb : Pf Γ (eqAt w p y b) (270*T))
    (row : Pf Γ (tr w p (three G a b) (entry 0 1 2)) (30*T)) :
    Pf Γ (tr w p (three G x y) (entry 0 1 2)) (272*T) := by
  rw [asRow] at row ⊢
  let P := eqAt w p y b
  have i := Force.addContext Γ P
  have rel := Collection.relate (A.map i) (carryValid i v) (carry i nx) (carry i ny)
    (carry i ng) (carry i na) (carry i nb) (pad (carryEq i xa) (by decide))
    (get List.mem_cons_self)
  have out := Collection.changeSlots (A.map i) (carryValid i v) rel.flip
    (by decide) (Order.extra P row)
  have small : Pf (P::Γ) (tr w p (three x y G) Collection.row) (33*T) :=
    pad out (by decide)
  apply (yb.cut small).enlarge _ (by decide)
  have l := Atoms.EqLogic.eqDepth w p y b
  have r : depth (tr w p (three x y G) Collection.row) ≤ 86 + 4 * depth Collection.row := by
    unfold tr
    exact Line.Ground.depth_bound ..
  have h : depth Collection.row ≤ 100 := by decide
  simp only [price,depth,K]
  omega

private theorem atMember (e : Force.extend α (expanded (target (site Ω))) Γ)
    (jump : Atomic Γ α S) (literal : OnActive Γ α S U G)
    (live : Pf Γ (named (targetSite α) G) 512)
    (vp : Pf Γ (Force.valid (targetSite α) p) 512)
    (pin : Pf Γ (edge (targetSite α) p (α 13)) 512)
    (sx : Pf Γ (.mem x S) T) (nx : Pf Γ (named (targetSite α) x) T)
    (ny : Pf Γ (named (targetSite α) y) T) (xy : Pf Γ (entry (α 5) x y) T)
    (hx : Pf Γ (memAt (targetSite α) p x U) (280*T)) :
    Pf Γ (tr (targetSite α) p (three G x y) (entry 0 1 2)) (290*T) := by
  have A := Listing.basis e
  refine pad (Decide.smallStable A.order vp (by decide)
    (Decide.belowI (d:=289*T) (by decide) ?_)) (by decide)
  intro m Δ f i q vq qp no
  rw [Union.botAt]
  rw [SetArithmetic.three_map] at no
  refine pad (Foundation.witness (k:=288*T) (carryMem i hx) vq qp ?_) (by decide)
  intro k Ξ g j r a vr rq act xa
  have ij := comp i j
  have C := A.map ij
  have vq' := carryValid j vq
  have qp' := carryEdge j qp
  have rp := Force.join C.order (pad (carryValid ij vp) (by decide))
    (pad vq' (by decide)) (pad vr (by decide))
    (pad rq (by decide)) (pad qp' (by decide))
  have link := Foundation.chain C (validAt (comp e ij)) (pad (carryValid ij vp) (by decide))
    (pad vr (by decide)) rp (carryEdge ij pin)
  refine pad (literal (d:=274*T) ij r a vr act ?_) (by decide)
  intro l Θ u o b sa ab na nb row
  have io := comp ij o
  have v := carryValid o vr
  have link' := carryEdge o link
  have xa' := carryEq o xa
  have yb := jump.eq io (u r) (u (g (f x))) (u a) (u (g (f y))) b (pad v (by decide))
    (pad link' (by decide)) (carry io sx) sa (carry io xy) ab
    (pad xa' (by decide))
  have result := byNames (A.map io) v (pad (carry io live) (by decide))
    (carry io nx) (carry io ny) na nb xa' yb row
  have neg := carryTr (comp j o) no
  rw [SetArithmetic.three_map] at neg
  have rq' := carryEdge o rq
  exact pad (Decide.contradict (by decide) v rq' neg result) (by decide)

theorem OnActive.rows (literal : OnActive Γ α S U G)
    (e : Force.extend α (expanded (target (site Ω))) Γ)
    (jump : Atomic Γ α S) (live : Pf Γ (named (targetSite α) G) 512) :
    TraceRows Γ α S U G := by
  intro m Δ f i p x y vp pin sx nx ny xy hx
  let P := Force.valid (targetSite (f ∘ α)) p
  let Q := edge (targetSite (f ∘ α)) p (f (α 13))
  have j := Force.addContext Δ P
  have k := Force.addContext (P::Δ) Q
  have a := comp j k
  have b := comp i a
  have out := atMember (G:=f G) (p:=p) (x:=x) (y:=y) (comp e b) (jump.map b)
    (U:=f U) (fun l => literal (comp b l)) (carry b live)
    (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
    (carry a sx) (carry a nx) (carry a ny) (carry a xy) (carryMem a hx)
  exact pad ((out.inlineProof (Order.extra P pin)).inlineProof vp) (by decide)

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.SeedTests
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureGraphRows

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureGraphBoundsBase
section



/-! A single regular level houses all literal children of the old name
and their images. The level is chosen before the children. -/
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

structure Bounds (Γ : List (HF.Formula n)) (α : Fin 19 → Fin n) (S U δ V : Fin n) : Prop where
  frame : Decide.CheckRank.Frame Γ δ V
  rise : Pf Γ (.mem δ (α 11)) 24
  children : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m},
    Force.extend f Γ Δ → ∀ x, Pf Δ (Child (f U) x) 512 →
    Pf Δ (.mem x (f S)) T ∧ Inside Δ (targetSite (f ∘ α)) (f V) x T ∧
    ∀ y, Pf Δ (entry (f (α 5)) x y) 512 → Inside Δ (targetSite (f ∘ α)) (f V) y T

theorem Bounds.map (a : Bounds Γ α S U δ V) (i : Force.extend f Γ Δ) :
    Bounds Δ (f ∘ α) (f S) (f U) (f δ) (f V) :=
  ⟨a.frame.map i,carry i a.rise,fun j => a.children (comp i j)⟩

open private Line.rename_comp from Hub.ClassCost
namespace Bounds

theorem openChild (h : Pf Γ (Child U x) 512) (sz : depth Q ≤ 256)
    (body : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ r c, Pf Δ (.mem r (f U)) 24 → Pf Δ (empty c) 0 →
      Pf Δ (VonNeumannArithmetic.ordered (f x) c r) 0 → Pf Δ (rename f Q) d) :
    Pf Γ Q (max 512 d+170) := by
  refine pad (openOne (e:=d+110) h (of_decide_eq_true rfl) sz ?_) (by omega)
  intro Ξ i w
  have j := w.right (of_decide_eq_true rfl)
  have l := w.left (of_decide_eq_true rfl)
  refine pad (openOne (e:=d+54) (q:=rename Fin.succ Q) j (of_decide_eq_true rfl)
    ((GraphKit.depth_rename ..).le.trans sz) ?_) (by omega)
  intro Θ u a
  have r : Pf Θ (VonNeumannArithmetic.ordered x.succ.succ 0 1) 24 :=
    a.right (of_decide_eq_true rfl)
  let P := empty (0 : Fin (n+2))
  let R := VonNeumannArithmetic.ordered x.succ.succ 0 1
  have v := Force.addContext Θ P
  have s := Force.addContext (P::Θ) R
  have b := body (comp i (comp u (comp v s))) 1 0
    (carry (comp u (comp v s)) l) (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
  rw [Line.rename_comp]
  exact pad ((b.inlineProof (Order.extra P r)).inlineProof (a.left (of_decide_eq_true rfl))) (by omega)

end Bounds
end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.SeedTests
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureGraphBoundsBase

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureGraphEntry
section



/-! # Opening and assembling a forced graph entry

A forced graph entry has a pair witness at a refinement. Open the
membership once more to recover an active tag of the graph. In the
reverse direction, an active tag and a forced pair suffice immediately. -/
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
open private Listing.basis Listing.lower from Hub.CodeSiteBuildRows
open private Listing.atomicAt from Hub.CodeSiteBuildRows
open private Force.trRename from Hub.CodeSiteTagRank

variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {Ω : List (HF.Formula 1)} {α : Fin 19 → Fin n}
  {S U G W M L H B p q x y z : Fin n} {t : Fin 6 → Fin n}

attribute [local irreducible] Force.tr Force.checkAt memAt eqAt

open Force (carryValid carryEdge carryTr)
open private Union.botAt from Hub.CodeSiteRankPowerEntry
variable {w : Force.Site n}
local notation "op" => VonNeumannArithmetic.ordered

private def witnessF : HF.Formula 4 := andF (op 2 3 0) (.mem 0 1)

theorem orderedAtSlots {l : Nat} (w : Force.Site n) (p : Fin n) (σ : Fin l → Fin n) (i j k : Fin l) :
    tr w p σ (op i j k) = tr w p (three (σ i) (σ j) (σ k)) (op 0 1 2) := by
  change tr w p σ (rename (three i j k) (op 0 1 2)) = _
  rw [Force.trRename,SetArithmetic.three_map]

theorem entryOfActive (A : Foundation.Data Γ w) (vp : Pf Γ (Force.valid w p) 512)
    (nz : Pf Γ (named w z) T) (act : Pf Γ (Atoms.EqLogic.active w p z G) (8*T))
    (o : Pf Γ (tr w p (three x y z) (op 0 1 2)) (15*T)) :
    Pf Γ (tr w p (three G x y) (entry 0 1 2)) (30*T) := by
  have mem := Decide.childMember A vp act
  unfold entry ex
  refine pad (Decide.belowI (d:=25*T) (by decide) ?_) (by decide)
  intro m Δ f i q vq qp no
  rw [Union.botAt]
  rw [SetArithmetic.three_map] at no
  have D := A.map i
  have op' := carryTr i o
  rw [SetArithmetic.three_map] at op'
  have oa := Collection.advance D (carryValid i vp) vq qp op' (by decide)
  have ma := Listing.lower D (carryValid i vp) vq qp (Foundation.carryMem i mem)
  have both : Pf Δ (tr (w.map f) q (Fin.cases (f z) (three (f G) (f x) (f y)))
      witnessF) (max (18*T) T + 9100) := by
    unfold witnessF
    refine Decide.both (d:=18*T) D.order vq (by decide) (by decide) ?_ ?_
    · rw [orderedAtSlots]
      exact pad oa (by decide)
    · rw [Listing.atomicAt]
      exact pad ma (by decide)
  have reject := Force.allE (u:=Force.N witnessF) (by decide) no (carry i nz)
  have qq := Force.self D.order (pad vq (by decide))
  have bad := Force.mp (e:=20*T) (a:=witnessF) (b:=.bot) (by decide) reject
    (pad vq (by decide)) (pad qq (by decide)) (pad both (by decide))
  rw [Union.botAt] at bad
  exact pad bad (by decide)

theorem openActiveEntry (A : Foundation.Data Γ w) (vp : Pf Γ (Force.valid w p) 512)
    (h : Pf Γ (tr w p (three G x y) (entry 0 1 2)) (60*T))
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ r t z, Pf Δ (Force.valid (w.map f) r) 512 →
        Pf Δ (edge (w.map f) r (f p)) (2*T) → Pf Δ (named (w.map f) t) 512 →
        Pf Δ (tr (w.map f) r (three (f x) (f y) t) (op 0 1 2)) (15*T) →
        Pf Δ (Atoms.EqLogic.active (w.map f) r z (f G)) 512 →
        Pf Δ (eqAt (w.map f) r t z) 512 → Pf Δ .bot d) :
    Pf Γ .bot (max d (90*T) + 1000) := by
  have pp := Force.self A.order (pad vp (by decide))
  rw [← Union.botAt w p (three G x y)]
  refine pad (Force.mp (a:=.all (Force.N witnessF)) (b:=.bot) (e:=max d (90*T)+300)
    (by decide) h (pad vp (by unfold T; omega)) (pad pp (by unfold T; omega)) ?_) (by omega)
  refine pad (Decide.forallI (d:=max d (90*T)+280) (by decide) ?_) (by omega)
  intro m Δ f i t nt
  refine pad (Decide.belowI (d:=max d (90*T)+260) (by decide) ?_) (by omega)
  intro k Ξ g j q vq qp pair
  rw [Union.botAt]
  have ij := comp i j
  have D := A.map ij
  unfold witnessF at pair
  have ord := Decide.firstAt D.order vq (by decide) (by decide) pair
  have mem := Decide.secondAt D.order vq (by decide) (by decide) pair
  rw [orderedAtSlots] at ord
  rw [Listing.atomicAt] at mem
  have qq := Force.self D.order (pad vq (by decide))
  refine pad (Foundation.witness (k:=d) mem (pad vq (by decide)) qq ?_) (by unfold T; omega)
  intro l Θ u o r z vr rq act tz
  have io := comp ij o
  have C := A.map io
  have v := carryValid o vq
  have qp' := carryEdge o qp
  have low := Force.join C.order (pad (carryValid io vp) (by decide)) (pad v (by decide))
    (pad vr (by decide)) (pad rq (by decide)) (pad qp' (by decide))
  have old := carryTr o ord
  rw [SetArithmetic.three_map] at old
  have now := Collection.advance C v vr rq old (by decide)
  exact go io r (u (g t)) z vr (pad low (by decide)) (carry (comp j o) nt)
    (pad now (by decide)) act tz

open Atoms.EqLogic (activeDepth)
open Order.Compose (Hit Goal done)
open private Decide.Graph.activatePair from Hub.CodeFamilyCheckFirst
open private Line.rename_and from Hub.ClassCost

variable {u J r c : Fin n}

/-! ## Empty tags at the last power name -/

private theorem opening {P : HF.Formula (n+1)} (_ : Hit Γ (ex P) d) :
    Force.extend Fin.succ Γ (P :: Γ.map (rename Fin.succ)) := Order.added P Γ

private theorem moveEmpty (E : Order.EqEnv Γ) (o : Pf Γ (VonNeumannArithmetic.ordered x c r) 24)
    (t : Hit Γ (Decide.Graph.tag y r) 24) : Pf Γ (Decide.Graph.tag x r) 1700 := by
  have i := opening t
  have v := carry i o
  rw [Decide.Graph.orderedEq] at v
  have eq := (Union.Read.matchRow (E.map i) t.opened.right.pf v).1
  have old := carry i t.pf
  rw [Decide.Graph.tagMap] at old
  have out := Decide.Graph.moveTag (E.map i) eq old
  exact pad (t.elim (p:=Decide.Graph.tag x r) (e:=1624) (done out)
    (of_decide_eq_true rfl)) (by decide)

private theorem literalChild (filter : Power.Filtered Γ w u J U) (E : Order.EqEnv Γ)
    (o : Pf Γ (VonNeumannArithmetic.ordered x c r) 24) (l : Pf Γ (.mem r U) 24) :
    Pf Γ (Child U x) 1900 := by
  have sel := filter.selected l
  unfold Power.test at sel
  have i := opening sel
  have v := carry i o
  rw [Decide.Graph.orderedEq] at v
  have moved := moveEmpty (E.map i) v sel.opened.left
  have tag := sel.elim (p:=Decide.Graph.tag x r) (e:=1700) (done moved)
    (of_decide_eq_true rfl)
  have result : Goal Γ (Child U x) 1900 := by
    unfold Child
    refine Goal.witness (d:=1888) r ?_
    rw [Line.rename_and,Decide.Graph.tagMap]
    exact ((done l).leftRight (done tag)).raise (by decide)
  exact result (of_decide_eq_true rfl)

theorem childOfActive (filter : Power.Filtered Γ w u J U) (E : Order.EqEnv Γ)
    (act : Pf Γ (Atoms.EqLogic.active w p x U) 512) : Pf Γ (Child U x) 2048 := by
  have obs := Hit.mk act ((activeDepth ..).trans (by decide))
  have row := obs.opened.left
  have i := comp (opening obs) (opening row)
  have v := literalChild (filter.map i) (E.map i) row.opened.left.pf row.opened.right.pf
  have l := row.elim (p:=Child U.succ x.succ) (e:=1900) (done v) (of_decide_eq_true rfl)
  exact pad (obs.elim (p:=Child U x) (e:=1948) (done l) (of_decide_eq_true rfl)) (by decide)

theorem activeOfChild (h : Pf Γ (Child U x) 512) (w : Force.Site n) (p : Fin n) :
    Pf Γ (Atoms.EqLogic.active w p x U) 682 := by
  refine Bounds.openChild (d:=512) h ((activeDepth ..).trans (by decide)) ?_
  intro m Δ f _ r c l z o
  exact pad (Decide.Graph.activatePair (w.map f) (f p) z o l) (by decide)

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.SeedTests
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureGraphEntry
