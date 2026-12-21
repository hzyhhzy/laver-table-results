import Hub.CodeSiteRankPowerComparison
import Hub.CodeJointProjectedRank
import Hub.CodePermutationStep
import Hub.CodeSiteRankUnionProjectionRow
import Hub.ForcingBearingPin
import Hub.ForcingJointSetup
import Hub.CodeSiteChooseFire
import Hub.CodeSiteChooseRows
import Hub.CodeSiteRankListing

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteRankPairLive
section


/-! # The doubleton name satisfies the hereditary entry test -/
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

open private Family.compareAtPair from Hub.CodeFamilyCleanValue
open private PairRows.retag from Hub.CodeSiteRankPowerComparison
local notation "op" => VonNeumannArithmetic.ordered
namespace PairRows

private theorem clean (E : Order.EqEnv Γ) (w : Site n)
    (m : Pf Γ (named w x) 0) (e : Pf Γ (empty c) 0)
    (l : Pf Γ (op x c a) 0) (o : Pf Γ (op u v t) 24) (eq : Pf Γ (.eq t a) 0) :
    Pf Γ (Family.entryClauses w.carrier w.names u v) 1184 := by
  let P := op u v a
  have k := Family.compareAtPair (y:=u) (c:=v) (t:=a) (E.push P) w.carrier
    (pad (Order.extra P m) (by decide)) (pad (Order.extra P e) (by decide))
    (pad (Order.extra P l) (by decide)) (get List.mem_cons_self)
  exact k.inlineProof (PairRows.retag E o eq)

private theorem observed (E : Order.EqEnv Γ) (h : PairRows Γ x y z)
    (l : Pf Γ (named w x) 0) (r : Pf Γ (named w y) 0)
    (o : Pf Γ (op u v t) 24) (m : Pf Γ (.mem t z) 24) :
    Pf Γ (Family.entryClauses w.carrier w.names u v) 1204 := by
  obtain ⟨c,a,b,e,i,j,k⟩ := h
  have j₁ := Hit.mk (Order.doubletonOut k m) (of_decide_eq_true rfl)
  exact Graph.casesOr j₁ (of_decide_eq_true rfl)
    (clean (E.push _) w (Order.extra _ l) (Order.extra _ e) (Order.extra _ i)
      (Order.extra _ o) (get List.mem_cons_self))
    (clean (E.push _) w (Order.extra _ r) (Order.extra _ e) (Order.extra _ j)
      (Order.extra _ o) (get List.mem_cons_self))

theorem rows (h : PairRows Γ x y z) (E : Order.EqEnv Γ)
    (l : Pf Γ (named w x) 0) (r : Pf Γ (named w y) 0) : Live.Rows Γ w z := by
  intro m Δ f i u v j
  let P := andF (op u.succ v.succ 0) (.mem 0 (f z).succ)
  have k := comp i (Order.added P Δ)
  have e := Hit.mk j ((Graph.entDepth ..).trans (by decide))
  have q := observed (u:=u.succ) (v:=v.succ) (t:=0) (w:=w.map (Fin.succ ∘ f))
    (E.map k) (h.map k) (carry k l) (carry k r) e.opened.left.pf e.opened.right.pf
  exact pad (e.elim (p:=Family.entryClauses (f w.carrier) (f w.names) u v) (e:=1204)
    (done q) (of_decide_eq_true rfl)) (by decide)

theorem eligible (h : PairRows Γ x y z) (k : Family.Laws Γ)
    (a : FamilySite.Data Γ w W κ L b M)
    (l : Pf Γ (named w x) (57+2^120)) (r : Pf Γ (named w y) (57+2^120))
    (low : Pf Γ (.mem z L) (2^224)) : Inside Γ w L z (2^225) := by
  refine ⟨pad low (by decide),?_⟩
  let P := named w x
  let Q := named w y
  let R := HF.Formula.mem z L
  let Θ := R :: Q :: P :: Γ
  have i : Force.extend id Γ Θ := Atoms.EqLogic.keep fun _ j => .tail _ (.tail _ (.tail _ j))
  have A := a.map i
  have m := CheckRank.memberIn (y:=z) (e:=0) A.low A.high A.rise (get List.mem_cons_self)
  have v := Live.ofRows A (Graph.carryPair i k.pair) (k.unions.map i) ((h.map i).rows
    (w:=w) (k.nums.eq.map i) (get (.tail _ (.tail _ List.mem_cons_self)))
    (get (.tail _ List.mem_cons_self))) (pad m (by decide))
  exact pad (((v.inlineProof (Order.extra Q (Order.extra P low))).inlineProof
    (Order.extra P r)).inlineProof l) (by decide)

end PairRows

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteRankPairLive

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteRankPairName
section




/-! # A name for each forced pair

Use the same empty condition on both rows. Form an ordered pair of the two
tags in the lower level. Its doubleton component belongs to that same
level by transitivity, and is precisely the required name.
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

open Atoms.Equation (openOne)
open private setupLaws from Hub.CodeSearchProject
open private Symmetry.Image.pairIn from Hub.CodeJointProjectedRank
local notation "op" => VonNeumannArithmetic.ordered
namespace PairRows

private theorem inLevel (F : CheckRank.Frame Γ κ L) (e : Pf Γ (empty c) 0)
    (l : Pf Γ (.mem x L) (57+2^120)) (i : Pf Γ (op x c a) 0) : Pf Γ (.mem a L) (2^221) := by
  have k := CheckRank.tagIn (d:=57+2^120) F.ground (pad F.reg (by decide))
    (pad F.lev (by decide)) l (pad (Graph.tagIntro e i) (by decide))
  exact pad k (by decide)

private theorem below (F : CheckRank.Frame Γ κ L) (k : Family.Laws Γ)
    (e : Pf Γ (empty c) 0)
    (l : Pf Γ (.mem x L) (57+2^120)) (r : Pf Γ (.mem y L) (57+2^120))
    (i : Pf Γ (op x c a) 0) (j : Pf Γ (op y c b) 0)
    (o : Pf Γ (op a b t) 0) (p : Order.Parts Γ a b t s z) :
    Pf Γ (.mem z L) (2^224) := by
  have h := Symmetry.Image.pairIn F k.pair e (inLevel F e l i) (inLevel F e r j)
    (pad o (by decide))
  have m := F.ground.equality.rightMem p.outer
  exact pad (Greatest.Permutation.Diagonal.down F h m) (by decide)

private theorem withTags (k : Family.Laws Γ) (x y : Fin n)
    (body : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ c a b t, Pf Δ (empty c) 0 → Pf Δ (op (f x) c a) 0 → Pf Δ (op (f y) c b) 0 →
      Pf Δ (op a b t) 0 → Pf Δ .bot d) : Pf Γ .bot (d+1050) := by
  refine pad (openOne (q:=.bot) (e:=d+900) (NumberCases.obtainZero k.nums.seed)
    (of_decide_eq_true rfl) (of_decide_eq_true rfl) ?_) (by omega)
  intro Δ i h
  refine pad (openOne (q:=.bot) (e:=d+600)
    (Order.makePairs (k.map i).pair x.succ 0)
    (of_decide_eq_true rfl) (of_decide_eq_true rfl) ?_) (by omega)
  intro Θ j l
  refine pad (openOne (q:=.bot) (e:=d+300)
    (Order.makePairs (k.map (comp i j)).pair y.succ.succ 1)
    (of_decide_eq_true rfl) (of_decide_eq_true rfl) ?_) (by omega)
  intro Ξ v r
  refine pad (openOne (q:=.bot) (e:=d)
    (Order.makePairs (k.map (comp i (comp j v))).pair 1 0)
    (of_decide_eq_true rfl) (of_decide_eq_true rfl) ?_) (by omega)
  intro Λ t o
  exact body (comp i (comp j (comp v t))) 3 2 1 0
    (carry (comp j (comp v t)) h) (carry (comp v t) l) (carry t r) o

end PairRows

theorem withPair (e : Force.extend α (expanded (target (site Ω))) Γ)
    (a : Universe Γ α U W M)
    (l : Inside Γ (targetSite α) (α 12) x (57+2^120))
    (r : Inside Γ (targetSite α) (α 12) y (57+2^120))
    (body : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ z, PairRows Δ (f x) (f y) z → Inside Δ (targetSite (f ∘ α)) (f (α 12)) z (2^225) →
      Pf Δ .bot d) : Pf Γ .bot (d+1200) := by
  let Ξ := full (Joint.augment (baseList (site Ω)))
  let Λ := withCollection (Operation.base Ξ)
  have k := (setupLaws Λ).map (comp (Select.headExtension (setupTheory Λ)) e)
  refine pad (PairRows.withTags (d:=d+96) k x y ?_) (by omega)
  intro m Δ f i c u v t h g j o
  refine Greatest.Permutation.byParts (Q:=.bot) (e:=d) o (of_decide_eq_true rfl) ?_
  intro s Θ w r₀ b z p
  have e₀ := comp i r₀
  have L := l.map e₀
  have R := r.map e₀
  have F := (a.map e₀).data
  have P : PairRows Θ (w (f x)) (w (f y)) z :=
    ⟨w c,w u,w v,carry r₀ h,carry r₀ g,carry r₀ j,p.both⟩
  have bound := PairRows.below (c:=w c) F.low (k.map e₀) (carry r₀ h)
    L.low R.low (carry r₀ g) (carry r₀ j) (carry r₀ o) p
  exact body e₀ z P (P.eligible (k.map e₀) F L.live R.live bound)

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteRankPairName

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasurePairBase
section


/-! # Ground predicate for an ordered pair of names

For each unordered pair, tag both arguments with the same empty
condition and take the unordered pair of the tags. Applying this
construction three times gives the Kuratowski pair of the names.
The predicate only tests ground sets and their actual tags.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.SeedTests.PairName
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename two three)
open GraphKit (depth)
open Measure.Pinned (targetSite)
open Prepared.Bearing.HeadSite (expanded)
open Force (Pf T K get pad comp carry named tr)
open private Line.rename_comp from Hub.ClassCost
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {Ω : List (HF.Formula 1)} {f : Fin n → Fin m} {α : Fin 19 → Fin n} {w : Force.Site n}
  {B W M δ V p x y z c u v a b : Fin n}
local notation "op" => VonNeumannArithmetic.ordered

def dbl (x y z : Fin n) : HF.Formula n :=
  ex (ex (ex (andF (empty 2) (andF (op x.succ.succ.succ 2 1)
    (andF (op y.succ.succ.succ 2 0) (doubleton 1 0 z.succ.succ.succ))))))

def pair (x y z : Fin n) : HF.Formula n :=
  ex (ex (andF (dbl x.succ.succ x.succ.succ 1)
    (andF (dbl x.succ.succ y.succ.succ 0) (dbl 1 0 z.succ.succ))))

theorem renDbl (f : Fin n → Fin m) (x y z : Fin n) :
    rename f (dbl x y z) = dbl (f x) (f y) (f z) := by
  change rename f (rename (three x y z) (dbl 0 1 2)) = _
  rw [Line.rename_comp,SetArithmetic.three_map]
  rfl

theorem renPair (f : Fin n → Fin m) (x y z : Fin n) :
    rename f (pair x y z) = pair (f x) (f y) (f z) := by
  change rename f (rename (three x y z) (pair 0 1 2)) = _
  rw [Line.rename_comp,SetArithmetic.three_map]
  rfl

theorem pairDepth (x y z : Fin n) : depth (pair x y z) ≤ 100 := by
  change depth (rename (three x y z) (pair 0 1 2)) ≤ 100
  rw [GraphKit.depth_rename]
  decide +kernel

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.SeedTests.PairName
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasurePairBase

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureGraphRule
section



/-! Register the ground trace test before choosing its funding or its witnesses. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.SeedTests
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename)
variable {n m : Nat}

def Child (U x : Fin n) : HF.Formula n :=
  ex (andF (.mem 0 U.succ) (Decide.Graph.tag x.succ 0))

theorem renChild (f : Fin n → Fin m) (U x : Fin n) :
    rename f (Child U x) = Child (f U) (f x) := rfl

/-- A trace row pairs a literal child of U with its image under the graph e.
    The pair name must already be live, and the row has an empty tag. -/
def edgeRow (U e N r : Fin n) :=
  ex (ex (ex (andF (Child U.succ.succ.succ 2)
    (andF (entry e.succ.succ.succ 2 1) (andF (PairName.pair 2 1 0)
      (andF (.mem 0 N.succ.succ.succ) (Decide.Graph.tag 0 r.succ.succ.succ)))))))

namespace GraphTable

def edge : BoundedName.Test 3 := ⟨edgeRow 1 2 3 0,by decide,by decide +kernel⟩

theorem edgeAt (σ : Fin 3 → Fin n) (r : Fin n) :
    edge.atRow σ r = edgeRow (σ 0) (σ 1) (σ 2) r := rfl

end GraphTable
end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.SeedTests
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureGraphRule

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSitePowerCommonDense
section


/-! # Dense rows for the two rank decisions

Each row j asks that, if its child can be forced into y below s, s
already forces it into y. The test is vacuous on malformed rows.
If any extension has the requested membership, use that extension.
Its witness works for every decoding of the row by ordered-pair
injectivity. Otherwise use s itself.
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

def settled (w : Site n) (j y s : Fin n) : HF.Formula n :=
  let W := ((w.map Fin.succ).map Fin.succ).map Fin.succ
  .all (.all (.all ((op 2 1 j.succ.succ.succ).imp
    ((Force.valid W 0).imp ((edge W 0 s.succ.succ.succ).imp
      ((memAt W 0 2 y.succ.succ.succ).imp (memAt W s.succ.succ.succ 2 y.succ.succ.succ)))))))

theorem settledMap (f : Fin n → Fin m) :
    rename f (settled w j y s) = settled (w.map f) (f j) (f y) (f s) := by
  simp only [settled,rename,Atoms.EqLogic.renMem]
  rfl

theorem settledSize (w : Site n) (j y s : Fin n) : depth (settled w j y s) ≤ 100 := by
  let W := ((w.map Fin.succ).map Fin.succ).map Fin.succ
  have m₁ : depth (memAt W 0 2 y.succ.succ.succ) ≤ 86 := Atoms.Mem.memDepth ..
  have m₂ : depth (memAt W s.succ.succ.succ 2 y.succ.succ.succ) ≤ 86 := Atoms.Mem.memDepth ..
  have o := Decide.Graph.ordDepth 2 1 j.succ.succ.succ
  unfold W at m₁ m₂
  simp only [settled,depth,Force.valid,Atoms.EqLogic.edgeDepth]
  omega

theorem read (h : Pf Γ (settled w j y s) 512) (o : Pf Γ (op x c j) 24)
    (vt : Pf Γ (Force.valid w t) 512) (ts : Pf Γ (edge w t s) d)
    (m : Pf Γ (memAt w t x y) e) :
    Pf Γ (memAt w s x y) (max (max d e) 1024+4) := by
  have g := Hit.mk h ((settledSize ..).trans (by decide))
  unfold settled at g
  have a := g.atSlot x
  rw [rename] at a
  have b := a.atSlot c
  rw [rename,rename] at b
  have v := b.atSlot t
  simp only [rename,Atoms.EqLogic.renMem] at v
  have k : Pf Γ ((op x c j).imp ((Force.valid w t).imp ((edge w t s).imp
      ((memAt w t x y).imp (memAt w s x y))))) 518 := v.pf
  exact pad (ap (ap (ap (ap k o) vt) ts) m) (by omega)

private theorem write
    (body : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m},
      Force.extend f Γ Δ → ∀ x c t, Pf Δ (op x c (f j)) 24 →
      Pf Δ (Force.valid (w.map f) t) 512 → Pf Δ (edge (w.map f) t (f s)) 512 →
      Pf Δ (memAt (w.map f) t x (f y)) 0 → Pf Δ (memAt (w.map f) (f s) x (f y)) d) :
    Pf Γ (settled w j y s) (d+20) := by
  let f : Fin n → Fin (n+3) := Fin.succ ∘ Fin.succ ∘ Fin.succ
  let W := w.map f
  let Δ := (Γ.map (rename Fin.succ)).map (rename Fin.succ) |>.map (rename Fin.succ)
  let Ξ := memAt W 0 2 (f y) :: edge W 0 (f s) :: Force.valid W 0 :: op 2 1 (f j) :: Δ
  have e : Force.extend f Γ Ξ := by
    have k {m : Nat} (Γ : List (HF.Formula m)) : Force.extend Fin.succ Γ (Γ.map (rename Fin.succ)) :=
      fun _ h => List.mem_map_of_mem h
    have l := comp (comp (k Γ) (k _)) (k _)
    exact fun a h => .tail _ (.tail _ (.tail _ (.tail _ (l a h))))
  have p := body e 2 1 0 (get (.tail _ (.tail _ (.tail _ List.mem_cons_self))))
    (get (.tail _ (.tail _ List.mem_cons_self))) (get (.tail _ List.mem_cons_self))
    (get List.mem_cons_self)
  exact (done p).imp.imp.imp.imp.all.all.all ((settledSize ..).trans (by decide))

private theorem move (E : Order.EqEnv Γ) (e : Pf Γ (.eq x a) 600)
    (m : Pf Γ (memAt w t x y) 0) : Pf Γ (memAt w t a y) 2048 := by
  let P := memAt (w.map Fin.succ) t.succ 0 y.succ
  let ρ : Fin (n+1) → Fin n := Fin.cases x id
  let σ : Fin (n+1) → Fin n := Fin.cases a id
  have sz : depth P ≤ 86 := Atoms.Mem.memDepth ..
  have k : ∀ i, Pf Γ (.eq (ρ i) (σ i)) 600 := Fin.cases e fun j => pad (E.refl j) (by decide)
  have h := E.substitute P (sz.trans (by decide)) ρ σ k
  simp only [P,Atoms.EqLogic.renMem] at h
  have l : Pf Γ ((memAt w t x y).imp (memAt w t a y)) (600+69+12*depth P) := h
  exact pad (ap l m) (by omega)

theorem atHit (E : Order.EqEnv Γ) (o : Pf Γ (op x c j) 24)
    (m : Pf Γ (memAt w t x y) 0) : Pf Γ (settled w j y t) 2068 := by
  refine write (d:=2048) ?_
  intro l Δ f k x' c' t' o' _ _ _
  have e := (Union.Read.matchRow (E.map k) (x:=f x) (y:=f c) (carry k o) o').1
  exact move (E.map k) e (carryMem k m)

theorem dense (E : Order.EqEnv Γ) (O : Force.Preorder Γ w)
    (vr : Pf Γ (Force.valid w r) 512) (j y : Fin n)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ s, Pf Δ (Force.valid (w.map f) s) 512 → Pf Δ (edge (w.map f) s (f r)) (2^239) →
      Pf Δ (settled (w.map f) (f j) (f y) s) 2068 → Pf Δ .bot d) :
    Pf Γ .bot (d+40) := by
  let P := settled w j y r
  have k := Force.addContext Γ P
  have p := go k r (carryValid k vr) (pad (ap ((O.map k).refl r) (carryValid k vr)) (by decide))
    (get List.mem_cons_self)
  have l : Pf Γ P (d+10+20) := by
    refine write (d:=d+10) ?_
    intro m Δ f e x c t o vt tr h
    have bad := go e t vt (pad tr (by decide)) (atHit (E.map e) o h)
    have size : depth (memAt (w.map f) (f r) x (f y)) ≤ 86 := by
      exact Atoms.Mem.memDepth ..
    apply (Order.extra ((memAt (w.map f) (f r) x (f y)).imp .bot) bad).impI.classical.enlarge _ (by omega)
    simp only [price, depth, K]
    omega
  apply (l.cut p).enlarge _ (by omega)
  have := settledSize w j y r
  unfold P Force.K price
  rw [depth,depth]
  omega

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Power.Recode.Common
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSitePowerCommonDense

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSitePowerCommonPositive
section


/-! # A simultaneous hit supplies the positive test of the second filter -/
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

open private lower from Hub.CodeSiteBuildRows

/-- Every common extension of q and the low condition a extends s. -/
def covers (w : Site n) (q a s : Fin n) : HF.Formula n :=
  let W := w.map Fin.succ
  .all ((Force.valid W 0).imp ((edge W 0 q.succ).imp
    ((edge W 0 a.succ).imp (edge W 0 s.succ))))

theorem coversMap (f : Fin n → Fin m) :
    rename f (covers w q a s) = covers (w.map f) (f q) (f a) (f s) := rfl

theorem coversSize (w : Site n) (q a s : Fin n) : depth (covers w q a s) ≤ 90 := by
  simp only [covers,depth,Force.valid,Atoms.EqLogic.edgeDepth]
  decide

theorem useCover (h : Pf Γ (covers w q a s) 512) (vv : Pf Γ (Force.valid w v) 512)
    (vq : Pf Γ (edge w v q) d) (va : Pf Γ (edge w v a) e) :
    Pf Γ (edge w v s) (max 1024 (max d e)+3) := by
  have hit := Hit.mk h ((coversSize ..).trans (by decide))
  unfold covers at hit
  have f : Pf Γ ((Force.valid w v).imp ((edge w v q).imp
      ((edge w v a).imp (edge w v s)))) 514 := (hit.atSlot v).pf
  exact pad (ap (ap (ap f vv) vq) va) (by omega)

theorem positiveOf (D : Foundation.Data Γ w)
    (vs : Pf Γ (Force.valid w s) 512) (h : Pf Γ (covers w q a s) 512)
    (m : Pf Γ (memAt w s x y) d) :
    Pf Γ (positive w q a x y) (max (2^244) d+14) := by
  let W := w.map Fin.succ
  let Δ := edge W 0 a.succ :: edge W 0 q.succ :: Force.valid W 0 :: Γ.map (rename Fin.succ)
  have k : Force.extend Fin.succ Γ Δ := fun _ u =>
    .tail _ (.tail _ (.tail _ (List.mem_map_of_mem u)))
  have vt : Pf Δ (Force.valid W 0) 512 := get (.tail _ (.tail _ List.mem_cons_self))
  have hs : Pf Δ (covers W q.succ a.succ s.succ) 512 := carry k h
  have ts := useCover (d:=0) (e:=0) hs vt (get (.tail _ List.mem_cons_self))
    (get List.mem_cons_self)
  have xy := lower (D.map k) (carryValid k vs) vt ts (carryMem k m)
  exact pad ((done xy).imp.imp.imp.all ((positiveSize ..).trans (by decide)))
    (by unfold Force.T; omega)

theorem hit (D : Foundation.Data Γ w) (O : Force.Preorder Γ w)
    (vq : Pf Γ (Force.valid w q) 512) (vr : Pf Γ (Force.valid w r) 512)
    (rq : Pf Γ (edge w r q) (2^245)) (ord : Pf Γ (op x c j) 24)
    (m : Pf Γ (memAt w r x y) (2^246+1024))
    (vv : Pf Γ (Force.valid w v) 512) (vr' : Pf Γ (edge w v r) (2^245))
    (va : Pf Γ (edge w v a) 512) (vs : Pf Γ (Force.valid w s) 512)
    (meet : Pf Γ (settled w j y s) 512) (all : Pf Γ (covers w q a s) 512) :
    Pf Γ (positive w q a x y) (2^246+1046) := by
  have vq' := ap (ap (ap (ap (ap (O.trans q r v) vq) vr) vv) vr') rq
  have v' := useCover all vv vq' va
  have xy := lower D vr vv vr' m
  exact pad (positiveOf D vs all (read meet ord vv v' xy)) (by decide)

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Power.Recode.Common
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSitePowerCommonPositive

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSitePowerCommonRequest
section



/-! # A single ground statement for the two simultaneous decision problems

Below t, choose q before the row j and refinement r. At the projection
p of r, a hit consists of a low extension a, a deciding condition s
and a witness of compatibility of r with a. Every common extension of
q and a lies below s.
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

open GraphKit.Orders (cutF dep_cut)
open Measure.Pinned (joint)
open private Line.rename_and Line.rename_ex
  from Hub.ClassCost
open private Union.opening from Hub.CodeSiteRankUnionProjectionRow

def details (w : Site n) (q y H j r p a s : Fin n) : HF.Formula n :=
  andF (andF (.mem a H) (Force.valid w a))
    (andF (andF (edge w a p) (Force.valid w s))
      (andF (settled w j y s) (andF (covers w q a s) (joint w r a))))

def response (w : Site n) (q y H j r p : Fin n) : HF.Formula n :=
  ex (ex (details ((w.map Fin.succ).map Fin.succ)
    q.succ.succ y.succ.succ H.succ.succ j.succ.succ r.succ.succ p.succ.succ 1 0))

def meets (w : Site n) (q y u θ H : Fin n) : HF.Formula n :=
  let W := ((w.map Fin.succ).map Fin.succ).map Fin.succ
  .all (.all (.all ((Force.valid W 2).imp ((edge W 2 q.succ.succ.succ).imp
    ((HF.Formula.mem 1 u.succ.succ.succ).imp ((cutF 2 θ.succ.succ.succ 0).imp
      (response W q.succ.succ.succ y.succ.succ.succ H.succ.succ.succ 1 2 0)))))))

def claim (w : Site n) (u θ H t y : Fin n) : HF.Formula n :=
  let W := w.map Fin.succ
  ex (andF (Force.valid W 0) (andF (edge W 0 t.succ)
    (meets W 0 y.succ u.succ θ.succ H.succ)))

theorem detailsMap (f : Fin n → Fin m) :
    rename f (details w q y H j r p a s) =
      details (w.map f) (f q) (f y) (f H) (f j) (f r) (f p) (f a) (f s) := by
  simp only [details,Line.rename_and,settledMap,coversMap]
  rfl

theorem responseMap (f : Fin n → Fin m) :
    rename f (response w q y H j r p) =
      response (w.map f) (f q) (f y) (f H) (f j) (f r) (f p) := by
  simp only [response,Line.rename_ex,detailsMap]
  rfl

theorem meetsMap (f : Fin n → Fin m) :
    rename f (meets w q y u θ H) = meets (w.map f) (f q) (f y) (f u) (f θ) (f H) := by
  simp only [meets,rename,Order.Compose.renCut,responseMap]
  rfl

theorem claimMap (f : Fin n → Fin m) :
    rename f (claim w u θ H t y) = claim (w.map f) (f u) (f θ) (f H) (f t) (f y) := by
  simp only [claim,Line.rename_ex,Line.rename_and,meetsMap]
  rfl

theorem detailsSize (w : Site n) (q y H j r p a s : Fin n) :
    depth (details w q y H j r p a s) ≤ 140 := by
  have o := settledSize w j y s
  have c := coversSize w q a s
  have joint' : depth (joint w r a) ≤ 90 := of_decide_eq_true rfl
  simp only [details,depth_and,Force.valid,Atoms.EqLogic.edgeDepth,depth]
  omega

theorem responseSize (w : Site n) (q y H j r p : Fin n) :
    depth (response w q y H j r p) ≤ 150 := by
  rw [response,depth_ex,depth_ex]
  exact (Nat.add_le_add_right (Nat.add_le_add_right (detailsSize ..) 3) 3).trans (by decide)

theorem meetsSize (w : Site n) (q y u θ H : Fin n) : depth (meets w q y u θ H) ≤ 160 := by
  have c := dep_cut 2 θ.succ.succ.succ 0
  have r := responseSize (((w.map Fin.succ).map Fin.succ).map Fin.succ)
    q.succ.succ.succ y.succ.succ.succ H.succ.succ.succ 1 2 0
  simp only [meets,depth,Force.valid,Atoms.EqLogic.edgeDepth]
  omega

theorem claimSize (w : Site n) (u θ H t y : Fin n) : depth (claim w u θ H t y) ≤ 180 := by
  have h := meetsSize (w.map Fin.succ) 0 y.succ u.succ θ.succ H.succ
  simp only [claim,depth_ex,depth_and,depth,Force.valid,Atoms.EqLogic.edgeDepth]
  omega

theorem ask (h : Pf Γ (meets w q y u θ H) 512)
    (vr : Pf Γ (Force.valid w r) 512) (rq : Pf Γ (edge w r q) (2^245))
    (hj : Pf Γ (.mem j u) 24) (cut : Pf Γ (cutF r θ p) 24) :
    Hit Γ (response w q y H j r p) (2^245+3) := by
  have g := Hit.mk h ((meetsSize ..).trans (by decide))
  unfold meets at g
  have a := g.atSlot r
  rw [rename] at a
  have b := a.atSlot j
  rw [rename,rename] at b
  have v := b.atSlot p
  simp only [rename,Order.Compose.renCut,responseMap] at v
  have k : Hit Γ ((Force.valid w r).imp ((edge w r q).imp ((HF.Formula.mem j u).imp
      ((cutF r θ p).imp (response w q y H j r p))))) 518 := v
  exact (((k.ap vr).ap rq).ap hj).ap cut

theorem openResponse (h : Hit Γ (response w q y H j r p) e)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ a s v, Pf Δ (.mem a (f H)) 48 → Pf Δ (Force.valid (w.map f) a) 512 →
      Pf Δ (edge (w.map f) a (f p)) 512 → Pf Δ (Force.valid (w.map f) s) 512 →
      Pf Δ (settled (w.map f) (f j) (f y) s) 512 → Pf Δ (covers (w.map f) (f q) a s) 512 →
      Pf Δ (Force.valid (w.map f) v) 512 → Pf Δ (edge (w.map f) v (f r)) 512 →
      Pf Δ (edge (w.map f) v a) 512 → Pf Δ .bot d) :
    Pf Γ .bot (max e d+240) := by
  unfold response at h
  have k := h.opened.opened
  have i := comp (Union.opening h) (Union.opening h.opened)
  unfold details at k
  have l := k.right.right.right.right
  unfold joint at l
  have m := Union.opening l
  have g := l.opened
  unfold Measure.Pinned.together at g
  have decided := carry m k.right.right.left.pf
  have guarantee := carry m k.right.right.right.left.pf
  rw [settledMap] at decided
  rw [coversMap] at guarantee
  have z := go (comp i m) (Fin.succ 1) (Fin.succ 0) 0 (carry m k.left.left.pf)
    (pad (carryValid m k.left.right.pf) (by decide))
    (pad (carryEdge m k.right.left.left.pf) (by decide))
    (pad (carryValid m k.right.left.right.pf) (by decide))
    (pad decided (by decide)) (pad guarantee (by decide))
    (pad g.left.pf (by decide)) (pad g.right.left.pf (by decide)) (pad g.right.right.pf (by decide))
  have t := l.elim (p:=.bot) (e:=d) (done z) (of_decide_eq_true rfl)
  have b := h.opened.elim (p:=.bot) (e:=max 96 d+48) (done t) (of_decide_eq_true rfl)
  exact pad (h.elim (p:=.bot) (e:=max 0 (max 96 d+48)+48) (done b)
    (of_decide_eq_true rfl)) (by omega)

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Power.Recode.Common
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSitePowerCommonRequest

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSitePowerCommonDecision
section


/-! # A hit over the projected condition yields the required row

The lower condition returned by the hit itself serves as the new
singleton label. The common extension witnesses compatibility. Only
the old activation is projected, so the proof never has to identify
two projections obtained by separate choices.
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

open private Union.opening from Hub.CodeSiteRankUnionProjectionRow

def Receiver (Γ : List (HF.Formula n)) (w : Site n) (q y u H r x : Fin n) : Prop :=
  ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ v a, Pf Δ (Force.valid (w.map f) v) 512 →
    Pf Δ (edge (w.map f) v (f r)) (2^245) →
    Pf Δ (.mem a (f H)) 0 → Pf Δ (Force.valid (w.map f) a) 512 →
    Pf Δ (edge (w.map f) v a) 512 →
    Pf Δ (Atoms.EqLogic.active (w.map f) a (f x) (f u)) 512 →
    Pf Δ (positive (w.map f) (f q) a (f x) (f y)) 512 →
    Pf Δ .bot (2^246+1024)

theorem Receiver.map (k : Receiver Γ w q y u H r x) (i : Force.extend f Γ Δ) :
    Receiver Δ (w.map f) (f q) (f y) (f u) (f H) (f r) (f x) :=
  fun j => k (comp i j)

private theorem follow (O : Force.Preorder Γ w) (vp : Pf Γ (Force.valid w p) 512)
    (va : Pf Γ (Force.valid w a) 512) (ax : Pf Γ (edge w a p) 512)
    (ac : Pf Γ (Atoms.EqLogic.active w p x u) (2^240)) :
    Pf Γ (Atoms.EqLogic.active w a x u) (2^240+2^240) := by
  unfold Atoms.EqLogic.active at ac ⊢
  have i := Force.addContext Γ (Atoms.EqLogic.active w p x u)
  have up := Force.active_down (q:=p) (r:=a) (x:=x) (y:=u) (O.map i) (carryValid i vp)
    (carryValid i va) (pad (carryEdge i ax) (by decide)) (get List.mem_cons_self)
  exact up.inlineProof ac

attribute [local irreducible] Atoms.EqLogic.active memAt positive

private theorem deliver (O : Force.Preorder Γ w) (go : Receiver Γ w q y u H r x)
    (vp : Pf Γ (Force.valid w p) 512) (ac : Pf Γ (Atoms.EqLogic.active w p x u) (2^240))
    (lo : Pf Γ (.mem a H) 48) (va : Pf Γ (Force.valid w a) 512) (ax : Pf Γ (edge w a p) 512)
    (vv : Pf Γ (Force.valid w v) 512) (vr : Pf Γ (edge w v r) 512)
    (link : Pf Γ (edge w v a) 512)
    (pos : Pf Γ (positive w q a x y) (2^246+1046)) :
    Pf Γ .bot (2^246+2^242) := by
  let Q := Atoms.EqLogic.active w a x u
  let R := positive w q a x y
  let S := HF.Formula.mem a H
  have j : Force.extend id Γ (S :: Q :: R :: Γ) := Atoms.EqLogic.keep fun _ h =>
    .tail _ (.tail _ (.tail _ h))
  have z := go j v a (carryValid j vv) (pad (carryEdge j vr) (by decide))
    (get List.mem_cons_self) (carryValid j va) (carryEdge j link)
    (get (.tail _ List.mem_cons_self)) (get (.tail _ (.tail _ List.mem_cons_self)))
  have k := (z.inlineProof (Order.extra Q (Order.extra R lo))).inlineProof
    (Order.extra R (follow O vp va ax ac))
  apply (pos.cut k).enlarge _ (by decide)
  have sz := positiveSize w q a x y
  simp only [price,depth,K]
  omega

private theorem atProjection (D : Foundation.Data Γ w) (O : Force.Preorder Γ w)
    (vq : Pf Γ (Force.valid w q) 512) (vr : Pf Γ (Force.valid w r) 512)
    (rq : Pf Γ (edge w r q) (2^245)) (ord : Pf Γ (op x c j) 24)
    (xy : Pf Γ (memAt w r x y) (2^246+1024))
    (go : Receiver Γ w q y u H r x)
    (vp : Pf Γ (Force.valid w p) 512) (ac : Pf Γ (Atoms.EqLogic.active w p x u) (2^240))
    (res : Hit Γ (response w q y H j r p) (2^245+3)) :
    Pf Γ .bot (2^246+2^242+240) := by
  refine openResponse (d:=2^246+2^242) res ?_
  intro m Δ f k a s v lo va ax vs meet all vv vr' link
  have pos := hit (D.map k) (O.map k) (carryValid k vq) (carryValid k vr)
    (carryEdge k rq) (c:=f c) (carry k ord) (carryMem k xy) vv
    (pad vr' (by decide)) link vs meet all
  exact deliver (O.map k) (Receiver.map go k) (carryValid k vp) (carryActive k ac)
    lo va ax vv vr' link pos

private theorem atRow (D : Foundation.Data Γ (targetSite α)) (O : Force.Preorder Γ (targetSite α))
    (st : Union.Stage Γ α u θ H) (hi : CheckRank.Frame Γ (α 11) M)
    (vq : Pf Γ (Force.valid (targetSite α) q) 512)
    (all : Pf Γ (meets (targetSite α) q y u θ H) 512)
    (vr : Pf Γ (Force.valid (targetSite α) r) 512) (rq : Pf Γ (edge (targetSite α) r q) (2^245))
    (act : Pf Γ (Atoms.EqLogic.active (targetSite α) r x u) 512)
    (xy : Pf Γ (memAt (targetSite α) r x y) (2^246+1024))
    (go : Receiver Γ (targetSite α) q y u H r x)
    (ord : Pf Γ (op x c j) 24) (hj : Pf Γ (.mem j u) 24) :
    Pf Γ .bot (2^246+2^243) := by
  refine pad (LowTag.withProjection (w:=targetSite α) (d:=2^246+2^242+240)
    st.low hi st.below st.order st.pair st.law vr (of_decide_eq_true rfl) ?_) (by decide)
  intro m Δ f k p cut _ vp _
  have stage := st.map k
  have cmp : Activity.Compare Δ (targetSite (f ∘ α)) (f H) (f r) p :=
    cut.compare (w:=targetSite (f ∘ α)) (hi.map k) stage.below stage.order stage.pair
  have ac := Activity.project stage.low cmp vp stage.inside (carryActive k act)
  have law := carry k all
  rw [meetsMap] at law
  have res := ask law (carryValid k vr) (carryEdge k rq) (carry k hj) cut.desc.pf
  exact atProjection (D.map k) (O.map k) (carryValid k vq) (carryValid k vr)
    (carryEdge k rq) (c:=f c) (j:=f j) (carry k ord) (carryMem k xy)
    (Receiver.map go k) vp ac res

theorem decision (D : Foundation.Data Γ (targetSite α)) (O : Force.Preorder Γ (targetSite α))
    (st : Union.Stage Γ α u θ H) (hi : CheckRank.Frame Γ (α 11) M)
    (vq : Pf Γ (Force.valid (targetSite α) q) 512)
    (all : Pf Γ (meets (targetSite α) q y u θ H) 512) :
    Decision Γ (targetSite α) q y u H := by
  intro m Δ f k r x vr rq act xy go
  have a := Hit.mk act ((Atoms.EqLogic.activeDepth ..).trans (by decide))
  unfold Atoms.EqLogic.active at a
  have b := a.opened.left
  have i := comp (Union.opening a) (Union.opening b)
  have j := comp k i
  have law := carry j all
  rw [meetsMap] at law
  have result := atRow (α:=((Fin.succ ∘ Fin.succ) ∘ f) ∘ α) (c:=Fin.succ 0) (j:=0)
    (D.map j) (O.map j) (st.map j) (hi.map j) (carryValid j vq) law
    (carryValid i vr) (carryEdge i rq) (carryActive i act) (carryMem i xy)
    (Receiver.map (w:=(targetSite α).map f) (q:=f q) (u:=f u) (H:=f H)
      (r:=r) (x:=x) (y:=f y) go i)
    b.opened.left.pf b.opened.right.pf
  have h := b.elim (p:=.bot) (e:=2^246+2^243) (done result) (of_decide_eq_true rfl)
  exact pad (a.elim (p:=.bot) (e:=max (0+24) (2^246+2^243)+48)
    (done h) (of_decide_eq_true rfl)) (by decide)

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Power.Recode.Common
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSitePowerCommonDecision

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSitePowerCommon
section



/-! # A common simultaneous decision request for both power set arguments

The lower and upper levels differ in the locations of the small rank and
its universe.  Neither is mentioned in the request.  We use only the
level containing the rows, the ambient level, and their common order.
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

open private basis from Hub.CodeSiteBuildRows
open private Union.opening from Hub.CodeSiteRankUnionProjectionRow
open private carryBound from Hub.CodeSiteRankPowerComparison

/-- The available step at an arbitrary extension of the current context. -/
def Dense (Γ : List (HF.Formula n)) (w : Site n) (y : Fin n) : Prop :=
  ∀ {m d} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ {r}, Pf Δ (Force.valid (w.map f) r) 512 → ∀ j,
    (∀ {k} {Ξ : List (HF.Formula k)} {g : Fin m → Fin k}, Force.extend g Δ Ξ →
      ∀ s, Pf Ξ (Force.valid (w.map (g ∘ f)) s) 512 →
      Pf Ξ (edge (w.map (g ∘ f)) s (g r)) (2^239) →
      Pf Ξ (settled (w.map (g ∘ f)) (g j) (g (f y)) s) 2068 → Pf Ξ .bot d) →
    Pf Δ .bot (d+40)

theorem step (E : Order.EqEnv Γ) (O : Force.Preorder Γ w) : Dense Γ w y := by
  intro m d Δ f i r vr j go
  exact dense (E.map i) (O.map i) vr j (f y) go

/-- The residual bounded simultaneous meeting problem. The starting
condition is arbitrary. The densely available single step is supplied. -/
def Simultaneous (Ω : List (HF.Formula 1)) : Prop :=
  ∀ {n} {Γ : List (HF.Formula n)} {α : Fin 19 → Fin n},
    Force.extend α (expanded (target (site Ω))) Γ →
    ∀ {θ H u β M t y}, CheckRank.Frame Γ θ H → CheckRank.Frame Γ (α 11) M →
    Order.Frame Γ (α 11) (α 14) (α 15) →
    Pf Γ (.mem θ (α 11)) 24 → Pf Γ (.mem β θ) 24 → Pf Γ (bounded u β) 24 →
    Pf Γ (good θ) 48 → Pf Γ (Force.valid (targetSite α) t) 512 →
    Pf Γ (Force.named (targetSite α) y) 512 → Dense Γ (targetSite α) y →
    Pf Γ (claim (targetSite α) u θ H t y) (2^249+2^247)

private theorem respond
    (D : Foundation.Data Γ (targetSite α)) (O : Force.Preorder Γ (targetSite α))
    (st : Union.Stage Γ α u θ H) (hi : CheckRank.Frame Γ (α 11) M)
    (h : Pf Γ (claim (targetSite α) u θ H t y) (2^249+2^247))
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ q, Pf Δ (Force.valid (targetSite (f ∘ α)) q) 512 →
        Pf Δ (edge (targetSite (f ∘ α)) q (f t)) 512 →
        Decision Δ (targetSite (f ∘ α)) q (f y) (f u) (f H) →
        Pf Δ .bot (2^248+2048)) :
    Pf Γ .bot (2^249+2^248) := by
  have a := Hit.mk h ((claimSize ..).trans (by decide))
  unfold claim at a
  have i := Union.opening a
  have vq := pad a.opened.left.pf (show 0+24 ≤ 512 by decide)
  have z := go i 0 vq (pad a.opened.right.left.pf (by decide))
    (decision (α:=Fin.succ ∘ α) (D.map i) (O.map i) (st.map i) (hi.map i) vq
      (pad a.opened.right.right.pf (by decide)))
  exact pad (a.elim (p:=.bot) (e:=2^248+2048) (done z) (of_decide_eq_true rfl)) (by decide)

private theorem atQuery (run : Simultaneous Ω)
    (ctx : Force.extend α (expanded (target (site Ω))) Γ)
    (lo : CheckRank.Frame Γ θ H) (hi : CheckRank.Frame Γ (α 11) M)
    (O : Order.Frame Γ (α 11) (α 14) (α 15))
    (lt : Pf Γ (.mem θ (α 11)) 24) (sm : Pf Γ (.mem β θ) 24)
    (bd : Pf Γ (bounded u β) 24) (gh : Pf Γ (good θ) 48)
    (i : Force.extend f Γ Δ) {t y : Fin m}
    (vt : Pf Δ (Force.valid (targetSite (f ∘ α)) t) 512)
    (ly : Pf Δ (Force.named (targetSite (f ∘ α)) y) 512) :
    Pf Δ (claim (targetSite (f ∘ α)) (f u) (f θ) (f H) t y) (2^249+2^247) :=
  run (comp ctx i) (lo.map i) (hi.map i) (O.map i) (carry i lt) (carry i sm)
    (carryBound i bd) (carryGood i gh) vt ly
    (step (lo.map i).ground.equality (Union.preorderAt (comp ctx i)))

theorem lowerHead (run : Simultaneous Ω) : AtHead Ω := by
  intro n Γ α e U W M un u β θ H st lt bd gh m Δ f i t y vt ly go
  have h := atQuery run e st.low un.data.high st.order st.below lt bd gh i vt ly
  exact respond (α:=f ∘ α) (basis (comp e i)) (Union.preorderAt (comp e i))
    (st.map i) (un.data.high.map i) h go

theorem upperHead (run : Simultaneous Ω) : Upper.AtHead Ω := by
  intro n Γ α e U W L M un u β θ H st lt bd gh m Δ f i t y vt ly go
  have h := atQuery run e st.low un.data.high st.order st.below lt bd gh i vt ly
  have B := basis (comp e i)
  have O := Union.preorderAt (comp e i)
  exact respond (α:=f ∘ Upper.index α L) B O
    (st.map i) (un.data.high.map i) h go

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Power.Recode.Common
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSitePowerCommon

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSitePowerCommonUnion
section



/-! # Joint extensions over an arbitrary regular head

A common history gives both the high diagonal and the refinement at
the head.  Form the union in the original ground model and use the
support bounds at the two regular levels. No special position in the
list of distinguished ordinals is used here.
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

open Q5Bounds.Frontend.SetProof.Order
open Order.Compose
open GraphKit.Orders (cutF stepF regularF dep_cut dep_step dep_relation relationF)
open Atoms.Equation (Unions)
open Measure.Pinned (joint)
open private Line.rename_and Line.rename_ex Line.rename_comp
  from Hub.ClassCost
variable {b g z : Fin n}

/-- Structural data shared by restriction, union and lifting. -/
structure Region (Γ : List (HF.Formula n)) (w : Site n) (θ H b M : Fin n) : Prop where
  lo : CheckRank.Frame Γ θ H
  hi : CheckRank.Frame Γ b M
  env : Order.Compose.Joint.Ordinals.Inputs Γ
  pair : pairLaw n ∈ Γ
  un : Unions Γ
  table : Order.Frame Γ b w.carrier w.order
  lt : Pf Γ (.mem θ b) 24

theorem Region.map (Z : Region Γ w θ H b M) (i : Force.extend f Γ Δ) :
    Region Δ (w.map f) (f θ) (f H) (f b) (f M) :=
  ⟨Z.lo.map i,Z.hi.map i,Z.env.map i,Graph.carryPair i Z.pair,Z.un.map i,
    Z.table.map i,carry i Z.lt⟩

theorem jointMap (f : Fin n → Fin m) :
    rename f (joint w r a) = joint (w.map f) (f r) (f a) := by
  simp only [joint,Measure.Pinned.together,Line.rename_ex,Line.rename_and,
    Force.valid,Force.edge,Order.renameEntry,rename]
  rfl

open Atoms.Equation (makeSet openOne)

theorem Region.united (Z : Region Γ w θ H b M)
    (lt : Pf Γ (.mem θ b) 0) (hist : Pf Γ (history g b) 0)
    (hi : Pf Γ (stepF g b r r) 0) (lo : Pf Γ (stepF g θ a p) 0)
    (cut : Hit Γ (cutF r θ p) 24) :
    Pf Γ (joint w r a) (2^200+696) := by
  refine openOne (q:=joint w r a) (e:=2^200+648) (makeSet Z.pair r a)
    (of_decide_eq_true rfl) (of_decide_eq_true rfl) ?_
  intro Ξ i h
  rw [jointMap]
  refine openOne (q:=joint (w.map Fin.succ) r.succ a.succ)
    (e:=2^200+600) ((Z.un.map i).give 0)
    (of_decide_eq_true rfl) (of_decide_eq_true rfl) ?_
  intro Θ j u
  rw [jointMap]
  have k := comp i j
  have R := Z.map k
  have hs := carry k hist
  rw [renameHistory] at hs
  have s := stepCarry k hi
  have t := stepCarry k lo
  have support := Order.Compose.Joint.Ordinals.unionSupport (p:=1) (z:=0) R.env
    R.hi.reg (carry k lt) s t (carry j h) u
  have rev : Order.Compose.Joint.Reverse Θ θ.succ.succ :=
    R.env.reverse (pad (ordOfReg R.lo.reg) (by decide))
  exact Order.Compose.Joint.atHead ((w.map Fin.succ).map Fin.succ) R.table R.pair
    R.env.ground rev R.lo.reg R.hi.reg (carry k lt) hs s t (cut.shiftCut k).pf support

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Power.Recode.Common
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSitePowerCommonUnion

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSitePowerCommonRestrict
section




/-! # Lifting an ambient comparison at a regular head

Restrict the comparison to the smaller height. Its left endpoint is in
the level and its right endpoint is a restriction already, so both are
fixed. The resulting comparison is precisely the input to union.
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

open Q5Bounds.Frontend.SetProof.Order
open Order.Compose
open GraphKit.Orders (cutF stepF regularF dep_cut dep_step dep_relation relationF)
open Atoms.Equation (Unions)
open Measure.Pinned (joint)
open private Line.rename_and Line.rename_ex Line.rename_comp
  from Hub.ClassCost
variable {b g z : Fin n}

open private Prepared.Bearing.HeadSite.Five.fixedLow
  from Hub.CodeSiteChooseFire
open Prepared.Bearing.HeadSite.Five (orderedStep)

private theorem fixedRight (h : Hit Γ (cutF r θ p) 24) :
    Pf Γ (cutF p θ p) 256 := by
  let P := HF.Formula.mem 0 p.succ
  let Q := Order.Compose.belongs 0 p.succ θ.succ
  have i := added P Γ
  have v : Pf (P :: Γ.map (rename Fin.succ)) P 0 := get List.mem_cons_self
  have t := (h.shiftCut i).was (w:=0) v
  have k : Hit (Q :: Γ.map (rename Fin.succ)) Q 0 := by
    have d := GraphKit.Orders.dep_in 0 θ.succ
    exact ⟨get List.mem_cons_self,by simp only [Q,Order.Compose.belongs,depth_and,depth]; omega⟩
  have u := (((done v).leftRight (done t.right.pf)).imp.leftRight (done k.left.pf).imp).all
  exact pad (u (small (dep_cut ..))) (by decide)

attribute [local irreducible] stepF regularF cutF Order.Compose.raw

private theorem restricted (Z : Region Γ w θ H b M)
    (lt : Pf Γ (.mem θ b) 0) (hi : Pf Γ (stepF g b r r) 0)
    (lo : Pf Γ (stepF g b a p) 0) (cut : Hit Γ (cutF r θ p) 24)
    (mem : Pf Γ (.mem a H) 48) : Pf Γ (stepF g θ a p) (2^158) := by
  let A := cutF a θ a
  let B := cutF p θ p
  let C := Order.Compose.raw p
  have i : Force.extend id Γ (C :: B :: A :: Γ) := comp (Force.addContext Γ A)
    (comp (Force.addContext _ B) (Force.addContext _ C))
  have l := Prepared.Bearing.HeadSite.Five.fixedLow Z.lo.ground (pad (ordOfReg Z.lo.reg) (by decide))
    (pad (inOfMem Z.lo.lev mem) (by decide))
  have k := rawCut cut (Order.Compose.unpack hi).right.right.left
  have z := Z.map i
  have u := orderedStep (g:=g) (s:=b) (t:=θ) (x:=a) (y:=p) (a:=a) (b:=p)
    z.env.ground (pad z.lo.reg (by decide)) (pad z.hi.reg (by decide))
    (carry i lt) (stepCarry i lo)
    ⟨get List.mem_cons_self,Order.Compose.small (depthRaw p)⟩
    ⟨get (.tail _ (.tail _ List.mem_cons_self)),Order.Compose.small (dep_cut ..)⟩
    ⟨get (.tail _ List.mem_cons_self),Order.Compose.small (dep_cut ..)⟩
  exact pad (((u.inlineProof (Order.extra B (Order.extra A k))).inlineProof
    (Order.extra A (fixedRight cut))).inlineProof l)
    (by decide)

theorem Region.joinHigh (Z : Region Γ w θ H b M) (hist : Pf Γ (history g b) 0)
    (hi : Pf Γ (stepF g b r r) 0) (lo : Pf Γ (stepF g b a p) 0)
    (cut : Hit Γ (cutF r θ p) 24) (mem : Pf Γ (.mem a H) 48) :
    Pf Γ (joint w r a) (2^201) := by
  let A := HF.Formula.mem θ b
  let B := stepF g θ a p
  have i := Force.addContext Γ A
  have j := comp i (Force.addContext _ B)
  have l := restricted (Z.map i) (get List.mem_cons_self) (stepCarry i hi)
    (stepCarry i lo) (cut.shiftCut i) (carry i mem)
  have u := (Z.map j).united (g:=g) (a:=a) (p:=p) (r:=r)
    (get (.tail _ List.mem_cons_self)) (Order.extra B (Order.extra A hist))
    (stepCarry j hi) (get List.mem_cons_self) (cut.shiftCut j)
  exact pad ((u.inlineProof l).inlineProof Z.lt) (by decide)

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Power.Recode.Common
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSitePowerCommonRestrict

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSitePowerCommonLift
section



/-! # Lift any low refinement of a projection

Open the high diagonal once.  Change the history of the other edge
to that very witness before using the regular-head union theorem.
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

open Q5Bounds.Frontend.SetProof.Order
open Order.Compose
open GraphKit.Orders (cutF stepF regularF dep_cut dep_step dep_relation relationF)
open Atoms.Equation (Unions)
open Measure.Pinned (joint)
open private Line.rename_and Line.rename_ex Line.rename_comp
  from Hub.ClassCost
variable {b g z : Fin n}

open private LowTag.Cut.readEdge from Hub.CodeJointLowCut
open private Order.spec from Hub.CodeSetOrderPairs
open Greatest.Permutation.Mixed (carryLaw)
open Prepared.Bearing.HeadSite.Five.HistoryTable (atOrdinal)

private theorem diagonal (Z : Region Γ w θ H b M) (vr : Pf Γ (Force.valid w r) 512) :
    Hit Γ (ex (Order.witness b r r)) 513 := by
  have s : depth GraphKit.Orders.carrierF ≤ 420 := (dep_relation 1 0 0).trans (by decide)
  have k := (Order.spec Z.table.carrier r s).1
  rw [renameCarrier] at k
  exact ⟨ap k vr,small (dep_relation b r r)⟩

attribute [local irreducible] stepF regularF cutF history

private theorem synchronized (Z : Region Γ w θ H b M)
    (law : Order.closed n Order.Change.law ∈ Γ)
    (state : Hit Γ (Order.record g b r r) 0)
    (cut : Hit Γ (cutF r θ p) 24) (mem : Pf Γ (.mem a H) 48)
    (edgeAP : Pf Γ (edge w a p) 512) : Pf Γ (joint w r a) (2^226) := by
  let A := history g b
  let B := stepF g b r r
  let C := stepF g b a p
  have i : Force.extend id Γ (C :: B :: A :: Γ) := comp (Force.addContext Γ A)
    (comp (Force.addContext _ B) (Force.addContext _ C))
  have read := LowTag.Cut.readEdge (w:=w) Z.env.ground.equality Z.table edgeAP
  have step := atOrdinal law (pad (ordOfReg Z.hi.reg) (by decide))
    (pad state.left.pf (by decide)) (pad read (by decide))
  have h := (Z.map i).joinHigh (g:=g) (a:=a) (p:=p) (r:=r)
    (get (.tail _ (.tail _ List.mem_cons_self))) (get (.tail _ List.mem_cons_self))
    (get List.mem_cons_self) (cut.shiftCut i) (carry i mem)
  exact pad (((h.inlineProof (Order.extra B (Order.extra A step))).inlineProof
    (Order.extra A state.right.pf)).inlineProof state.left.pf) (by decide)

/-- Every small condition below a cut is compatible with the original
condition, including when the original lies strictly below the chosen
simultaneous refinement. -/
theorem Region.lift (Z : Region Γ w θ H b M) (law : Order.closed n Order.Change.law ∈ Γ)
    (vr : Pf Γ (Force.valid w r) 512)
    (cut : Hit Γ (cutF r θ p) 24) (mem : Pf Γ (.mem a H) 48)
    (edgeAP : Pf Γ (edge w a p) 512) : Pf Γ (joint w r a) (2^226+48) := by
  have z := diagonal Z vr
  have i := added (Order.witness b r r) Γ
  refine z.elim (p:=joint w r a) (e:=2^226) ?_ (of_decide_eq_true rfl)
  rw [jointMap]
  exact done (synchronized (g:=0) (Z.map i) (carryLaw i law) z.opened (cut.shiftCut i)
    (carry i mem) (carryEdge i edgeAP))

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Power.Recode.Common
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSitePowerCommonLift

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSitePowerCommonRegistered
section


/-! # The regular-head lifting rules in the target context

Both ordinal inductions and the history change rule are already
registered, so the lifting step introduces no additional site tests.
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

open Q5Bounds.Frontend.SetProof.Order
open Order.Compose
open GraphKit.Orders (cutF stepF regularF dep_cut dep_step dep_relation relationF)
open Atoms.Equation (Unions)
open Measure.Pinned (joint)
open private Line.rename_and Line.rename_ex Line.rename_comp
  from Hub.ClassCost
variable {b g z : Fin n}

open Order.Compose.Joint.Ordinals (headClosed)
open private Prepared.Bearing.HeadSite.Five.ordinalRule
  from Hub.CodeSiteSeedImage

theorem registered (e : Force.extend α (expanded (target (site Ω))) Γ)
    (lo : CheckRank.Frame Γ θ H) (hi : CheckRank.Frame Γ (α 11) M)
    (O : Order.Frame Γ (α 11) (α 14) (α 15)) (lt : Pf Γ (.mem θ (α 11)) 24) :
    Region Γ (targetSite α) θ H (α 11) M ∧ Order.closed n Order.Change.law ∈ Γ := by
  let Λ := Prepared.Bearing.HeadSite.Five.initial (site Ω)
  have c := (headClosed (setupTheory Λ)).map e
  have left := Prepared.Bearing.HeadSite.Five.ordinalRule
    (r:=GroundRules.left) (endowed Ω) (.tail _ List.mem_cons_self)
  have right := Prepared.Bearing.HeadSite.Five.ordinalRule
    (r:=GroundRules.right) (endowed Ω) (.tail _ (.tail _ List.mem_cons_self))
  have laws : Order.Compose.Joint.Ordinals.Inputs Γ :=
    ⟨lo.ground,c _ (setupExt _),c _ (setupKept left),c _ (setupKept right)⟩
  have change : closedAtInput Order.Change.law ∈ setupTheory Λ :=
    inputKept (.tail _ (.tail _ (.tail _ List.mem_cons_self)))
  exact ⟨⟨lo,hi,laws,c _ (inputPairing _),c _ (unionAtInput _),O,lt⟩,c _ change⟩

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Power.Recode.Common
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSitePowerCommonRegistered

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSitePowerCommonPredense
section


/-! # Compatibility-free predensity statement

The row index, the projection and the deciding condition are all
ground objects. Joint extensions are absent from this demand. They
will be constructed from the height, the cut and the small edge.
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

open Q5Bounds.Frontend.SetProof.Order
open Order.Compose
open GraphKit.Orders (cutF stepF regularF dep_cut dep_step dep_relation relationF)
open Atoms.Equation (Unions)
open Measure.Pinned (joint)
open private Line.rename_and Line.rename_ex Line.rename_comp
  from Hub.ClassCost
variable {b g z : Fin n}

def packet (w : Site n) (q y H j p a s : Fin n) : HF.Formula n :=
  andF (andF (.mem a H) (Force.valid w a))
    (andF (andF (edge w a p) (Force.valid w s))
      (andF (settled w j y s) (covers w q a s)))

def choose (w : Site n) (q y H j p : Fin n) : HF.Formula n :=
  ex (ex (packet ((w.map Fin.succ).map Fin.succ)
    q.succ.succ y.succ.succ H.succ.succ j.succ.succ p.succ.succ 1 0))

def rows (w : Site n) (q y u θ H : Fin n) : HF.Formula n :=
  let W := ((w.map Fin.succ).map Fin.succ).map Fin.succ
  .all (.all (.all ((Force.valid W 2).imp ((edge W 2 q.succ.succ.succ).imp
    ((HF.Formula.mem 1 u.succ.succ.succ).imp ((cutF 2 θ.succ.succ.succ 0).imp
      (choose W q.succ.succ.succ y.succ.succ.succ H.succ.succ.succ 1 0)))))))

def predense (w : Site n) (u θ H t y : Fin n) : HF.Formula n :=
  let W := w.map Fin.succ
  ex (andF (Force.valid W 0) (andF (edge W 0 t.succ)
    (rows W 0 y.succ u.succ θ.succ H.succ)))

theorem packetMap (f : Fin n → Fin m) :
    rename f (packet w q y H j p a s) =
      packet (w.map f) (f q) (f y) (f H) (f j) (f p) (f a) (f s) := by
  simp only [packet,Line.rename_and,settledMap,coversMap]
  rfl

theorem chooseMap (f : Fin n → Fin m) :
    rename f (choose w q y H j p) =
      choose (w.map f) (f q) (f y) (f H) (f j) (f p) := by
  simp only [choose,Line.rename_ex,packetMap]
  rfl

theorem rowsMap (f : Fin n → Fin m) :
    rename f (rows w q y u θ H) =
      rows (w.map f) (f q) (f y) (f u) (f θ) (f H) := by
  simp only [rows,rename,renCut,chooseMap]
  rfl

theorem predenseMap (f : Fin n → Fin m) :
    rename f (predense w u θ H t y) =
      predense (w.map f) (f u) (f θ) (f H) (f t) (f y) := by
  simp only [predense,Line.rename_ex,Line.rename_and,rowsMap]
  rfl

theorem packetSize (w : Site n) (q y H j p a s : Fin n) :
    depth (packet w q y H j p a s) ≤ 140 := by
  have o := settledSize w j y s
  have c := coversSize w q a s
  simp only [packet,depth_and,Force.valid,Atoms.EqLogic.edgeDepth,depth]
  omega

theorem chooseSize (w : Site n) (q y H j p : Fin n) :
    depth (choose w q y H j p) ≤ 150 := by
  rw [choose,depth_ex,depth_ex]
  exact (Nat.add_le_add_right (Nat.add_le_add_right (packetSize ..) 3) 3).trans (by decide)

theorem rowsSize (w : Site n) (q y u θ H : Fin n) :
    depth (rows w q y u θ H) ≤ 160 := by
  have c := dep_cut 2 θ.succ.succ.succ 0
  have r := chooseSize (((w.map Fin.succ).map Fin.succ).map Fin.succ)
    q.succ.succ.succ y.succ.succ.succ H.succ.succ.succ 1 0
  simp only [rows,depth,Force.valid,Atoms.EqLogic.edgeDepth]
  omega

theorem predenseSize (w : Site n) (u θ H t y : Fin n) :
    depth (predense w u θ H t y) ≤ 180 := by
  have h := rowsSize (w.map Fin.succ) 0 y.succ u.succ θ.succ H.succ
  simp only [predense,depth_ex,depth_and,depth,Force.valid,Atoms.EqLogic.edgeDepth]
  omega

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Power.Recode.Common
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSitePowerCommonPredense

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSitePowerCommonBridge
section


/-! # Feed a single predensity deduction to both ranks

Every witness is retained at its original address. In particular, lifting
uses the actual low edge from the packet that carried the dense hit.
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

open Q5Bounds.Frontend.SetProof.Order
open Order.Compose
open GraphKit.Orders (cutF stepF regularF dep_cut dep_step dep_relation relationF)
open Atoms.Equation (Unions)
open Measure.Pinned (joint)
open private Line.rename_and Line.rename_ex Line.rename_comp
  from Hub.ClassCost
variable {b g z : Fin n}

open Greatest.Permutation.Mixed (carryLaw)

/-- Keep the witness of the existential, proving only the new body. -/
private theorem retain {P Q : HF.Formula (n+1)}
    (a : Hit Γ (ex P) d)
    (body : ∀ {Ξ : List (HF.Formula (n+1))}, Force.extend Fin.succ Γ Ξ →
      Hit Ξ P 0 → Goal Ξ Q e) : Goal Γ (ex Q) (max d (e+12)+48) := by
  intro sz
  have r := body (added P Γ) a.opened (by rw [depth_ex] at sz; omega)
  exact a.elim (e:=e+12) (done (r.exFresh (Order.fits sz))) sz

attribute [local irreducible] settled covers joint

private theorem completePacket (Z : Region Γ w θ H b M) (law : Order.closed n Order.Change.law ∈ Γ)
    (vr : Pf Γ (Force.valid w r) 512) (cut : Hit Γ (cutF r θ p) 24)
    (h : Hit Γ (packet w q y H j p a s) 0) :
    Goal Γ (details w q y H j r p a s) (2^227) := by
  unfold packet at h
  have l := Z.lift law vr cut h.left.left.pf (pad h.right.left.left.pf (by decide))
  have k := (done h.right.right.right.pf).leftRight (done l)
  have v := (done h.right.right.left.pf).leftRight k
  have t := (done h.left.pf).leftRight ((done h.right.left.pf).leftRight v)
  exact t.raise (by decide)

private theorem completeResponse (Z : Region Γ w θ H b M) (law : Order.closed n Order.Change.law ∈ Γ)
    (vr : Pf Γ (Force.valid w r) 512) (cut : Hit Γ (cutF r θ p) 24)
    (h : Hit Γ (choose w q y H j p) 58) :
    Goal Γ (response w q y H j r p) (2^228) := by
  unfold choose at h
  unfold response
  refine Goal.raise (d:=max 58 (max 0 (2^227+12)+48+12)+48) ?_ (by decide)
  refine retain (e:=max 0 (2^227+12)+48) h ?_
  intro Ξ i k
  refine retain (e:=2^227) k ?_
  intro Θ l v
  have g := comp i l
  have hi := carryValid g vr
  have c := cut.shiftCut g
  exact completePacket (q:=q.succ.succ) (y:=y.succ.succ) (a:=1) (s:=0)
    (j:=j.succ.succ) (p:=p.succ.succ) (Z.map g) (carryLaw g law)
    hi c v

private theorem atCondition (Z : Region Γ w θ H b M) (law : Order.closed n Order.Change.law ∈ Γ)
    (h : Hit Γ ((Force.valid w r).imp ((edge w r q).imp ((HF.Formula.mem j u).imp
      ((cutF r θ p).imp (choose w q y H j p))))) 54) :
    Goal Γ ((Force.valid w r).imp ((edge w r q).imp ((HF.Formula.mem j u).imp
      ((cutF r θ p).imp (response w q y H j r p))))) (2^228+8) := by
  let X := Force.valid w r
  let Y := edge w r q
  let U := HF.Formula.mem j u
  let C := cutF r θ p
  have i : Force.extend id Γ (C :: U :: Y :: X :: Γ) :=
    Atoms.EqLogic.keep fun _ k => .tail _ (.tail _ (.tail _ (.tail _ k)))
  have z := completeResponse (r:=r) (j:=j) (q:=q) (y:=y) (p:=p) (Z.map i)
    (carryLaw i law) (get (.tail _ (.tail _ (.tail _ List.mem_cons_self))))
    ⟨get List.mem_cons_self,small (dep_cut ..)⟩ h.start.start.start.start
  exact z.imp.imp.imp.imp

private theorem completeRows (Z : Region Γ w θ H b M) (law : Order.closed n Order.Change.law ∈ Γ)
    (h : Hit Γ (rows w q y u θ H) 48) :
    Goal Γ (meets w q y u θ H) (2^228+20) := by
  unfold rows at h
  have i := comp (Order.Compose.up Γ) (comp (Order.Compose.up _) (Order.Compose.up _))
  have z := atCondition (r:=2) (j:=1) (p:=0) (q:=q.succ.succ.succ)
    (y:=y.succ.succ.succ) (u:=u.succ.succ.succ) (Z.map i) (carryLaw i law)
    h.fresh.fresh.fresh
  exact z.all.all.all

theorem Region.complete (Z : Region Γ w θ H b M) (law : Order.closed n Order.Change.law ∈ Γ)
    (h : Pf Γ (predense w u θ H t y) (2^249)) :
    Pf Γ (claim w u θ H t y) (2^249+2^247) := by
  have k := Hit.mk h (small (predenseSize ..))
  unfold predense at k
  apply pad (d:=max (2^249) (2^229+12)+48) _ (by decide)
  have sz := small (claimSize w u θ H t y)
  unfold claim at sz ⊢
  refine retain (e:=2^229) k ?_ sz
  intro Ξ i h₁
  have v := completeRows (q:=0) (y:=y.succ) (u:=u.succ) (Z.map i) (carryLaw i law)
    h₁.right.right
  exact ((done h₁.left.pf).leftRight ((done h₁.right.left.pf).leftRight v)).raise (by decide)

/-- One refinement meeting the rows at the projected heads. -/
def Predensity (Ω : List (HF.Formula 1)) : Prop :=
  ∀ {n} {Γ : List (HF.Formula n)} {α : Fin 19 → Fin n},
    Force.extend α (expanded (target (site Ω))) Γ →
    ∀ {θ H u β M t y}, CheckRank.Frame Γ θ H → CheckRank.Frame Γ (α 11) M →
    Order.Frame Γ (α 11) (α 14) (α 15) →
    Pf Γ (.mem θ (α 11)) 24 → Pf Γ (.mem β θ) 24 → Pf Γ (bounded u β) 24 →
    Pf Γ (good θ) 48 → Pf Γ (Force.valid (targetSite α) t) 512 →
    Pf Γ (Force.named (targetSite α) y) 512 → Dense Γ (targetSite α) y →
    Pf Γ (predense (targetSite α) u θ H t y) (2^249)

theorem simultaneous (run : Predensity Ω) : Simultaneous Ω := by
  intro n Γ α e θ H u β M t y lo hi o lt b bd gh vt ly step
  obtain ⟨z,k⟩ := registered e lo hi o lt
  exact z.complete k (run e lo hi o lt b bd gh vt ly step)

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Power.Recode.Common
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSitePowerCommonBridge

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteBoundedSelector
section



/-! # The two bounded tables for the Choice selector -/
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
open CodeInduction.ForcedFinish
open private Line.rename_and Line.rename_ex Line.rename_comp
  from Hub.ClassCost
variable {n m d h : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {w : Site n} {f : Fin n → Fin m} {Ω : List (HF.Formula 1)}
  {W κ L b M U x y c p : Fin n} {q : HF.Formula n}
open Measure.Pinned (targetSite)
open Prepared.Bearing.HeadSite (expanded)
open Atoms.EqLogic (activeDepth)
variable {α : Fin 19 → Fin n} {s r t z u v a j : Fin n}

open Force (tr valid edge carryValid carryEdge carryTr N)
open Atoms.EqLogic (eqAt memAt active carryEq)
open Foundation (carryMem)

namespace Transversal
open Source.Forcing.Realize.Selector (indexF selectorF indexDepth selectorDepth)
open Q5Bounds.Choice.SetForcing.Atomic (five mapFive)
variable {A S σ C R θ J : Fin n}

def selection : BoundedName.Test 5 :=
  ⟨selectorF,by decide,selectorDepth.trans (by decide)⟩

def possible : BoundedName.Test 6 :=
  ⟨indexF,by decide,indexDepth.trans (by decide)⟩

def selectionSlots (A S σ C R : Fin n) := five A S σ C R

def indexSlots (x p S σ C R : Fin n) : Fin 6 → Fin n :=
  Fin.cases x (five p S σ C R)

theorem selectionMap (f : Fin n → Fin m) :
    f ∘ selectionSlots A S σ C R = selectionSlots (f A) (f S) (f σ) (f C) (f R) :=
  mapFive ..

theorem indexMap (f : Fin n → Fin m) :
    f ∘ indexSlots x p S σ C R = indexSlots (f x) (f p) (f S) (f σ) (f C) (f R) := by
  apply funext
  refine Fin.cases rfl ?_
  intro i
  exact congrFun (mapFive f p S σ C R) i

theorem withPossible (e : Force.extend α (expanded (target (site Ω))) Γ)
    (paid : closedAtInput possible.rule.sentence ∈ Ω)
    (x p S σ C R : Fin n)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ z, BoundedName.Table Δ possible (indexSlots (f x) (f p) (f S) (f σ) (f C) (f R)) (f σ) z →
      Pf Δ .bot d) : Pf Γ .bot (d+96) := by
  refine BoundedName.withTable (P:=possible) (BoundedName.receipt e paid) List.mem_cons_self
    (indexSlots x p S σ C R) σ ?_
  intro m Δ f i z t
  rw [indexMap] at t
  exact go i z t

theorem withSelection (e : Force.extend α (expanded (target (site Ω))) Γ)
    (paid : closedAtInput selection.rule.sentence ∈ Ω)
    (u : Universe Γ α U W M) (s : Union.Stage Γ α A θ J)
    (S σ C R : Fin n)
    (legal : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ z, BoundedName.Table Δ selection (selectionSlots (f A) (f S) (f σ) (f C) (f R)) (f J) z →
        Live.Rows Δ (targetSite (f ∘ α)) z)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ z, Inside Δ (targetSite (f ∘ α)) (f (α 12)) z (2^243) →
        BoundedName.Table Δ selection (selectionSlots (f A) (f S) (f σ) (f C) (f R)) (f J) z →
          Pf Δ .bot d) :
    Pf Γ .bot (d+96) := by
  refine BoundedName.withName selection (selectionSlots A S σ C R) e paid u s ?_ ?_
  · intro m Δ f i z t
    rw [selectionMap] at t
    exact legal i z t
  · intro m Δ f i z inside t
    rw [selectionMap] at t
    exact go i z inside t

end Transversal
end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteBoundedSelector

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteSelectorStage
section



/-! # Two membership inductions for the low selector

A coordinate above the bound on a name is chosen before any condition.
After a condition has arrived, another induction selects a minimal
member of the table of possible hits. Neither step needs to form a
new set of candidates. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Transversal
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename two)
open GraphKit (depth depth_and depth_ex depth_rename)
open GraphKit.Orders (regularF coordinateF dep_coord)
open Order.Compose (Hit Goal done level regDepth ordOfReg trans small renReg renCoord)
open Force (Pf get ap pad carry comp)
open Decide
open private Line.rename_and Line.rename_ex Line.rename_comp
  from Hub.ClassCost
open private Union.above Union.offer Union.opening
  from Hub.CodeSiteRankUnionProjectionRow
open Line.Ground (inductionF progressiveF beforeF)
open GroundRules (Ready Rule)
open Q5Bounds.Theory (ordinalFormula)
open Prepared.Bearing.HeadSite (expanded)
variable {n m d h : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {κ β x y i D : Fin n} {f : Fin n → Fin m} {Ω : List (HF.Formula 1)}
    {α : Fin 19 → Fin n}

private def avoid (κ β x : Fin n) :=
  HF.Formula.imp (.mem x κ) (.imp (.mem β x) (.imp (regularF x) .bot))

private def prior (κ β x : Fin n) :=
  HF.Formula.all (.imp (.mem 0 x.succ) (avoid κ.succ β.succ 0))

private def stepSelector (κ β : Fin n) :=
  HF.Formula.all (.imp (prior κ.succ β.succ 0) (avoid κ.succ β.succ 0))

private theorem avoidSize (κ β x : Fin n) : depth (avoid κ β x) ≤ 203 := by
  have t := Order.regularDepth
  simp only [avoid,regularF,depth,depth_rename]
  omega

private theorem priorSize (κ β x : Fin n) : depth (prior κ β x) ≤ 205 := by
  have t := avoidSize κ.succ β.succ 0
  simp only [prior,depth]
  omega

private theorem renAvoid : rename f (avoid κ β x) = avoid (f κ) (f β) (f x) := by
  simp only [avoid,rename,renReg]

private theorem renPrior : rename f (prior κ β x) = prior (f κ) (f β) (f x) := by
  simp only [prior,rename,renAvoid]
  rfl

private def test := avoid (1 : Fin 3) 2 0

def coordinateRule : Rule :=
  Rule.induct test (by decide) ((avoidSize ..).trans (by decide))

/-- If every earlier regular has been excluded, a regular witness
cannot be a limit of regulars. -/
private theorem atCoordinate (o : Pf Γ (ordinalFormula κ) 48)
    (r : Pf Γ (regularF x) 0) (lo : Pf Γ (.mem β x) 0)
    (hi : Pf Γ (.mem x κ) 0) (hs : Pf Γ (prior κ β x) 0) :
    Pf Γ (coordinateF x) 200 := by
  let L := Head.limitAt x
  have a := Union.above (Γ:=L :: Γ) (κ:=x) (β:=β)
    (get List.mem_cons_self) (pad (Order.extra L lo) (by decide))
  have j := Union.opening a
  have h := carry j (Order.extra L hs)
  rw [renPrior] at h
  have ih := (Hit.mk h (small (priorSize ..))).atSlot 0
  rw [rename,rename,renAvoid] at ih
  have v := a.opened.right
  have lower : Pf _ (.mem 0 κ.succ) 78 :=
    trans (s:=κ.succ) (t:=x.succ) (carry j (Order.extra L o))
      (carry j (Order.extra L hi)) v.left.pf
  have b := (((ih.ap v.left.pf).ap lower).ap a.opened.left.pf).ap v.right.pf
  have no := a.elim (p:=.bot) (done b.pf) (of_decide_eq_true rfl)
  rw [coordinateF,Line.rename_and,rename,rename]
  refine pad (((done r).leftRight (done no).imp) ?_) (by decide)
  have s := dep_coord x
  rw [coordinateF,Line.rename_and,rename,rename] at s
  exact small s

/-- The given bound and all slots in the current environment are
transported together to the scope containing the new coordinate. -/
theorem withCoordinate (law : Ready Γ [coordinateRule])
    (o : Pf Γ (ordinalFormula κ) 48) (l : Pf Γ (Head.limitAt κ) 0)
    (b : Pf Γ (.mem β κ) 24)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m},
      Force.extend f Γ Δ → ∀ i, Pf Δ (.mem (f β) i) 0 → Pf Δ (.mem i (f κ)) 0 →
      Pf Δ (coordinateF i) 0 → Pf Δ .bot d) : Pf Γ .bot (d+512) := by
  have ind := law.induct (P:=test) (a:=by decide)
    (s:=(avoidSize ..).trans (by decide)) List.mem_cons_self (two κ β)
  simp only [inductionF,progressiveF,beforeF,test,rename,renAvoid] at ind
  have t : Pf Γ ((stepSelector κ β).imp (.all (avoid κ.succ β.succ 0))) 4 := ind
  let Ξ := regularF (0 : Fin (n+1)) :: HF.Formula.mem β.succ 0 ::
    HF.Formula.mem 0 κ.succ :: prior κ.succ β.succ 0 :: Γ.map (rename Fin.succ)
  have j : Force.extend Fin.succ Γ Ξ :=
    fun _ h => .tail _ (.tail _ (.tail _ (.tail _ (List.mem_map_of_mem h))))
  have c := atCoordinate (κ:=κ.succ) (x:=0) (β:=β.succ) (Γ:=Ξ) (carry j o)
    (get List.mem_cons_self) (get (.tail _ List.mem_cons_self))
    (get (.tail _ (.tail _ List.mem_cons_self)))
    (get (.tail _ (.tail _ (.tail _ List.mem_cons_self))))
  have k := Force.addContext Ξ (coordinateF 0)
  have z := go (comp j k) 0 (get (.tail _ (.tail _ List.mem_cons_self)))
    (get (.tail _ (.tail _ (.tail _ List.mem_cons_self)))) (get List.mem_cons_self)
  have a : Goal Γ (stepSelector κ β) (200+d+12) := (done (z.inlineProof c)).imp.imp.imp.imp.all
  have s := priorSize κ.succ β.succ 0
  have h := avoidSize κ.succ β.succ 0
  have u := ap t (a (by simp only [stepSelector,depth]; omega))
  have p := Union.above l b
  have e := Union.opening p
  have w := (Hit.mk u (by rw [depth]; omega)).map e
  rw [rename,renAvoid] at w
  have v := w.atSlot 0
  rw [renAvoid] at v
  have bad := ((v.ap p.opened.right.left.pf).ap p.opened.left.pf).ap p.opened.right.right.pf
  exact pad (p.elim (p:=.bot) (done bad.pf) (of_decide_eq_true rfl)) (by omega)

def firstRule : Rule :=
  Rule.induct ((HF.Formula.mem 0 1).imp (.bot : HF.Formula 2)) (by decide) (by decide)

def earlier (i D : Fin n) :=
  HF.Formula.all (.imp (.mem 0 i.succ) (.imp (.mem 0 D.succ) .bot))

theorem withFirst (law : Ready Γ [firstRule]) (hit : Pf Γ (.mem i D) h)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m},
      Force.extend f Γ Δ → ∀ j, Pf Δ (.mem j (f D)) 0 → Pf Δ (earlier j (f D)) 0 →
      Pf Δ .bot d) : Pf Γ .bot (max h d+32) := by
  let Ξ := HF.Formula.mem 0 D.succ :: earlier 0 D.succ :: Γ.map (rename Fin.succ)
  have j : Force.extend Fin.succ Γ Ξ :=
    fun _ h => .tail _ (.tail _ (List.mem_map_of_mem h))
  have z := go j 0 (get List.mem_cons_self) (get (.tail _ List.mem_cons_self))
  let P := HF.Formula.all (.imp (earlier 0 D.succ) (.imp (.mem 0 D.succ) .bot))
  have a : Goal Γ P (d+8) := (done z).imp.imp.all
  have t : Pf Γ (P.imp (.all (.imp (.mem 0 D.succ) .bot))) 2 :=
    law.induct (P:=((HF.Formula.mem 0 1).imp (.bot : HF.Formula 2)))
      (a:=by decide) (s:=by decide) List.mem_cons_self (fun _ => D)
  have allNo := ap t (a (of_decide_eq_true rfl))
  have no := (Hit.mk allNo (of_decide_eq_true rfl)).atSlot i
  exact pad (ap no.pf hit) (by omega)

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Transversal
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteSelectorStage
