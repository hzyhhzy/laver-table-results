import Hub.CodeSiteBuildRows
import Hub.CodeSiteRankPowerEntry
import Hub.CodeSiteRankUnionProjectionRow
import Hub.CodeJointLowCut
import Hub.ForcingGraphOrdinalGap
import Hub.CodeDecideChecks
import Hub.CodeFamilyCheckFirst
import Hub.ForcingCheckLowRules
import Hub.CodeFamilyCleanValue

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteRankPowerComparison
section



/-! # The two inclusions at the common deciding condition -/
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
namespace Power
variable {b : Fin n}

open SetArithmetic (three)
open Order.Compose (sub iffF)
variable {J : Fin n}
local notation "op" => VonNeumannArithmetic.ordered

variable {θ q0 H : Fin n}
namespace Recode

open private lower from Hub.CodeSiteBuildRows

private theorem refute (E : Order.EqEnv Γ) (O : Force.Preorder Γ w)
    (A : Foundation.Data Γ w) (h : Sheet Γ w q0 y u H z)
    (vq : Pf Γ (Force.valid w q0) 512) (vt : Pf Γ (Force.valid w t) 512)
    (vr : Pf Γ (Force.valid w r) 512)
    (tq : Pf Γ (edge w t q0) 512) (rt : Pf Γ (edge w r t) 512)
    (no : Pf Γ (notMem w r a y) 512) (m : Pf Γ (memAt w t a z) Decide.H) :
    Pf Γ .bot (2^246+3000) := by
  have rq := Foundation.chain A (pad vq (by decide)) (pad vt (by decide))
    (pad vr (by decide)) rt tq
  refine pad (Foundation.witness (k:=2^246+1880) m vr rt ?_) (by decide)
  intro k Δ f i v b vv s ac eq
  have D := A.map i
  have c := (h.map i).sound (E.map i) (O.map i) vv ac
  unfold consequence at c
  have l := Foundation.chain D (pad (carryValid i vq) (by decide))
    (pad (carryValid i vr) (by decide)) (pad vv (by decide)) s (carryEdge i rq)
  have ok := ap c.right.pf l
  have yes := Decide.transport D vv (D.symmetry vv eq) (ap (D.here.refl v (f y)) vv) ok
  exact pad (denyMem vv s (carryNotMem i no) yes) (by decide)

attribute [local irreducible] memAt Force.valid edge

theorem Sheet.into (h : Sheet Γ w q0 y u H z) (E : Order.EqEnv Γ)
    (O : Force.Preorder Γ w) (A : Foundation.Data Γ w)
    (vq : Pf Γ (Force.valid w q0) 512) :
    InclusionTest Γ w q0 z y := by
  intro m Δ f i t a vt tq _ az
  unfold memAt
  refine pad (Decide.regular (d:=2^246+3000) (σ:=two a (f y)) (A.map i) vt (.mem 0 1) (by decide) ?_)
    (by decide)
  intro k Ξ g j r vr rt no
  rw [SetArithmetic.two_map] at no
  have l := comp i j
  have vv := carryValid j vt
  have gg := carryEdge j tq
  have b := carryMem j az
  exact refute (w:=w.map (g ∘ f)) (q0:=g (f q0)) (t:=g t) (r:=r) (a:=g a)
    (E.map l) (O.map l) (A.map l) (h.map l) (carryValid l vq) vv vr gg rt no b

attribute [local irreducible] eqAt Atoms.EqLogic.active
private theorem descend (D : Foundation.Data Γ w)
    (vp : Pf Γ (Force.valid w p) 512) (vv : Pf Γ (Force.valid w v) 512)
    (e : Pf Γ (edge w v p) (2^245)) (eq : Pf Γ (eqAt w p x b) 512) :
    Pf Γ (eqAt w v x b) (2^245+4) := by
  have h := (Force.Laws.here D.order).down (r:=2) (.eq 0 1) p v (two x b)
  unfold eqAt at eq ⊢
  exact pad (ap (ap (ap (ap h vp) vv) e) eq) (by decide)

private theorem hit (h : Sheet Γ (targetSite α) q0 y u H z)
    (st : Union.Stage Γ α u θ H) (un : Universe Γ α U W M)
    (A : Foundation.Data Γ (targetSite α))
    (dec : Decision Γ (targetSite α) q0 y u H)
    (vq : Pf Γ (Force.valid (targetSite α) q0) 512)
    (vt : Pf Γ (Force.valid (targetSite α) t) 512)
    (vr : Pf Γ (Force.valid (targetSite α) r) 512)
    (tq : Pf Γ (edge (targetSite α) t q0) 512)
    (rt : Pf Γ (edge (targetSite α) r t) 512)
    (no : Pf Γ (notMem (targetSite α) r x z) 512)
    (xy : Pf Γ (memAt (targetSite α) t x y) Decide.H)
    (xu : Pf Γ (memAt (targetSite α) t x u) (2^247+2^245)) :
    Pf Γ .bot (2^247+2^245+256) := by
  have rq := Foundation.chain A (pad vq (by decide)) (pad vt (by decide))
    (pad vr (by decide)) rt tq
  refine pad (Foundation.witness (k:=2^246+2^245) xu vr rt ?_) (by decide)
  intro k Δ f i p b vp pr act eq
  have D := A.map i
  have vt' := carryValid i vt
  have vr' := carryValid i vr
  have pt := Foundation.chain D (pad vt' (by decide)) (pad vr' (by decide))
    (pad vp (by decide)) pr (carryEdge i rt)
  have pq := Foundation.chain D (pad (carryValid i vq) (by decide)) (pad vr' (by decide))
    (pad vp (by decide)) pr (carryEdge i rq)
  have by' := Decide.transport D vp eq (ap (D.here.refl p (f y)) vp)
    (lower D vt' vp pt (carryMem i xy))
  refine dec i p b vp (pad pq (by decide)) act (pad by' (by decide)) ?_
  intro m Ξ g j v s vv vple lo vs link sact pos
  have k := comp i j
  have a := (h.map k).activate (st.map k) (un.map k) vv lo vs link sact pos
  have F := D.map j
  have vp' := carryValid j vp
  have vrl := Foundation.chain F (pad (carryValid j vr') (by decide))
    (pad vp' (by decide)) (pad vv (by decide)) vple (carryEdge j pr)
  have e := descend F vp' vv vple (carryEq j eq)
  have m := assignChild F vv (pad a (by decide)) e
  exact pad (denyMem vv vrl (carryNotMem k no) m) (by decide)

/-- Carry subset inclusion down to a later refinement. -/
private theorem applyInclusion (inc : InclusionTest Γ w p y u)
    (A : Foundation.Data Γ w)
    (vp : Pf Γ (Force.valid w p) 512) (vq : Pf Γ (Force.valid w q0) 512)
    (vt : Pf Γ (Force.valid w t) 512)
    (qp : Pf Γ (edge w q0 p) 512) (tq : Pf Γ (edge w t q0) 512)
    (lx : Pf Γ (named w x) Decide.H) (xy : Pf Γ (memAt w t x y) Decide.H) :
    Pf Γ (memAt w t x u) (2^247+2^245) := by
  have tp := Foundation.chain A (pad vp (by decide)) (pad vq (by decide))
    (pad vt (by decide)) tq qp
  have i := Force.addContext Γ (edge w t p)
  have e : Pf (edge w t p :: Γ) (edge w t p) 512 := get List.mem_cons_self
  have h := inc i t x (carryValid i vt) e (carry i lx) (carryMem i xy)
  exact pad (Deriv.inlineProof h tp) (by decide)

private theorem intoHigh (h : Sheet Γ (targetSite α) q0 y u H z)
    (st : Union.Stage Γ α u θ H) (un : Universe Γ α U W M)
    (A : Foundation.Data Γ (targetSite α))
    (dec : Decision Γ (targetSite α) q0 y u H)
    (inc : InclusionTest Γ (targetSite α) p y u)
    (vp : Pf Γ (Force.valid (targetSite α) p) 512)
    (vq : Pf Γ (Force.valid (targetSite α) q0) 512)
    (qp : Pf Γ (edge (targetSite α) q0 p) 512)
    (vt : Pf Γ (Force.valid (targetSite α) t) 512)
    (tq : Pf Γ (edge (targetSite α) t q0) 512)
    (lx : Pf Γ (named (targetSite α) x) Decide.H)
    (xy : Pf Γ (memAt (targetSite α) t x y) Decide.H) :
    Pf Γ (memAt (targetSite α) t x z) (2^247+2^246) := by
  have xu := applyInclusion inc A vp vq vt qp tq lx xy
  unfold memAt
  refine pad (Decide.regular (d:=2^247+2^245+256)
    (σ:=two x z) A vt (.mem 0 1) (by decide) ?_) (by decide)
  intro m Δ f i r vr rt no
  rw [SetArithmetic.two_map] at no
  exact hit (α:=f ∘ α) (q0:=f q0) (t:=f t) (x:=f x) (r:=r)
    (h.map i) (st.map i) (un.map i) (A.map i) (dec.map i)
    (carryValid i vq) (carryValid i vt) vr (carryEdge i tq) rt no (carryMem i xy) (carryMem i xu)

open Atoms.EqLogic (included liftLower introLower selectChild liftChild introChild)

/-- Introduction with a larger result budget for the use of the
original subset test inside the deciding-condition argument. -/
private theorem includeHigh (A : Foundation.Data Γ w) (C : NameClosure Γ w)
    (ly : Pf Γ (named w y) 512)
    (body : ∀ {m : Nat} {Δ : List (HF.Formula m)} {f : Fin n → Fin m},
      Force.extend f Γ Δ → ∀ t x, Pf Δ (Force.valid (w.map f) t) 512 →
      Pf Δ (edge (w.map f) t (f q0)) 512 → Pf Δ (named (w.map f) x) Decide.H →
      Pf Δ (memAt (w.map f) t x (f y)) Decide.H →
      Pf Δ (memAt (w.map f) t x (f z)) (2^247+2^246)) :
    Pf Γ (included w q0 y z) (2^247+2^246+14) := by
  have i := liftLower Γ w q0
  have j := liftChild (Atoms.EqLogic.lower Γ w q0) (w.map Fin.succ) 0 y.succ
  have v : Pf (Atoms.EqLogic.lower Γ w q0) (Force.valid (w.map Fin.succ) 0) 512 :=
    get (.tail _ List.mem_cons_self)
  have r : Pf (Atoms.EqLogic.lower Γ w q0) (edge (w.map Fin.succ) 0 q0.succ) 512 :=
    get List.mem_cons_self
  have k := comp i j
  have v' := carryValid j v
  have act : Pf (selectChild (Atoms.EqLogic.lower Γ w q0) (w.map Fin.succ) 0 y.succ)
      (Atoms.EqLogic.active ((w.map Fin.succ).map Fin.succ) (Fin.succ 0) 0 y.succ.succ) 512 :=
    get List.mem_cons_self
  have c := C k (Fin.succ 0) y.succ.succ 0 v' (carry k ly) act
  have b := body k (Fin.succ 0) 0 v' (carryEdge j r) c
    (pad (childMember (A.map k) v' act) (by decide))
  have ch := introChild (Γ:=Atoms.EqLogic.lower Γ w q0) (w:=w.map Fin.succ)
    (q:=0) (x:=y.succ) (y:=z.succ) b
  exact introLower (Γ:=Γ) (w:=w) (p:=q0) (x:=y) (y:=z) ch

/-- The two inclusion proofs can use different local heights. -/
private theorem equality (A : Foundation.Data Γ w) (v : Pf Γ (Force.valid w p) 512)
    (a : Pf Γ (included w p x y) (2^247+2^246+14))
    (b : Pf Γ (included w p y x) (2^247+14)) :
    Pf Γ (eqAt w p x y) (2^247+2^246+24) := by
  let D := included w p y x :: included w p x y :: Γ
  have i : Force.extend id Γ D := Atoms.EqLogic.keep (fun _ h => .tail _ (.tail _ h))
  have e : Pf D (eqAt w p x y) (2^241+30) := Atoms.EqLogic.merge
    (p:=p) (x:=x) (y:=y) (w:=w) (A.map i).expand (carryValid i v)
      (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
  apply ((e.impI.impI.mp a).mp b).enlarge _ (by decide)
  have h := Atoms.EqLogic.inclDepth w p x y
  have k := Atoms.EqLogic.inclDepth w p y x
  have s := Atoms.EqLogic.eqDepth w p x y
  simp only [price,depth,K]; omega

theorem Sheet.equal (O : Force.Preorder Γ (targetSite α)) (h : Sheet Γ (targetSite α) q0 y u H z)
    (st : Union.Stage Γ α u θ H) (un : Universe Γ α U W M)
    (A : Foundation.Data Γ (targetSite α))
    (dec : Decision Γ (targetSite α) q0 y u H)
    (inc : InclusionTest Γ (targetSite α) p y u)
    (vp : Pf Γ (Force.valid (targetSite α) p) 512)
    (vq : Pf Γ (Force.valid (targetSite α) q0) 512)
    (qp : Pf Γ (edge (targetSite α) q0 p) 512)
    (ly : Pf Γ (named (targetSite α) y) 512)
    (lz : Pf Γ (named (targetSite α) z) (2^243)) :
    Pf Γ (eqAt (targetSite α) q0 y z) (2^248) := by
  have b := includeHigh (z:=z) (q0:=q0) A un.closure ly (by
    intro m Δ f i t x vt tq lx xy
    exact intoHigh (α:=f ∘ α) (t:=t) (x:=x) (p:=f p) (q0:=f q0) (h.map i)
      (st.map i) (un.map i) (A.map i) (dec.map i) (fun j => inc (comp i j))
      (carryValid i vp) (carryValid i vq) (carryEdge i qp) vt tq lx xy)
  have i := Force.addContext Γ (named (targetSite α) z)
  have D := A.map i
  have e : InclusionTest (named (targetSite α) z :: Γ) (targetSite α) q0 z y :=
    (h.map i).into (st.low.ground.equality.map i) (O.map i) D (carryValid i vq)
  have a := e.inclusion D ((un.map i).closure) (get List.mem_cons_self)
  have r := equality D (carryValid i vq) (Atoms.EqLogic.carryIncl i b) a
  exact pad (Deriv.inlineProof r lz) (by decide)

open private basis from Hub.CodeSiteBuildRows
open Order.Compose.Joint.Ordinals (headClosed)

/-- One deciding refinement for an arbitrary ambient name. Its
positive responses share the same low stage and condition. -/
def Uniform (Γ : List (HF.Formula n)) (w : Site n) (u H : Fin n) : Prop :=
  ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ t y, Pf Δ (Force.valid (w.map f) t) 512 → Pf Δ (named (w.map f) y) 512 →
    (∀ {k} {Ξ : List (HF.Formula k)} {g : Fin m → Fin k}, Force.extend g Δ Ξ →
      ∀ q, Pf Ξ (Force.valid (w.map (g ∘ f)) q) 512 →
        Pf Ξ (edge (w.map (g ∘ f)) q (g t)) 512 →
        Decision Ξ (w.map (g ∘ f)) q (g y) (g (f u)) (g (f H)) →
        Pf Ξ .bot (2^248+2048)) → Pf Δ .bot (2^249+2^248)

/-- The two stages and the density statement on the first stage. -/
def Selections (Ω : List (HF.Formula 1)) : Prop :=
  ∀ {n} {Γ : List (HF.Formula n)} {α : Fin 19 → Fin n},
    Force.extend α (expanded (target (site Ω))) Γ →
    ∀ {U W M}, Universe Γ α U W M → ∀ u,
    Inside Γ (targetSite α) (α 12) u (57+2^120) →
    (∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ θ H γ J, Union.Stage Δ (f ∘ α) (f u) θ H →
      Union.Stage Δ (f ∘ α) (f u) γ J → Pf Δ (.mem θ γ) 24 →
      Uniform Δ (targetSite (f ∘ α)) (f u) H → Pf Δ .bot (2^250+96)) →
    Pf Γ .bot (2^250+2^249)

private theorem readyAt (e : Force.extend α (expanded (target (site Ω))) Γ)
    (paid : closedAtInput rule.sentence ∈ Ω) :
    GroundRules.Ready Γ [rule] := by
  let Λ := Prepared.Bearing.HeadSite.Five.initial (site Ω)
  have c := (headClosed (setupTheory Λ)).map e
  intro r hr
  obtain rfl := List.mem_singleton.mp hr
  exact c _ (setupKept (Prepared.Bearing.HeadSite.Five.keptInitial
    (Lookup.retained (.tail _ (.tail _ paid)))))

variable {γ : Fin n}

theorem localOf (e : Force.extend α (expanded (target (site Ω))) Γ)
    (un : Universe Γ α U W M) (paid : closedAtInput rule.sentence ∈ Ω)
    (st : Union.Stage Γ α u θ H) (st' : Union.Stage Γ α u γ J)
    (rise : Pf Γ (.mem θ γ) 24) (run : Uniform Γ (targetSite α) u H) :
    Local Γ (targetSite α) u J := by
  intro m Δ f i t y vt ly inc go
  refine run i t y vt ly ?_
  intro k Ξ g j q vq qt dec
  have a := comp i j
  have e' := comp e a
  refine pad (withSheet (d:=2^248+1024) (readyAt e' paid) (targetSite ((g ∘ f) ∘ α))
    q (g y) (g (f u)) (g (f H)) ?_) (by decide)
  intro r Λ l I z table
  have b := comp a I
  have c := comp j I
  have ctx := comp e b
  have S := st.map b
  have E := S.low.ground.equality
  have O := Union.preorderAt ctx
  have R := un.map b
  have lz := S.eligible ctx R (table.live E) table.sub
  have lo := CheckRank.subsetIn S.low (st'.map b).low (carry b rise) table.sub
  have eQ := Sheet.equal (α:=(l ∘ (g ∘ f)) ∘ α) (p:=l (g t)) (q0:=l q)
    (y:=l (g y)) (z:=z) O table S R (basis ctx) (dec.map I)
    (fun k => inc (comp c k)) (carryValid c vt) (carryValid I vq)
    (carryEdge I qt) (carry c ly) lz.live
  exact go c (l q) z (carryValid I vq) (pad (carryEdge I qt) (by decide))
    (pad lo (by decide)) (pad lz.live (by decide)) (table.cover E O) eQ

theorem ofSelections (paid : closedAtInput rule.sentence ∈ Ω) (sel : Selections Ω) :
    Power.Recode Ω := by
  intro n Γ α e U W M un u low go
  refine sel e un u low ?_
  intro m Δ f i θ H γ J st st' rise run
  exact go i γ J st' (localOf (comp e i) (un.map i) paid st st' rise run)

end Recode
end Power
end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteRankPowerComparison

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteRankPowerStages
section




/-! # Two levels for the ambient Power Set construction

The first level retains the whole good-head hypothesis and a bound
on the original set of rows. The second level just needs to be higher.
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
namespace Power
variable {b : Fin n}

open SetArithmetic (three)
open Order.Compose (sub iffF)
variable {J : Fin n}
local notation "op" => VonNeumannArithmetic.ordered

variable {θ q0 H : Fin n}
namespace Recode

open GraphKit.Orders (regularF)
open Source.Forcing.Realize (goodHead)
open Order.Compose (bounded renBounded renReg ordOfReg trans)
open private Order.Given Order.Given.mk Order.Given.pf Order.Given.size Order.Given.left
  Order.Given.right Order.Given.split Order.space from Hub.CodeEquationForward
open private Head.above Head.chosen from Hub.CodeJointLowCut
open private Union.above Union.install Union.offer Union.opening
  from Hub.CodeSiteRankUnionProjectionRow

variable {β : Fin n}
def good (θ : Fin n) := rename (fun _ => θ) goodHead

theorem carryGood (i : Force.extend f Γ Δ) (h : Pf Γ (good θ) d) :
    Pf Δ (good (f θ)) d := by
  have b := carry i h
  rw [good,Line.rename_comp] at b
  exact b

theorem withHead (a : CheckRank.Frame Γ κ L)
    (co : Pf Γ (Head.cofinal κ) 48) (l : Pf Γ (.mem β κ) 24)
    (b : Pf Γ (bounded u β) 24)
    (body : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m},
      Force.extend f Γ Δ → ∀ θ H, CheckRank.Frame Δ θ H →
      Pf Δ (.mem θ (f κ)) 24 → Pf Δ (.mem (f u) H) 512 →
      Pf Δ (.mem (f β) θ) 24 → Pf Δ (good θ) 48 → Pf Δ .bot d) :
    Pf Γ .bot (d+2^110) := by
  have u₀ := Head.above co l
  let B := Head.chosen β.succ 0 κ.succ
  let Δ := B :: Γ.map (rename Fin.succ)
  have size := Order.Given.size u₀
  rw [depth_ex] at size
  have v : Order.Given Δ B 0 := Order.Given.mk (get List.mem_cons_self) ((Nat.le_add_right _ 3).trans size)
  have k := Order.added B Γ
  have bc := Order.Given.pf (Order.Given.left (Order.Given.right v))
  have gh : Pf Δ (good 0) 48 := Order.Given.pf (Order.Given.right (Order.Given.right v))
  have head := Order.Given.left (Order.Given.split (Order.Given.right (Order.Given.right v)))
  have r : Pf Δ (regularF 0) 96 := Order.Given.pf (Order.Given.left (Order.Given.split head))
  have lt := Order.Given.pf (Order.Given.left v)
  have j := Force.addContext Δ (regularF 0)
  have kj := comp k j
  have b' := carry kj b
  rw [renBounded] at b'
  have bad := Union.install (θ:=0) (β:=β.succ) (κ:=κ.succ)
    (x:=u.succ) (d:=d) (a.map kj) (get List.mem_cons_self) (carry j bc)
    (carry j lt) b' (by
      intro m Ξ f i H F sm hu
      exact body (comp kj i) (f 0) H F sm hu (carry (comp j i) lt) (carryGood (comp j i) gh))
  have res := (Order.Given.pf u₀).exE (q:=.bot) (bad.inlineProof r)
    (Order.space (Order.Given.size u₀)) (of_decide_eq_true rfl)
  exact pad res (by omega)

theorem withUpper (a : CheckRank.Frame Γ κ L)
    (lim : Pf Γ (Head.limitAt κ) 0) (sm : Pf Γ (.mem θ κ) 24)
    (lt : Pf Γ (.mem β θ) 24) (b : Pf Γ (bounded u β) 24)
    (body : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m},
      Force.extend f Γ Δ → ∀ γ J, CheckRank.Frame Δ γ J →
      Pf Δ (.mem γ (f κ)) 24 → Pf Δ (.mem (f u) J) 512 →
      Pf Δ (.mem (f θ) γ) 24 → Pf Δ .bot d) :
    Pf Γ .bot (d+2^110) := by
  have r := Union.above lim sm
  have j := Union.opening r
  let B := regularF (0 : Fin (n+1))
  have reg : Pf (B :: Union.offer θ.succ 0 κ.succ :: Γ.map (rename Fin.succ)) B 24 :=
    get List.mem_cons_self
  have lifted := trans (ordOfReg reg) (Order.extra B r.opened.left.pf)
    (Order.extra B (carry j lt))
  have lift := lifted.inlineProof r.opened.right.right.pf
  let P := HF.Formula.mem β.succ (0 : Fin (n+1))
  have k := Force.addContext (Union.offer θ.succ 0 κ.succ :: Γ.map (rename Fin.succ)) P
  have jk := comp j k
  have b' := carry jk b
  rw [renBounded] at b'
  have bad := Union.install (θ:=0) (β:=β.succ) (κ:=κ.succ)
    (x:=u.succ) (d:=d) (a.map jk) (carry k r.opened.right.right.pf)
    (carry k r.opened.right.left.pf) (get List.mem_cons_self) b' (by
      intro m Ξ f i J F sm hu
      exact body (comp jk i) (f 0) J F sm hu (carry (comp k i) r.opened.left.pf))
  have res := r.elim (p:=.bot) (done (bad.inlineProof lift)) (of_decide_eq_true rfl)
  exact pad res (by omega)

open private setupLaws from Hub.CodeSearchProject

/-- The common deciding refinement is needed only at a head with
the original rank bound and the full order and choice witnesses. -/
def AtHead (Ω : List (HF.Formula 1)) : Prop :=
  ∀ {n} {Γ : List (HF.Formula n)} {α : Fin 19 → Fin n},
    Force.extend α (expanded (target (site Ω))) Γ →
    ∀ {U W M}, Universe Γ α U W M → ∀ {u β θ H},
    Union.Stage Γ α u θ H → Pf Γ (.mem β θ) 24 →
    Pf Γ (bounded u β) 24 → Pf Γ (good θ) 48 →
    Uniform Γ (targetSite α) u H

private theorem stageAt (e : Force.extend α (expanded (target (site Ω))) Γ)
    (un : Universe Γ α U W M)
    (O : Order.Frame Γ (α 11) (α 14) (α 15))
    (low : CheckRank.Frame Γ θ H) (sm : Pf Γ (.mem θ (α 6)) 24)
    (mem : Pf Γ (.mem u H) 512) (live : Pf Γ (named (targetSite α) u) 512)
    (body : ∀ {Δ}, Force.extend id Γ Δ → Union.Stage Δ α u θ H → Pf Δ .bot d) :
    Pf Γ .bot (d+78) := by
  let Λ := Prepared.Bearing.HeadSite.Five.initial (site Ω)
  have hi := trans (ordOfReg un.data.high.reg) un.data.rise sm
  let R := HF.Formula.mem θ (α 11)
  have i := Force.addContext Γ R
  have r := comp e i
  have t := (setupLaws Λ).map (comp (Select.headExtension (setupTheory Λ)) r)
  have st : Union.Stage (R :: Γ) α u θ H := ⟨low.map i,Order.extra R sm,
    get List.mem_cons_self,Order.extra R mem,Order.extra R live,O.map i,t.pair,
    DecoderArithmetic.Values.closedMap i (Union.projectionLaw e),NumberCases.obtainZero t.nums.seed⟩
  exact pad ((body i st).inlineProof hi) (by omega)

private theorem carryBound (i : Force.extend f Γ Δ) (b : Pf Γ (bounded u β) d) :
    Pf Δ (bounded (f u) (f β)) d := by
  have h := carry i b
  rw [renBounded] at h
  exact h

attribute [local irreducible] good Order.Compose.bounded

private theorem bothStages (e : Force.extend α (expanded (target (site Ω))) Γ)
    (un : Universe Γ α U W M)
    (O : Order.Frame Γ (α 11) (α 14) (α 15))
    (lim : Pf Γ (Head.limitAt (α 6)) 0)
    (co : Pf Γ (Head.cofinal (α 6)) 48)
    (mem : Pf Γ (.mem u (α 12)) 24)
    (live : Pf Γ (named (targetSite α) u) 512)
    (run : AtHead Ω)
    (body : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m},
      Force.extend f Γ Δ → ∀ θ H γ J, Union.Stage Δ (f ∘ α) (f u) θ H →
      Union.Stage Δ (f ∘ α) (f u) γ J → Pf Δ (.mem θ γ) 24 →
      Uniform Δ (targetSite (f ∘ α)) (f u) H → Pf Δ .bot d) :
    Pf Γ .bot (d+2^120) := by
  have l := un.data.low.bound mem
  have i := Union.opening l
  have sel := withHead (β:=0) (u:=u.succ) (d:=d+156+2^110)
    (un.data.low.map i) (Head.carryCofinal i co)
    l.opened.left.pf l.opened.right.pf (by
      intro m Δ f j θ H F lt hu k gh
      have ij := comp i j
      have lim' := carry ij lim
      rw [Head.limitAt,Line.rename_comp] at lim'
      have b := carryBound j l.opened.right.pf
      refine withUpper (d:=d+156) (un.data.low.map ij) lim' lt k b ?_
      intro o Ξ g h γ J G sm hj rise
      have r := comp ij h
      have un' := un.map r
      refine stageAt (d:=d+78) (comp e r) un' (O.map r) (F.map h) (carry h lt)
        (carry h hu) (carry r live) ?_
      intro A a first
      have ra := comp r a
      refine stageAt (d:=d) (comp e ra) (un.map ra) (O.map ra) (G.map a)
        (carry a sm) (carry a hj) (carry ra live) ?_
      intro B b' second
      have ab := comp a b'
      have r' := comp r ab
      have h' := comp h ab
      have st := first.map b'
      have lift := carry h' k
      have liftb := carryBound h' b
      have liftg := carryGood h' gh
      exact body r' _ _ _ _ st second (carry ab rise)
        (run (comp e r') (un.map r') st lift liftb liftg))
  exact pad (l.elim (p:=.bot) (done sel) (of_decide_eq_true rfl)) (by omega)

theorem selections (run : AtHead Ω) : Selections Ω := by
  intro n Γ α e U W M un u low body
  have c : Pf Γ (Head.cofinal (α 6)) 144 := Head.carryCofinal (b:=6) e
    (Prepared.Bearing.HeadSite.facts (target (site Ω))).firstCofinal
  refine pad (Union.withOrder (d:=2^250+2^130) e un.data.low.ground.equality ?_) (by decide)
  intro Δ i lim O
  let P := HF.Formula.mem u (α 12)
  let Q := named (targetSite α) u
  let R := Head.cofinal (α 6)
  let Ξ := R :: Q :: P :: Δ
  have j : Force.extend id Δ Ξ :=
    Atoms.EqLogic.keep fun _ g => .tail _ (.tail _ (.tail _ g))
  have ij : Force.extend id Γ Ξ := comp i j
  have co : Pf Ξ R 48 := get List.mem_cons_self
  have e' := comp e ij
  have t' := un.map ij
  have b := bothStages (Ω:=Ω) (Γ:=Ξ) (u:=u) (α:=α) (d:=2^250+96)
    e' t' (O.map j) (Order.extra R (Order.extra Q (Order.extra P lim))) co
    (get (.tail _ (.tail _ List.mem_cons_self))) (get (.tail _ List.mem_cons_self)) run
    (fun k => body (comp ij k))
  have live : Pf Δ Q (57+2^120) := carry i low.live
  have mem : Pf Δ P (57+2^120) := carry i low.low
  have cf₀ := Head.carryCofinal i c
  have cf : Pf Δ R 144 := cf₀
  exact pad (((b.inlineProof (Order.extra Q (Order.extra P cf))).inlineProof
    (Order.extra P live)).inlineProof mem) (by decide)

theorem ofDecision (paid : closedAtInput rule.sentence ∈ Ω) (run : AtHead Ω) :
    Power.Recode Ω :=
  ofSelections paid (selections run)

end Recode
end Power
end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteRankPowerStages

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureUpper
section


/-! # Power names at the graph's upper domain

Only the level and listing records use the projected index. Every use
of the graph, setup axioms and registered separation laws retains the
original assignment to the nineteen parameters. -/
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
open private setupLaws from Hub.CodeSearchProject
open private basis from Hub.CodeSiteBuildRows
open private Line.rename_comp from Hub.ClassCost
open Power.Recode (Uniform good)
namespace Upper

variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {Ω : List (HF.Formula 1)} {α : Fin 19 → Fin n}
  {U W L M u z β θ H γ J : Fin n}

/-- The level at slot 9 replaces the critical level in the listing data. -/
def index (α : Fin 19 → Fin n) (L : Fin n) (j : Fin 19) :=
  if j = 6 then α 9 else if j = 12 then L else α j

theorem index_map (f : Fin n → Fin m) (α : Fin 19 → Fin n) (L : Fin n) :
    f ∘ index α L = index (f ∘ α) (f L) := by
  funext j
  simp only [Function.comp_apply,index]
  split <;> first | rfl | split <;> rfl

theorem move (un : Universe Γ (index α L) U W M) (i : Force.extend f Γ Δ) :
    Universe Δ (index (f ∘ α) (f L)) (f U) (f W) (f M) := by
  rw [← index_map]
  exact un.map i

theorem stageMap (s : Union.Stage Γ (index α L) u θ H) (i : Force.extend f Γ Δ) :
    Union.Stage Δ (index (f ∘ α) (f L)) (f u) (f θ) (f H) := by
  rw [← index_map]
  exact s.map i

theorem eligible (e : Force.extend α (expanded (target (site Ω))) Γ)
    (un : Universe Γ (index α L) U W M)
    (st : Union.Stage Γ (index α L) u θ H)
    (rows : Live.Rows Γ (targetSite α) z) (sub : Pf Γ (Order.Compose.sub z H) 512) :
    Inside Γ (targetSite α) L z (2^243) := by
  let Λ := Prepared.Bearing.HeadSite.Five.initial (site Ω)
  have k := (setupLaws Λ).map (comp (Select.headExtension (setupTheory Λ)) e)
  have lo := CheckRank.subsetIn st.low un.data.low st.small sub
  have hi := CheckRank.memberIn un.data.low un.data.high un.data.rise lo
  have t := Live.ofRows un.data st.pair k.unions rows (pad hi (by decide))
  exact ⟨pad lo (by decide),pad t (by decide)⟩

/-- A single positive sheet witnesses the comparison at the new level. -/
theorem recode (e : Force.extend α (expanded (target (site Ω))) Γ)
    (un : Universe Γ (index α L) U W M)
    (paid : closedAtInput Power.Recode.rule.sentence ∈ Ω)
    (st : Union.Stage Γ (index α L) u θ H) (st' : Union.Stage Γ (index α L) u γ J)
    (rise : Pf Γ (.mem θ γ) 24) (run : Uniform Γ (targetSite α) u H) :
    Power.Local Γ (targetSite α) u J := by
  intro m Δ f i t y vt ly inc go
  refine run i t y vt ly ?_
  intro k Ξ g j q vq qt dec
  have a := comp i j
  have e' := comp e a
  refine pad (Power.Recode.withSheet (d:=2^248+1024) (BoundedName.receipt e' paid)
    (targetSite ((g ∘ f) ∘ α)) q (g y) (g (f u)) (g (f H)) ?_) (by decide)
  intro r Λ l I z table
  have b := comp a I
  have c := comp j I
  have ctx := comp e b
  have S := stageMap st b
  have E := S.low.ground.equality
  have O := Union.preorderAt ctx
  have A := basis ctx
  have R := move un b
  have lz := eligible ctx R S (table.live E) table.sub
  have lo := CheckRank.subsetIn S.low (st'.map b).low (carry b rise) table.sub
  have eQ := Power.Recode.Sheet.equal (α:=index ((l ∘ (g ∘ f)) ∘ α) (l (g (f L))))
    (p:=l (g t)) (q0:=l q) (y:=l (g y)) (z:=z) O table S R A (dec.map I)
    (fun k => inc (comp c k)) (carryValid c vt) (carryValid I vq)
    (carryEdge I qt) (carry c ly) lz.live
  exact go c (l q) z (carryValid I vq) (pad (carryEdge I qt) (by decide))
    (pad lo (by decide)) (pad lz.live (by decide)) (table.cover E O) eQ

/-- The caller keeps the actual filter as well as the semantic row law.
The filter certifies that every child of the new name has an empty tag. -/
theorem emit (e : Force.extend α (expanded (target (site Ω))) Γ)
    (un : Universe Γ (index α L) U W M)
    (paid : closedAtInput Power.rule.sentence ∈ Ω)
    (st : Union.Stage Γ (index α L) u γ J)
    (loc : Power.Local Γ (targetSite α) u J)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ z, Inside Δ (targetSite (f ∘ α)) (f L) z (2^243) →
      Power.Filtered Δ (targetSite (f ∘ α)) (f u) (f J) z →
      Power.Rows Δ (targetSite (f ∘ α)) (f u) z → Pf Δ .bot d) :
    Pf Γ .bot (d+96) := by
  refine BoundedName.withTable (P:=Power.plan) (BoundedName.receipt e paid)
    List.mem_cons_self (Power.powerSlots (targetSite α) u) J ?_
  intro m Δ f i z raw
  have h := Power.asFilter (targetSite α) u f raw
  have F := stageMap st i
  have low := eligible (comp e i) (move un i) F (h.live F.low.ground.equality) raw.subset
  exact go i z low h (h.rows F.low F.pair F.zero (Power.Local.map loc i))

end Upper
end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureUpper

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureUpperStages
section


/-! # Two successive regular stages below a

The fourth head in the retained graph gives cofinality and limit.
The allocator agrees with the original order on the three forcing slots.
It takes the simultaneous decision deduction as a separate input. -/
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
open private setupLaws from Hub.CodeSearchProject
open private basis from Hub.CodeSiteBuildRows
open private Line.rename_comp from Hub.ClassCost
open Power.Recode (Uniform good)
namespace Upper

variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {Ω : List (HF.Formula 1)} {α : Fin 19 → Fin n}
  {U W L M u z β θ H γ J : Fin n}

open private Prepared.Bearing.matrixDepth from Hub.ForcingPinnedTest
open private Order.Given Order.Given.mk Order.Given.pf Order.Given.size Order.Given.left
  Order.Given.right Order.Given.split from Hub.CodeEquationForward
open private Union.opening from Hub.CodeSiteRankUnionProjectionRow

open Power.Recode (withHead withUpper carryGood)

/-- Project the fourth head, keeping its original ordinal in slot 9. -/
theorem head (e : Force.extend α (expanded (target (site Ω))) Γ) :
    Pf Γ (Head.limitAt (α 9)) 256 ∧ Pf Γ (Head.cofinal (α 9)) 256 := by
  have t := carry e (Prepared.Bearing.HeadSite.full _)
  rw [Line.rename_comp] at t
  have m := Order.Given.mk t ((GraphKit.depth_rename _ Prepared.Bearing.matrix).le.trans
    (Prepared.Bearing.matrixDepth.trans (by decide)))
  have s := Order.Given.left (Order.Given.split m)
  have s' := Order.Given.right (Order.Given.split s)
  have s'' := Order.Given.right (Order.Given.split s')
  have s''' := Order.Given.right (Order.Given.split s'')
  have a := Order.Given.left (Order.Given.split s''')
  rw [GraphKit.Premise.atIndex,Line.rename_comp] at a
  have w := Order.Given.split (Order.Given.right (Order.Given.split a))
  have lim := Order.Given.left (Order.Given.split (Order.Given.left w))
  exact ⟨pad (Order.Given.pf lim) (by decide),pad (Order.Given.pf (Order.Given.right w)) (by decide)⟩

/-- Only the simultaneous decision proof is required of the upper stages. -/
def AtHead (Ω : List (HF.Formula 1)) : Prop :=
  ∀ {n} {Γ : List (HF.Formula n)} {α : Fin 19 → Fin n},
    Force.extend α (expanded (target (site Ω))) Γ →
    ∀ {U W L M}, Universe Γ (index α L) U W M → ∀ {u β θ H},
    Union.Stage Γ (index α L) u θ H → Pf Γ (.mem β θ) 24 →
    Pf Γ (bounded u β) 24 → Pf Γ (good θ) 48 →
    Uniform Γ (targetSite α) u H

private theorem stage (e : Force.extend α (expanded (target (site Ω))) Γ)
    (un : Universe Γ (index α L) U W M)
    (O : Order.Frame Γ (α 11) (α 14) (α 15))
    (low : CheckRank.Frame Γ θ H) (sm : Pf Γ (.mem θ (α 9)) 24)
    (mem : Pf Γ (.mem u H) 512) (live : Pf Γ (named (targetSite α) u) 512)
    (body : ∀ {Δ}, Force.extend id Γ Δ → Union.Stage Δ (index α L) u θ H → Pf Δ .bot d) :
    Pf Γ .bot (d+78) := by
  let Λ := Prepared.Bearing.HeadSite.Five.initial (site Ω)
  have hi := trans (ordOfReg un.data.high.reg) un.data.rise sm
  let R := HF.Formula.mem θ (α 11)
  have i := Force.addContext Γ R
  have r := comp e i
  have t := (setupLaws Λ).map (comp (Select.headExtension (setupTheory Λ)) r)
  have st : Union.Stage (R :: Γ) (index α L) u θ H := ⟨low.map i,Order.extra R sm,
    get List.mem_cons_self,Order.extra R mem,Order.extra R live,O.map i,t.pair,
    DecoderArithmetic.Values.closedMap i (Union.projectionLaw e),NumberCases.obtainZero t.nums.seed⟩
  exact pad ((body i st).inlineProof hi) (by omega)

attribute [local irreducible] Power.Recode.good Order.Compose.bounded

private theorem stages (e : Force.extend α (expanded (target (site Ω))) Γ)
    (un : Universe Γ (index α L) U W M)
    (O : Order.Frame Γ (α 11) (α 14) (α 15))
    (lim : Pf Γ (Head.limitAt (α 9)) 0)
    (co : Pf Γ (Head.cofinal (α 9)) 48)
    (mem : Pf Γ (.mem u L) 24)
    (live : Pf Γ (named (targetSite α) u) 512)
    (run : AtHead Ω)
    (paid : closedAtInput Power.Recode.rule.sentence ∈ Ω)
    (body : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m},
      Force.extend f Γ Δ → ∀ γ J, Union.Stage Δ (index (f ∘ α) (f L)) (f u) γ J →
      Power.Local Δ (targetSite (f ∘ α)) (f u) J → Pf Δ .bot d) :
    Pf Γ .bot (d+2^120) := by
  have l := un.data.low.bound mem
  have i := Union.opening l
  have sel := withHead (β:=0) (u:=u.succ) (d:=d+156+2^110)
    (un.data.low.map i) (Head.carryCofinal i co)
    l.opened.left.pf l.opened.right.pf (by
      intro m Δ f j θ H F lt hu k gh
      have ij := comp i j
      have lim' := carry ij lim
      rw [Head.limitAt,Line.rename_comp] at lim'
      have b := Power.Recode.carryBound j l.opened.right.pf
      refine withUpper (d:=d+156) (un.data.low.map ij) lim' lt k b ?_
      intro o Ξ g h γ J G sm hj rise
      have r := comp ij h
      refine stage (d:=d+78) (comp e r) (move un r) (O.map r) (F.map h) (carry h lt)
        (carry h hu) (carry r live) ?_
      intro A a first
      have ra := comp r a
      refine stage (d:=d) (comp e ra) (move un ra) (O.map ra) (G.map a)
        (carry a sm) (carry a hj) (carry ra live) ?_
      intro B b' second
      have ab := comp a b'
      have r' := comp r ab
      have h' := comp h ab
      have st := stageMap first b'
      have ex' := comp e r'
      have data := move un r'
      have lift := carry h' k
      have liftb := Power.Recode.carryBound h' b
      have liftg := carryGood h' gh
      have uniform : Uniform B (targetSite ((g ∘ f ∘ Fin.succ) ∘ α)) (g (f u.succ)) (g H) :=
        run ex' data st lift liftb liftg
      have c := carry ab rise
      exact body r' _ _ second (recode ex' data paid st second c uniform))
  exact pad (l.elim (p:=.bot) (done sel) (of_decide_eq_true rfl)) (by omega)

set_option maxHeartbeats 350000 in
/-- Iterate this rule without adding the cost of the previous name to the
height of the callback. The same name z gets the rank, filter and row laws. -/
theorem allocate (e : Force.extend α (expanded (target (site Ω))) Γ)
    (un : Universe Γ (index α L) U W M)
    (paid : closedAtInput Power.rule.sentence ∈ Ω)
    (sheet : closedAtInput Power.Recode.rule.sentence ∈ Ω)
    (run : AtHead Ω) (low : Inside Γ (targetSite α) L u (2^243))
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ J z, Inside Δ (targetSite (f ∘ α)) (f L) z (2^243) →
      Power.Filtered Δ (targetSite (f ∘ α)) (f u) J z →
      Power.Rows Δ (targetSite (f ∘ α)) (f u) z → Pf Δ .bot d) :
    Pf Γ .bot (max d (2^243)+2^121) := by
  refine pad (Union.withOrder (d:=max d (2^243)+2^120+2048) e un.data.low.ground.equality ?_)
    (by omega)
  intro Δ i _ O
  let P := HF.Formula.mem u L
  let Q := named (targetSite α) u
  let R := Head.cofinal (α 9)
  let S := Head.limitAt (α 9)
  let Ξ := S :: R :: Q :: P :: Δ
  have j : Force.extend id Δ Ξ :=
    Atoms.EqLogic.keep fun _ g => .tail _ (.tail _ (.tail _ (.tail _ g)))
  have ij : Force.extend id Γ Ξ := comp i j
  have lim : Pf Ξ S 0 := get List.mem_cons_self
  have co : Pf Ξ R 48 := get (.tail _ List.mem_cons_self)
  have m : Pf Ξ P 24 := get (.tail _ (.tail _ (.tail _ List.mem_cons_self)))
  have l : Pf Ξ Q 512 := get (.tail _ (.tail _ List.mem_cons_self))
  have e' := comp e ij
  have un' := move un ij
  have b := stages (α:=α) (u:=u) (d:=d+96) e' un' (O.map j) lim co m l run sheet
    (by
      intro k Λ f h γ J st loc
      have r := comp ij h
      refine emit (comp e r) (move un r) paid st loc ?_
      intro p Υ g g' z
      exact go (comp r g') (g J) z)
  have atHead := head (comp e i)
  have lim' : Pf Δ S 256 := atHead.1
  have co' : Pf Δ R 256 := atHead.2
  have a := (b.inlineProof (Order.extra R (Order.extra Q (Order.extra P lim')))).inlineProof
    (Order.extra Q (Order.extra P co'))
  have live : Pf Δ Q (2^243) := carry i low.live
  have mem : Pf Δ P (2^243) := carry i low.low
  apply (mem.cut ((Order.extra P live).cut a)).enlarge
  · simp only [Q,P,Force.named,price,depth,Force.K]
    omega
  omega

open private Prepared.Bearing.anchorDepth from Hub.ForcingPinnedTest
open Prepared.Bearing (anchor)
open Prepared.Bearing.HeadSite (graphSlots)
open Order.Compose.Joint.Ordinals (regulars headClosed)
open GraphKit.Orders (regularF)

/-- At the fourth index, both ω and λ lie strictly below a. -/
private theorem positions {j : Fin 8 → Fin n} (a : Pf Γ (rename j anchor) 0)
    (low : Pf Γ (.mem W (j 1)) 24) :
    Pf Γ (regularF (j 4)) 512 ∧ Pf Γ (.mem (j 4) (j 6)) 566 ∧
    Pf Γ (.mem W (j 4)) 700 ∧ Pf Γ (.mem (j 3) (j 4)) 300 := by
  obtain ⟨reg,_,rise⟩ := regulars a
  have ord := Prepared.Bearing.HeadSite.PinBuild.ordinal reg
  have h := Order.Given.mk a
    ((GraphKit.depth_rename j anchor).le.trans (Prepared.Bearing.anchorDepth.trans (by decide)))
  have g := Order.Given.left (Order.Given.split h)
  have tail := Order.Given.right (Order.Given.split g)
  have c := Order.Given.left (Order.Given.split tail)
  have c₂ := Order.Given.right (Order.Given.split c)
  have c₃ := Order.Given.right (Order.Given.split c₂)
  have l : Pf Γ (.mem (j 3) (j 4)) 300 :=
    pad (Order.Given.pf (Order.Given.left (Order.Given.split c₃))) (by decide)
  have mid : Pf Γ (.mem (j 2) (j 3)) 300 :=
    pad (Order.Given.pf (Order.Given.left (Order.Given.split c₂))) (by decide)
  have bot : Pf Γ (.mem (j 1) (j 2)) 300 :=
    pad (Order.Given.pf (Order.Given.left (Order.Given.split c))) (by decide)
  exact ⟨reg,rise,pad (trans ord (trans ord (trans ord l mid) bot) low) (by decide),l⟩

private theorem listing (e : Force.extend α (expanded (target (site Ω))) Γ)
    (un : Universe Γ α U W M)
    (reg : Pf Γ (regularF (α 9)) 24)
    (rise : Pf Γ (.mem (α 9) (α 11)) 24)
    (small : Pf Γ (.mem W (α 9)) 24)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ L H, Universe Δ (index (f ∘ α) L) H (f W) (f M) → Pf Δ .bot d) :
    Pf Γ .bot (d+2^142+4096) := by
  let Λ := Prepared.Bearing.HeadSite.Five.initial (site Ω)
  have fr := un.data.high.below rise
  have t := fr.existsLevel
  have i := Union.opening t
  have reg' := carry i reg
  rw [Order.Compose.renReg] at reg'
  have low : CheckRank.Frame _ (α 9).succ 0 :=
    ⟨fr.ground.map i,reg',pad t.opened.pf (by decide)⟩
  have ext := comp e i
  have k := (setupLaws Λ).map (comp (Select.headExtension (setupTheory Λ)) ext)
  have u := un.data.map i
  have h : FamilySite.Data _ ((targetSite α).map Fin.succ) W.succ (α 9).succ 0 (α 11).succ M.succ :=
    ⟨low,u.high,carry i small,carry i rise,u.nums,u.carrier,u.names⟩
  have res := Listing.choose (q:=.bot) (d:=d) h k (setupSeparation Λ)
    ((headClosed (setupTheory Λ)).map ext) (of_decide_eq_true rfl) (by
      intro m Δ f j H law live
      exact go (comp i j) (f 0) H ⟨h.map j,live,law⟩)
  exact pad (t.elim (p:=.bot) (done res) (of_decide_eq_true rfl)) (by omega)

theorem withListing (e : Force.extend α (expanded (target (site Ω))) Γ)
    (un : Universe Γ α U W M)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ L H, Universe Δ (index (f ∘ α) L) H (f W) (f M) →
        Pf Δ (.mem (f (α 8)) (f (α 9))) 0 → Pf Δ .bot d) :
    Pf Γ .bot (d+2^143) := by
  have a := carry e (Prepared.Bearing.HeadSite.asAnchor (Prepared.Bearing.HeadSite.full _))
  rw [Line.rename_comp] at a
  let P := rename (α ∘ graphSlots) anchor
  let Q := regularF (α 9)
  let R := HF.Formula.mem (α 9) (α 11)
  let S := HF.Formula.mem W (α 9)
  let A := HF.Formula.mem (α 8) (α 9)
  let Ξ := A :: S :: R :: Q :: P :: Γ
  have i : Force.extend id Γ Ξ :=
    Atoms.EqLogic.keep fun _ h => .tail _ (.tail _ (.tail _ (.tail _ (.tail _ h))))
  have h : Pf (P :: Γ) P 0 := get List.mem_cons_self
  obtain ⟨reg,rise,small,lt⟩ := positions (j:=α ∘ graphSlots) h (Order.extra P un.data.small)
  have j := comp e i
  have t := un.map i
  have l : Pf Ξ A 0 := get List.mem_cons_self
  have r := listing (d:=d) (α:=α) j t (get (.tail _ (.tail _ (.tail _ List.mem_cons_self))))
    (get (.tail _ (.tail _ List.mem_cons_self))) (get (.tail _ List.mem_cons_self)) (by
      intro m Δ f k L H v
      exact go (comp i k) L H v (carry k l))
  have b := r.inlineProof (Order.extra S (Order.extra R (Order.extra Q lt)))
  have c := b.inlineProof (Order.extra R (Order.extra Q small))
  exact pad (((c.inlineProof (Order.extra Q rise)).inlineProof reg).inlineProof a) (by omega)

end Upper
end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureUpperStages

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeHeadCheck
section





/-! # Check names for arbitrary ground sets -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.HeadForcing
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_ex depth_rename)
open Force (Pf K Site get pad ap carry comp checkAt edge carryEdge carryValid)
open Atoms.EqLogic (active eqAt memAt carryActive carryEq)
open Foundation (carryMem)
open Order.Compose (Hit Goal done)
open private Line.rename_and Line.rename_ex Line.rename_comp
  from Hub.ClassCost
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {w : Site n} {f : Fin n → Fin m} {Ω : List (HF.Formula 1)}
  {C D p q r t B s y x h a v b U J H z : Fin n} {Q : HF.Formula n}

open Hierarchy.FirstHead.CheckLow.Build (allChecks atSetup atClosed availDepth)
open Source.Forcing.Realize.Critical.Local.Vacant (closedAtSetup)
open Search.Reflection.Operation.Forward.Joint
open Prepared.Bearing.HeadSite (expanded)

def checkLaw := closedAtInput allChecks

theorem installChecks (b : Background Ω) : Background (checkLaw :: Ω) :=
  b.consClosed (closedAtSetup Hierarchy.FirstHead.CheckLow.Build.atSetup) (by decide) (by decide)

abbrev Checks (Γ : List (HF.Formula n)) := Order.closed n allChecks ∈ Γ

theorem Checks.map (c : Checks Γ) (i : Force.extend f Γ Δ) : Checks Δ :=
  DecoderArithmetic.Values.closedMap i c

theorem atSite {α : Fin 19 → Fin n}
    (e : Force.extend α (expanded (Lookup.target (Lookup.site Ω))) Γ)
    (paid : checkLaw ∈ Ω) : Checks Γ := by
  let Λ := Prepared.Bearing.HeadSite.Five.initial (Lookup.site Ω)
  have c := (Order.Compose.Joint.Ordinals.headClosed (setupTheory Λ)).map e
  exact c _ (setupKept (Prepared.Bearing.HeadSite.Five.keptInitial
    (Lookup.retained (.tail _ (.tail _ paid)))))

/-- The new name can be used in all later extensions. No number
or ordinal test on the argument, or name-domain assumption, is needed. -/
theorem withCheck (c : Checks Γ) (x : Fin n) (room : price Q + 64 ≤ K)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ y, Pf Δ (checkAt y (f x)) 0 → Pf Δ (rename f Q) d) :
    Pf Γ Q (max 2 d + 48) :=
  (atClosed x c).exE (go (Order.added (checkAt 0 x.succ) Γ) 0 (get List.mem_cons_self))
    (Order.room ((availDepth x).trans (by decide))) room

theorem same (u : Decide.CheckUnique.Small Γ) (i : Pf Γ (checkAt y x) 0)
    (j : Pf Γ (checkAt z x) 0) : Pf Γ (.eq y z) (2^244) :=
  u (Atoms.EqLogic.keep (fun _ h => h)) x y z (pad i (by decide)) (pad j (by decide))

theorem readCheck (E : Order.EqEnv Γ) (parent : Pf Γ (checkAt z B) 0)
    (a : Pf Γ (Atoms.EqLogic.active w p y z) 512) (room : price Q + 64 ≤ K)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ b, Pf Δ (.mem b (f B)) 24 → Pf Δ (checkAt (f y) b) 24 →
      Pf Δ (rename f Q) d) : Pf Γ Q (max 1360 d + 48) := by
  have h := Decide.Graph.decode (w:=w) (p:=p) E (pad parent (by decide)) a
  let P := andF (.mem 0 B.succ) (checkAt y.succ 0)
  have k : Hit (P :: Γ.map (rename Fin.succ)) P 0 :=
    ⟨get List.mem_cons_self,by unfold P; rw [depth_and,depth,Decide.CheckSeparation.checkHeight];decide⟩
  exact h.exE (go (Order.added P Γ) 0 k.left.pf k.right.pf)
    (by have := Decide.childDepth y B; unfold Decide.childAt at this; unfold price K; omega) room

theorem putCheck (E : Order.EqEnv Γ) (pair : Order.pairLaw n ∈ Γ)
    (zero : Pf Γ (ex (empty 0)) 512) (u : Decide.CheckUnique.Small Γ)
    (parent : Pf Γ (checkAt z B) 0) (i : Pf Γ (.mem x B) 512)
    (j : Pf Γ (checkAt y x) 0) : Pf Γ (Atoms.EqLogic.active w p y z) (2^244+1289) :=
  Decide.Graph.realiseAt w p E pair zero u (pad parent (by decide)) i (pad j (by decide))

end Q5Bounds.Frontend.SetProof.HeadForcing
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeHeadCheck

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureUpperCheck
section





/-! # Live ordinal checks below a regular level

Separate all checks of elements of the ordinal from its level. An
entry of one of these checks is an empty tag of a check of a smaller
ordinal. The same rank theorem therefore puts that child back in the
family. This certifies all the checks together in the final site.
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
open private setupLaws from Hub.CodeSearchProject
open private basis from Hub.CodeSiteBuildRows
open private Line.rename_comp from Hub.ClassCost
open Power.Recode (Uniform good)
namespace Upper

variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {Ω : List (HF.Formula 1)} {α : Fin 19 → Fin n}
  {U W L M u z β θ H γ J : Fin n}

open Order.Compose (Hit Goal small)
open Order.Compose.Joint.Ordinals (headClosed)
open CheckSeparation
open Force (checkAt)
open Hierarchy.FirstHead.CheckLow (low lowDepth lowAt)
open private Line.rename_and from Hub.ClassCost
open private Family.readTag from Hub.CodeFamilyCleanValue
open private Family.openPair from Hub.CodeFamilyCleanValue
open private Graph.reasonDepth from Hub.CodeDecideChecks
open private NameChild.clean NameChild.family NameChild.carrier NameChild.certified
    NameChild.renFamily NameChild.renCarrier NameChild.atName
  from Hub.CodeFamilyCleanValue

variable {a b x y S t C c g : Fin n} {w : Force.Site n}
attribute [local irreducible] checkAt

private structure Values (Γ : List (HF.Formula n)) (a L S : Fin n) : Prop where
  frame : CheckRank.Frame Γ a L
  rank : Pf Γ (low a L) 0
  filter : Pf Γ (describe .values L a a S) 0

private theorem Values.map (h : Values Γ a L S) (i : Force.extend f Γ Δ) :
    Values Δ (f a) (f L) (f S) := by
  have k := carry i h.rank
  simp only [low,rename,Hierarchy.FirstHead.CheckLow.renClaim] at k
  exact ⟨h.frame.map i,k,carryDescription i h.filter⟩

private theorem Values.bound (h : Values Γ a L S) (sm : Pf Γ (.mem x a) 96)
    (ck : Pf Γ (checkAt y x) 512) : Pf Γ (.mem y L) 513 := by
  have b := (Hit.mk h.rank (small (lowDepth ..))).atSlot x
  rw [Hierarchy.FirstHead.CheckLow.renClaim] at b
  have c := (b.ap sm).atSlot y
  rw [rename,renCheck] at c
  exact (c.ap ck).pf

private theorem Values.put (h : Values Γ a L S) (sm : Pf Γ (.mem x a) 96)
    (ck : Pf Γ (checkAt y x) 512) : Pf Γ (.mem y S) 580 := by
  have c : Goal Γ (childAt y a) 548 := by
    refine Goal.witness x ?_
    rw [Line.rename_and,renCheck]
    exact (done sm).leftRight (done ck)
  exact pad (CheckSeparation.put h.filter (h.bound sm ck)
    (c ((valueDepth ..).le.trans (by decide)))) (by decide)

private theorem tagFromRow (h : Values Γ a L S) (m : Pf Γ (.mem x a) 24)
    (gok : Pf Γ (Graph.good g) 24) (r : Pf Γ (Graph.reason g x t) 550) :
    Pf Γ (tagged S t) 712 := by
  refine Family.openPair (e:=664) (Hit.mk r ((Graph.reasonDepth ..).trans (by decide))) ?_
  intro Δ i b v
  refine Family.openPair (e:=616) v ?_
  intro Θ j entry' tag
  have k := comp i j
  have g' := carry k gok
  rw [Graph.goodMap] at g'
  have a' := h.map k
  have sm := trans (ordOfReg a'.frame.reg) (carry k m) (carry j b.pf)
  have z := a'.put (pad sm (by decide)) (Graph.childCheck g' entry'.pf)
  refine Goal.witness 0 ?_ ((taggedDepth ..).le.trans (by decide))
  rw [Line.rename_and,Graph.tagMap]
  exact (done z).leftRight (done tag.pf)

private theorem taggedOf (h : Values Γ a L S) (m : Pf Γ (.mem z S) 0)
    (inZ : Pf Γ (.mem t z) 24) : Pf Γ (tagged S t) 808 := by
  have q : Hit Γ (childAt z a) 51 :=
    ⟨takeTest h.filter m,(valueDepth ..).le.trans (by decide)⟩
  refine Family.openPair (e:=760) q ?_
  intro Δ i xa chk
  have p := chk
  rw [Graph.checkEq] at p
  refine Family.openPair (e:=712) p ?_
  intro Θ j good row
  have k := comp i j
  have why := Graph.justify (pad good.pf (by decide)) (pad row.pf (by decide))
    (t:=t.succ.succ) (pad (carry k inZ) (by decide))
  exact tagFromRow (h.map k) (carry j xa.pf) good.pf why

private theorem row (h : Values Γ a L S) (m : Pf Γ (.mem z S) 0)
    (u : Pf Γ (entry z y c) 0) (C : Fin n) :
    Pf Γ (Family.entryClauses C S y c) 904 := by
  let P := andF (VonNeumannArithmetic.ordered y.succ c.succ 0) (.mem 0 z.succ)
  have i := Order.added P Γ
  have q := Hit.mk u ((Graph.entDepth ..).trans (by decide))
  have t' := taggedOf (t:=0) (h.map i) (carry i m) q.opened.right.pf
  have t := Hit.mk t' ((taggedDepth ..).le.trans (by decide))
  let Q := andF (HF.Formula.mem 0 S.succ.succ) (Graph.tag 0 (0 : Fin (n+1)).succ)
  have j := Order.added Q (P :: Γ.map (rename Fin.succ))
  have o := carry j q.opened.left.pf
  rw [Graph.orderedEq] at o
  have p := Family.readTag (h.frame.ground.equality.map (comp i j)) C.succ.succ
    (pad t.opened.left.pf (by decide)) t.opened.right.pf o
  have b := t.elim (p:=Family.entryClauses C.succ S.succ y.succ c.succ)
    (e:=720) (done p) (of_decide_eq_true rfl)
  exact q.elim (e:=856) (done b) (of_decide_eq_true rfl)

private theorem clean (h : Values Γ a L S) (C : Fin n) :
    Pf Γ (NameChild.clean C S) 920 := by
  let P := HF.Formula.mem 0 S.succ
  let Δ := P :: Γ.map (rename Fin.succ)
  let Θ := Δ.map (rename Fin.succ)
  let Ξ := entry (2 : Fin (n+3)) 1 0 :: Θ.map (rename Fin.succ)
  have i := Order.added P Γ
  have j : Force.extend Fin.succ Δ Θ := fun _ w => List.mem_map_of_mem w
  have k : Force.extend Fin.succ Θ Ξ := fun _ w => .tail _ (List.mem_map_of_mem w)
  have f := comp i (comp j k)
  have m : Pf Ξ (.mem 2 S.succ.succ.succ) 0 :=
    carry (comp j k) (get (u:=P) List.mem_cons_self)
  have p := row (h.map f) m (y:=1) (c:=0) (get List.mem_cons_self) C.succ.succ.succ
  have goal : Goal Γ (NameChild.clean C S) 920 := (done p).imp.all.all.imp.all
  exact goal (of_decide_eq_true rfl)

private theorem live (data : FamilySite.Data Γ w W a L b M)
    (h : Values Γ a L S) (sm : Pf Γ (.mem x a) 96)
    (ck : Pf Γ (checkAt y x) 512) : Pf Γ (named w y) (2^142) := by
  have rank := CheckRank.memberIn data.low data.high data.rise (h.bound sm ck)
  have l := Order.Compose.inOfMem data.high.lev (pad rank (show _ ≤ 2^140 by decide))
  have dest := (NameChild.atName data.names y).right
  have fam : Goal Γ (NameChild.family y w.carrier) 956 := by
    refine Goal.witness (P:=andF (.mem y.succ 0) (NameChild.clean w.carrier.succ 0)) S ?_
    rw [Line.rename_and]
    exact (done (h.put sm ck)).leftRight (done (clean h _))
  have witness : Goal Γ (NameChild.certified y b) 992 := by
    refine Goal.witness (P:=andF (NameChild.carrier 0 b.succ) (NameChild.family y.succ 0))
      w.carrier ?_
    rw [Line.rename_and,NameChild.renCarrier,NameChild.renFamily]
    exact (done data.carrier).leftRight fam
  have ok := ((done l).leftRight witness) dest.assume.size
  exact pad (Force.ap dest.pf ok) (by decide)

/-- The rank and liveness proofs concern the check returned by withCheck.
The same theorem works for every ordinal strictly below the level. -/
theorem withOrdinal (e : Force.extend α (expanded (target (site Ω))) Γ)
    (data : FamilySite.Data Γ (targetSite α) W a L b M)
    (ck : HeadForcing.checkLaw ∈ Ω)
    (paid : ∀ r ∈ Hierarchy.FirstHead.CheckLow.rules, closedAtInput r.sentence ∈ Ω)
    (lt : Pf Γ (.mem x a) 0)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ y, Pf Δ (checkAt y (f x)) 0 → Inside Δ (targetSite (f ∘ α)) (f L) y (2^243) →
      Pf Δ .bot d) :
    Pf Γ .bot (max d T + 2500) := by
  let Λ := Prepared.Bearing.HeadSite.Five.initial (site Ω)
  have reg : GroundRules.Ready Γ Hierarchy.FirstHead.CheckLow.rules :=
    fun r t => BoundedName.receipt e (paid r t) r List.mem_cons_self
  have r := lowAt reg data.low.reg data.low.lev
  let P := low a L
  have i := Force.addContext Γ P
  have closed := (Order.Compose.Joint.Ordinals.headClosed (setupTheory Λ)).map (comp e i)
  have c := (setupSeparation Λ).valuesAt closed L a
  have h : Pf (P :: Γ) P 0 := get List.mem_cons_self
  have v := useFilter (q:=.bot) (e:=max 2 d+48) c (of_decide_eq_true rfl) (by
    intro Δ j t
    have k := comp i j
    have l := carry j h
    simp only [P,low,rename,Hierarchy.FirstHead.CheckLow.renClaim] at l
    have st : Values Δ a.succ L.succ 0 := ⟨(data.low.map k),l,t⟩
    refine HeadForcing.withCheck (Q:=.bot) (HeadForcing.atSite (comp e k) ck)
      x.succ (of_decide_eq_true rfl) ?_
    intro m Θ f b y hyp
    have g := comp k b
    have sm := pad (carry g lt) (show 0 ≤ 96 by decide)
    have chk := pad hyp (show 0 ≤ 512 by decide)
    have lo := (st.map b).bound sm chk
    have ty := live (data.map g) (st.map b) sm chk
    exact go g y hyp ⟨pad lo (by decide),pad ty (by decide)⟩)
  apply (r.cut v).enlarge
  · have sz := lowDepth a L
    simp only [price,depth,Force.K]
    omega
  omega

/-- The starting check for the tower is chosen in the same upper listing
whose data will be used at every power allocation. -/
theorem withLambda (e : Force.extend α (expanded (target (site Ω))) Γ)
    (un : Universe Γ α U W M)
    (ck : HeadForcing.checkLaw ∈ Ω)
    (paid : ∀ r ∈ Hierarchy.FirstHead.CheckLow.rules, closedAtInput r.sentence ∈ Ω)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ L H y, Universe Δ (index (f ∘ α) L) H (f W) (f M) →
      Pf Δ (checkAt y (f (α 8))) 0 → Inside Δ (targetSite (f ∘ α)) L y (2^243) →
      Pf Δ .bot d) :
    Pf Γ .bot (max d T + 2^144) := by
  refine pad (withListing (d:=max d T+2500) e un ?_) (by omega)
  intro m Δ f i L H high lt
  refine withOrdinal (d:=d) (x:=f (α 8)) (comp e i) high.data ck paid lt ?_
  intro k Ξ g j y ch valid
  exact go (comp i j) (g L) (g H) y (move high j) ch valid

end Upper
end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureUpperCheck

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteRankPairRows
section


/-! # Pairing in the listed universe — literal rows

The two tags have a common empty guard. They are active at every
condition. Reading an arbitrary active row recovers one of the two
literal names. Neither step uses a restriction on the condition's rank.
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

open private Graph.activatePair from Hub.CodeFamilyCheckFirst
open private Order.orLeft Order.orRight from Hub.CodeGroundUniversal
open SetArithmetic (three)

def PairRows (Γ : List (HF.Formula n)) (x y z : Fin n) : Prop :=
  ∃ c a b, Pf Γ (empty c) 0 ∧ Pf Γ (VonNeumannArithmetic.ordered x c a) 0 ∧ Pf Γ (VonNeumannArithmetic.ordered y c b) 0 ∧
    Pf Γ (doubleton a b z) 48

namespace PairRows
theorem map (h : PairRows Γ x y z) (i : Force.extend f Γ Δ) : PairRows Δ (f x) (f y) (f z) := by
  obtain ⟨c,a,b,e,l,r,p⟩ := h
  exact ⟨f c,f a,f b,carry i e,carry i l,carry i r,carry i p⟩

theorem both (h : PairRows Γ x y z) (E : Order.EqEnv Γ) (w : Site n) (p : Fin n) :
    Pf Γ (Atoms.EqLogic.active w p x z) 512 ∧ Pf Γ (Atoms.EqLogic.active w p y z) 512 := by
  obtain ⟨c,a,b,e,l,r,k⟩ := h
  exact ⟨pad (Graph.activatePair w p e l (E.leftMem k)) (by decide),
    pad (Graph.activatePair w p e r (E.rightMem k)) (by decide)⟩

private theorem retag (E : Order.EqEnv Γ) (v₀ : Pf Γ (VonNeumannArithmetic.ordered u v t) 24)
    (h : Pf Γ (.eq t a) 0) : Pf Γ (VonNeumannArithmetic.ordered u v a) 512 := by
  have k : ∀ i, Pf Γ (.eq (three u v t i) (three u v a i)) 2 :=
    Fin.cases (E.refl u) (Fin.cases (E.refl v)
      (Fin.cases (pad h (by decide)) (fun i => i.elim0)))
  have q := E.substitute (VonNeumannArithmetic.ordered (0 : Fin 3) 1 2) (of_decide_eq_true rfl)
    (three u v t) (three u v a) k
  rw [Graph.orderedEq,Graph.orderedEq] at q
  exact pad (ap q v₀) (by decide)

private theorem same (E : Order.EqEnv Γ) (v₀ : Pf Γ (VonNeumannArithmetic.ordered u v t) 24)
    (l : Pf Γ (VonNeumannArithmetic.ordered x c a) 0) (h : Pf Γ (.eq t a) 0) :
    Pf Γ (.eq u x) 1008 ∧ Pf Γ (.eq v c) 1008 := by
  let P := VonNeumannArithmetic.ordered x c a
  let Q := VonNeumannArithmetic.ordered u v a
  have k := (E.push P).push Q
  obtain ⟨s,t⟩ := k.injective (x:=u) (y:=v) (u:=x) (v:=c) (w:=a)
    List.mem_cons_self (.tail _ List.mem_cons_self)
  have w := Order.extra P (retag E v₀ h)
  exact ⟨(s.inlineProof w).inlineProof l,(t.inlineProof w).inlineProof l⟩

private theorem options (E : Order.EqEnv Γ) (h : PairRows Γ x y z)
    (o : Pf Γ (VonNeumannArithmetic.ordered u v t) 24) (m : Pf Γ (.mem t z) 24) :
    Pf Γ (orF (.eq u x) (.eq u y)) 1044 := by
  obtain ⟨c,a,b,e,l,r,k⟩ := h
  have w := Hit.mk (Order.doubletonOut k m) (of_decide_eq_true rfl)
  refine Graph.casesOr (e:=1024) (j:=1024) w (of_decide_eq_true rfl) ?_ ?_
  · exact Order.orLeft (same (E.push _) (Order.extra _ o) (Order.extra _ l)
      (get List.mem_cons_self)).1 (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  · exact Order.orRight (same (E.push _) (Order.extra _ o) (Order.extra _ r)
      (get List.mem_cons_self)).1 (of_decide_eq_true rfl) (of_decide_eq_true rfl)

private theorem opening {P : HF.Formula (n+1)} (_ : Hit Γ (ex P) d) :
    Force.extend Fin.succ Γ (P :: Γ.map (rename Fin.succ)) := Order.added P Γ

theorem either (h : PairRows Γ x y z) (E : Order.EqEnv Γ)
    (a : Pf Γ (Atoms.EqLogic.active w p u z) 512) : Pf Γ (orF (.eq u x) (.eq u y)) 1140 := by
  have k := Hit.mk a (Order.Compose.small (Atoms.EqLogic.activeDepth ..))
  have j := k.opened.left
  have h₁ := h.map (opening k)
  have l := options ((E.map (opening k)).map (opening j))
    (h₁.map (opening j)) j.opened.left.pf j.opened.right.pf
  have s := j.elim (p:=orF (.eq u.succ x.succ) (.eq u.succ y.succ))
    (e:=1044) (done l) (of_decide_eq_true rfl)
  exact k.elim (e:=1092) (done s) (of_decide_eq_true rfl)

end PairRows

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteRankPairRows
