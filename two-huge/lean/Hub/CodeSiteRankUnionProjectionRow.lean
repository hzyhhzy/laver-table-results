import Hub.CodeSiteBuildRows
import Hub.CodeSiteRankFrame
import Hub.ForcingJointSetup
import Hub.CodeSiteChooseFire
import Hub.CodeJointLowCut
import Hub.CodeSetNumeral
import Hub.CodeGroundReflection
import Hub.CodeJointProjectedRank
import Hub.CodeDecideChecks

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteRankUnionProjectionRow
section


/-! # Construct a singleton-labelled row in the Union stage -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Union
open Q5Bounds.Q5.Lower LaverWA0 VonNeumannArithmetic
open SetArithmetic (rename)
open GraphKit (depth depth_rename)
open Force (Pf K get pad carry comp)
open Decide
open Atoms.Equation (makeSet)
open private Line.rename_comp from Hub.ClassCost
variable {n d : Nat} {Γ : List (HF.Formula n)}
  {α : Fin 19 → Fin n} {θ J x z s : Fin n}

theorem makeRow (a : Stage Γ α x θ J) (lz : Pf Γ (.mem z J) 0) (ls : Pf Γ (.mem s J) 0)
    {q : HF.Formula n} (sq : depth q ≤ 430)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m},
      Force.extend f Γ Δ → ∀ c j, Pf Δ (doubleton (f s) (f s) c) 0 →
        Pf Δ (VonNeumannArithmetic.ordered (f z) c j) 0 →
        Pf Δ (.mem j (f J)) 0 → Pf Δ (rename f q) d) :
    Pf Γ q (d+2^221) := by
  let E := empty (0 : Fin (n+1))
  let C := doubleton s.succ.succ s.succ.succ 0
  let O := VonNeumannArithmetic.ordered z.succ.succ.succ 1 0
  let Δ := E :: Γ.map (rename Fin.succ)
  let Ξ := C :: Δ.map (rename Fin.succ)
  let Λ := O :: Ξ.map (rename Fin.succ)
  let L := HF.Formula.mem 0 J.succ.succ.succ
  have i := Order.added E Γ
  have j := Order.added C Δ
  have k := Order.added O Ξ
  have u := Force.addContext Λ L
  have g := comp (comp i j) k
  have b : Pf Λ (doubleton s.succ.succ.succ s.succ.succ.succ 1) 0 :=
    carry k (get (u:=C) List.mem_cons_self)
  have o : Pf Λ O 0 := get List.mem_cons_self
  have e : Pf Λ (empty 2) 0 := carry (comp j k) (get (u:=E) List.mem_cons_self)
  have lo : Pf Λ L (2^220) :=
    Filter.rowAtLevel (x:=2) (a.low.map g) (Graph.carryPair g a.pair)
      e (pad (carry g lz) (by decide)) (pad (carry g ls) (by decide)) b o
  have result := (go (comp g u) 1 0 (Order.extra L b) (Order.extra L o)
    (get List.mem_cons_self)).inlineProof lo
  have p := (Order.makePairs (Graph.carryPair (comp i j) a.pair) z.succ.succ 0).exE
    (q:=rename Fin.succ (rename Fin.succ q)) (e:=2^220+d)
    (by rw [Line.rename_comp, Line.rename_comp]; exact result)
    (of_decide_eq_true rfl) (Order.room (by rw [depth_rename,depth_rename]; exact sq))
  have c := (makeSet (Graph.carryPair i a.pair) s.succ s.succ).exE
    (q:=rename Fin.succ q) p (of_decide_eq_true rfl)
    (Order.room (by rw [depth_rename]; exact sq))
  exact pad (a.zero.exE (q:=q) c (of_decide_eq_true rfl) (Order.room sq)) (by omega)

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Union
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteRankUnionProjectionRow

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteRankUnionFilter
section




/-! # The bounded set of candidate rows for Union

Select a row ⟨z,{s}⟩ exactly when z is a name and one condition s
activates both links from u to z through the same intermediate v.
The bounding set A can be chosen independently of later extensions. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Union
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename three)
open GraphKit (depth depth_and depth_ex depth_rename)
open Order.Compose (Hit Goal done sub iffF)
open Force (Pf K Site named valid get ap pad carry comp)
open Atoms.EqLogic (active activeDepth)
open private Line.rename_and Line.rename_ex Line.rename_comp
  from Hub.ClassCost
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {w : Site n} {f : Fin n → Fin m} {Ω : List (HF.Formula 1)}
  {r u z c s v A Z : Fin n} {Q : HF.Formula n}
local notation "op" => VonNeumannArithmetic.ordered

def parts (w : Site n) (u r z c s v : Fin n) : HF.Formula n :=
  andF (andF (op z c r) (doubleton s s c))
    (andF (andF (Force.valid w s) (named w z))
      (andF (Atoms.EqLogic.active w s v u) (Atoms.EqLogic.active w s z v)))

def test (w : Site n) (u r : Fin n) : HF.Formula n :=
  ex (ex (ex (ex (parts ((((w.map Fin.succ).map Fin.succ).map Fin.succ).map Fin.succ)
    u.succ.succ.succ.succ r.succ.succ.succ.succ 3 2 1 0))))

def describe (w : Site n) (u A Z : Fin n) : HF.Formula n :=
  .all (iffF (.mem 0 Z.succ) (andF (.mem 0 A.succ) (test (w.map Fin.succ) u.succ 0)))

theorem renameParts (f : Fin n → Fin m) :
    rename f (parts w u r z c s v) =
      parts (w.map f) (f u) (f r) (f z) (f c) (f s) (f v) := rfl

theorem renameTest (f : Fin n → Fin m) :
    rename f (test w u r) = test (w.map f) (f u) (f r) := rfl

theorem renameDescribe (f : Fin n → Fin m) :
    rename f (describe w u A Z) = describe (w.map f) (f u) (f A) (f Z) := rfl

theorem partsSize (w : Site n) (u r z c s v : Fin n) :
    depth (parts w u r z c s v) ≤ 120 := by
  have a := activeDepth w s v u
  have b := activeDepth w s z v
  have o := Decide.Graph.ordDepth z c r
  have j : depth (doubleton s s c) ≤ 30 := of_decide_eq_true rfl
  simp only [parts,depth_and,named,Force.valid,depth]
  omega

theorem testSize (w : Site n) (u r : Fin n) : depth (test w u r) ≤ 160 := by
  unfold test
  rw [depth_ex,depth_ex,depth_ex,depth_ex]
  have h := partsSize ((((w.map Fin.succ).map Fin.succ).map Fin.succ).map Fin.succ)
    u.succ.succ.succ.succ r.succ.succ.succ.succ 3 2 1 0
  omega

theorem describeSize (w : Site n) (u A Z : Fin n) :
    depth (describe w u A Z) ≤ 190 := by
  have h := testSize (w.map Fin.succ) u.succ 0
  simp only [describe,iffF,depth_and,depth]
  omega

def filterTest := test (n:=5) ⟨2,3,4⟩ 1 0

def rule := GroundRules.Rule.separate (n:=4) filterTest (by decide)
  ((testSize ..).trans (by decide))

def rules := [rule]

structure Rows (Γ : List (HF.Formula n)) (w : Site n) (u A Z : Fin n) : Prop where
  law : Pf Γ (describe w u A Z) 0

theorem Rows.map (h : Rows Γ w u A Z) (i : Force.extend f Γ Δ) :
    Rows Δ (w.map f) (f u) (f A) (f Z) :=
  ⟨by rw [← renameDescribe]; exact carry i h.law⟩

theorem Rows.atRow (h : Rows Γ w u A Z) (r : Fin n) :
    Hit Γ (iffF (.mem r Z) (andF (.mem r A) (test w u r))) 2 := by
  have p := Hit.mk h.law ((describeSize ..).trans (by decide))
  unfold describe at p
  exact p.atSlot r

theorem Rows.bound (h : Rows Γ w u A Z) (l : Pf Γ (.mem r Z) e) :
    Pf Γ (.mem r A) (e+128) :=
  pad (((h.atRow r).left.ap l).left.pf) (by omega)

theorem Rows.sub (h : Rows Γ w u A Z) : Pf Γ (sub Z A) 512 := by
  have i := Order.added (.mem 0 Z.succ) Γ
  have t := (h.map i).bound (r:=0) (e:=0) (get List.mem_cons_self)
  exact pad ((done t).imp.all (of_decide_eq_true rfl)) (by decide)

theorem Rows.selected (h : Rows Γ w u A Z) (l : Pf Γ (.mem r Z) e) :
    Hit Γ (test w u r) (e+128) :=
  ((h.atRow r).left.ap l).right.pad (by omega)

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Union
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteRankUnionFilter

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteRankUnionFilterWrite
section


/-! # Supply the Union filter once and insert a row into it -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Union
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename three)
open GraphKit (depth depth_and depth_ex depth_rename)
open Order.Compose (Hit Goal done sub iffF)
open Force (Pf K Site named valid get ap pad carry comp)
open Atoms.EqLogic (active activeDepth)
open private Line.rename_and Line.rename_ex Line.rename_comp
  from Hub.ClassCost
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {w : Site n} {f : Fin n → Fin m} {Ω : List (HF.Formula 1)}
  {r u z c s v A Z : Fin n} {Q : HF.Formula n}
local notation "op" => VonNeumannArithmetic.ordered

theorem Rows.put (h : Rows Γ w u A Z) (l : Pf Γ (.mem r A) e)
    (o : Pf Γ (op z c r) d) (jc : Pf Γ (doubleton s s c) d)
    (sv : Pf Γ (Force.valid w s) d) (nz : Pf Γ (named w z) d)
    (v₁ : Pf Γ (Atoms.EqLogic.active w s v u) d)
    (v₂ : Pf Γ (Atoms.EqLogic.active w s z v) d) :
    Pf Γ (.mem r Z) (max d e+512) := by
  have b : Goal Γ (parts w u r z c s v) (d+72) := by
    unfold parts
    exact (((done o).leftRight (done jc)).leftRight
      (((done sv).leftRight (done nz)).leftRight ((done v₁).leftRight (done v₂)))).raise
        (by omega)
  have a : Goal Γ (test w u r) (d+120) := by
    unfold test
    refine Goal.witness (d:=d+108) z ?_
    rw [Line.rename_ex]
    refine Goal.witness (d:=d+96) c ?_
    simp only [Line.rename_ex]
    refine Goal.witness (d:=d+84) s ?_
    rw [Line.rename_ex]
    refine Goal.witness (d:=d+72) v ?_
    simp only [renameParts]
    exact b
  have p := (h.atRow r).right
  exact pad (ap p.pf (((done l).leftRight a) p.assume.size)) (by omega)

private theorem separate (ready : GroundRules.Ready Γ rules) (w : Site n) (u A : Fin n) :
    Pf Γ (ex (describe (w.map Fin.succ) u.succ A.succ 0)) 10 := by
  have i : GroundRules.Rule.separate (n:=4) filterTest (by decide)
      ((testSize ..).trans (by decide)) ∈ rules := List.mem_cons_self
  have h := ready.separate i A (Fin.cases u (three w.carrier w.order w.names))
  simp only [PathSeparate.schema,Line.rename_ex,Line.rename_and,rename,filterTest,renameTest] at h
  exact h

theorem withRows (ready : GroundRules.Ready Γ rules) (w : Site n) (u A : Fin n)
    (size : price Q+64 ≤ K)
    (body : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ Z, Rows Δ (w.map f) (f u) (f A) Z → Pf Δ (rename f Q) d) :
    Pf Γ Q (d+160) := by
  let P := describe (w.map Fin.succ) u.succ A.succ 0
  have sz : depth (ex P) ≤ 430 := by
    have a : depth P ≤ 190 := describeSize ..
    rw [depth_ex]; omega
  have h := body (Order.added P Γ) 0 ⟨get List.mem_cons_self⟩
  exact pad ((separate ready w u A).exE h (Order.room sz) size) (by omega)

open Prepared.Bearing.HeadSite (expanded)
open Order.Compose.Joint.Ordinals (headClosed)

theorem readyAt {α : Fin 19 → Fin n} (paid : ∀ r ∈ rules, closedAtInput r.sentence ∈ Ω)
    (e : Force.extend α (expanded (target (site Ω))) Γ) : GroundRules.Ready Γ rules := by
  let Λ := Prepared.Bearing.HeadSite.Five.initial (site Ω)
  have c := (headClosed (setupTheory Λ)).map e
  exact fun r i => c _ (setupKept (Prepared.Bearing.HeadSite.Five.keptInitial
    (Lookup.retained (.tail _ (.tail _ (paid _ i))))))

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Union
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteRankUnionFilterWrite

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteRankUnionStageOrder
section





/-! # Recover the order and the regular cutoffs from the nineteen slots

Project the final table from the literal diagram at height 48.
The anchor supplies both the last height and the limit-stage property
of the first index. The latter provides arbitrarily large regular
cutoffs below the height of the listed universe.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Union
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
variable {θ J : Fin n}

open Prepared (shiftSlots)
open Prepared.Bearing (anchor terminal)
open Prepared.Bearing.HeadSite (graphSlots)
open GraphKit (Premise.atIndex)
open Order.Compose.Joint.Ordinals (tableAt headClosed frameOf)
open private Order.Given Order.Given.mk Order.Given.left Order.Given.right
  Order.Given.split Order.Given.pf from Hub.CodeEquationForward
open private Prepared.Bearing.anchorDepth from Hub.ForcingPinnedTest
open private Prepared.Bearing.Pin.stages from Hub.ForcingPinApplyBlock
open private Prepared.Bearing.HeadSite.Five.lowTagLaw
  from Hub.CodeSiteChooseFire

private theorem limits {j : Fin 8 → Fin n} (h : Pf Γ (rename j anchor) 0) :
    Pf Γ (Head.limitAt (j 1)) 96 := by
  have i := Order.Given.mk h ((depth_rename j anchor).le.trans (Prepared.Bearing.anchorDepth.trans (by decide)))
  have u := Order.Given.left (Order.Given.split i)
  have t := Order.Given.left (Order.Given.split (Order.Given.left (Order.Given.split u)))
  rw [GraphKit.Premise.atIndex,Line.rename_comp] at t
  exact Order.Given.pf (Order.Given.right (Order.Given.split t))

private theorem tables (Ω : List (HF.Formula 1)) :
    Pf (expanded Ω) (tableAt id) 48 := by
  have i : Force.extend (shiftSlots 14 5) (Prepared.Bearing.HeadSite.diagram Ω) (expanded Ω) :=
    fun _ h => .tail _ (List.mem_map_of_mem h)
  have p : Pf (Prepared.Bearing.HeadSite.diagram Ω) Prepared.Bearing.HeadSite.data 0 :=
    get List.mem_cons_self
  have h := Order.Given.mk p Prepared.Bearing.HeadSite.dataDepth
  exact carry i (Order.Given.pf (Order.Given.left (Order.Given.right h)))

theorem projectionLaw (e : Force.extend α (expanded (target (site Ω))) Γ) :
    Order.closed n LowTag.law ∈ Γ := by
  have c := (headClosed (setupTheory (Prepared.Bearing.HeadSite.Five.initial (site Ω)))).map e
  exact c _ (setupKept (Prepared.Bearing.HeadSite.Five.lowTagLaw (site Ω)))

theorem withOrder (e : Force.extend α (expanded (target (site Ω))) Γ)
    (E : Order.EqEnv Γ)
    (body : ∀ {Δ}, Force.extend id Γ Δ → Pf Δ (Head.limitAt (α 6)) 0 →
      Order.Frame Δ (α 11) (α 14) (α 15) → Pf Δ .bot d) : Pf Γ .bot (d+2048) := by
  let P := rename (α ∘ graphSlots) anchor
  let Q := tableAt α
  let R := Order.atHeight (α 11)
  let S := Head.limitAt (α 6)
  have t := carry e (tables _)
  rw [tableAt,Line.rename_comp] at t
  have a := carry e (Prepared.Bearing.HeadSite.asAnchor (Prepared.Bearing.HeadSite.full _))
  rw [Line.rename_comp] at a
  have h : Pf (P :: Γ) P 0 := get List.mem_cons_self
  have l : Pf Γ S (384+96) := (limits (j:=α ∘ graphSlots) h).inlineProof a
  have b : Pf Γ R (384+144) :=
    (Prepared.Bearing.Pin.stages (a:=α ∘ graphSlots) (E.push P) h).1.inlineProof a
  let Ξ := S :: R :: Q :: Γ
  have k : Force.extend id Γ Ξ :=
    Atoms.EqLogic.keep fun _ u => .tail _ (.tail _ (.tail _ u))
  have o : Order.Frame Ξ (α 11) (α 14) (α 15) :=
    frameOf α (get (.tail _ List.mem_cons_self)) (get (.tail _ (.tail _ List.mem_cons_self)))
  have r := body k (get List.mem_cons_self) o
  exact pad (((r.inlineProof (Order.extra R (Order.extra Q l))).inlineProof
    (Order.extra Q b)).inlineProof t) (by omega)

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Union
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteRankUnionStageOrder

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteRankUnionStageCutoff
section


/-! # Choosing the stage before any projection

The boundedness witness for the parent name gives a single ordinal β
below κ. A regular θ strictly between β and κ works for the whole name.
There is no later choice of θ indexed by a condition.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Union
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
variable {θ J : Fin n}

open GraphKit.Orders (regularF regular limitStage)
open Order.Compose (bounded renBounded renReg small)
variable {β : Fin n}

private def offer (β θ κ : Fin n) := andF (.mem β θ) (andF (.mem θ κ) (regularF θ))

private theorem above (h : Pf Γ (Head.limitAt κ) 0) (l : Pf Γ (.mem β κ) 24) :
    Hit Γ (ex (offer β.succ 0 κ.succ)) 27 := by
  have sm : depth (Head.limitAt κ) ≤ 430 := by
    have s := Order.regularDepth
    simp only [Head.limitAt,depth_rename,limitStage,GraphKit.Orders.above,
      depth_and,depth,depth_ex]
    omega
  have t := Hit.mk h sm
  rw [Head.limitAt,limitStage,Line.rename_and] at t
  have a := t.right
  simp only [GraphKit.Orders.above,rename,Line.rename_ex,Line.rename_and,Line.rename_comp] at a
  have b := a.atSlot β
  simp only [rename,Line.rename_ex,Line.rename_and,Line.rename_comp] at b
  have u : Hit Γ ((HF.Formula.mem β κ).imp (ex (offer β.succ 0 κ.succ))) 26 := b
  exact u.ap l

private theorem opening {P : HF.Formula (n+1)} (_ : Hit Γ (ex P) d) :
    Force.extend Fin.succ Γ (P :: Γ.map (rename Fin.succ)) := Order.added P Γ

private theorem install (a : CheckRank.Frame Γ κ L)
    (r : Pf Γ (regularF θ) 48) (lt : Pf Γ (.mem θ κ) 48)
    (lo : Pf Γ (.mem β θ) 24) (b : Pf Γ (bounded x β) 24)
    (body : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ J, CheckRank.Frame Δ (f θ) J → Pf Δ (.mem (f θ) (f κ)) 24 →
      Pf Δ (.mem (f x) J) 512 → Pf Δ .bot d) : Pf Γ .bot (d+2^105) := by
  let P := regularF θ
  let Q := HF.Formula.mem θ κ
  let Θ := Q :: P :: Γ
  have i : Force.extend id Γ Θ := Atoms.EqLogic.keep fun _ h => .tail _ (.tail _ h)
  have k : Pf Θ Q 24 := get List.mem_cons_self
  have fr := (a.map i).below k
  have h := fr.existsLevel
  have j := opening h
  have t := carry j (get (Γ:=Θ) (u:=P) (d:=24) (.tail _ List.mem_cons_self))
  rw [renReg] at t
  have stage : CheckRank.Frame _ θ.succ 0 :=
    ⟨fr.ground.map j,t,pad h.opened.pf (by decide)⟩
  have B := carry (comp i j) b
  rw [renBounded] at B
  have l := stage.into (carry (comp i j) lo) B
  have o := Order.Compose.Joint.push (level θ.succ 0 :: Θ.map (rename Fin.succ)) (.mem x.succ 0)
  have bad := body (comp i (comp j o)) 0 (stage.map o) (carry (comp j o) k)
    (get List.mem_cons_self)
  have z := h.elim (p:=.bot) (done (bad.inlineProof l)) (of_decide_eq_true rfl)
  exact pad ((z.inlineProof (Order.extra P lt)).inlineProof r) (by omega)

theorem chooseRegular (a : CheckRank.Frame Γ κ L)
    (lim : Pf Γ (Head.limitAt κ) 0) (l : Pf Γ (.mem x L) 24)
    (body : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ θ J, CheckRank.Frame Δ θ J → Pf Δ (.mem θ (f κ)) 24 →
      Pf Δ (.mem (f x) J) 512 → Pf Δ .bot d) : Pf Γ .bot (d+2^110) := by
  have q := a.bound l
  have i := opening q
  have m := carry i lim
  rw [Head.limitAt,Line.rename_comp] at m
  have r := above (κ:=κ.succ) (β:=0) m q.opened.left.pf
  have j := opening r
  have b := carry j q.opened.right.pf
  rw [renBounded] at b
  have bad := install (θ:=0) (β:=1) (a.map (comp i j))
    r.opened.right.right.pf r.opened.right.left.pf r.opened.left.pf b (d:=d)
    (fun k J F l s => body (comp i (comp j k)) _ J F l s)
  have u := r.elim (p:=.bot) (done bad) (of_decide_eq_true rfl)
  exact pad (q.elim (p:=.bot) (done u) (of_decide_eq_true rfl)) (by omega)

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Union
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteRankUnionStageCutoff

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteRankUnionStage
section


/-! # Supply a uniform stage at the actual forcing site

The three facts inserted into the local context are the parent's level
membership, its liveness, and the upper bound θ < b. All are discharged
here. The conclusion retains no hypothesis on local order tables or
the regularity of intermediate ranks.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Union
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
variable {θ J : Fin n}

open private setupLaws from Hub.CodeSearchProject
open Order.Compose (trans ordOfReg)

theorem withStage (e : Force.extend α (expanded (target (site Ω))) Γ)
    (a : Universe Γ α U W M)
    (l : Inside Γ (targetSite α) (α 12) x (57+2^120))
    (body : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ θ J, Stage Δ (f ∘ α) (f x) θ J → Pf Δ .bot d) :
    Pf Γ .bot (d+2^242) := by
  have L := projectionLaw e
  let Λ := Prepared.Bearing.HeadSite.Five.initial (site Ω)
  have t := (setupLaws Λ).map (comp (Select.headExtension (setupTheory Λ)) e)
  let P := HF.Formula.mem x (α 12)
  let Q := named (targetSite α) x
  refine pad (withOrder (d:=d+2^130) e a.data.low.ground.equality ?_) (by omega)
  intro Δ i lim O
  let Θ := Q :: P :: Δ
  have k : Force.extend id Δ Θ := Atoms.EqLogic.keep fun _ h => .tail _ (.tail _ h)
  have j : Force.extend id Γ Θ := comp i k
  have b : Pf Θ .bot (78+d+2^110) := by
    refine chooseRegular (x:=x) (d:=78+d) (a.data.low.map j) (Order.extra Q (Order.extra P lim))
      (get (.tail _ List.mem_cons_self)) ?_
    intro m Ξ f g θ J F h sm
    have w : Force.extend f Γ Ξ := comp j g
    have hi := trans (ordOfReg (a.data.high.map w).reg) (carry w a.data.rise) h
    let R := HF.Formula.mem θ (f (α 11))
    have z := Force.addContext Ξ R
    have r : Force.extend f Γ (R :: Ξ) := comp (f:=f) (g:=id) w z
    have p : Pf Θ (named (targetSite α) x) 512 := get List.mem_cons_self
    have v := t.map r
    have stage : Stage (R :: Ξ) (f ∘ α) (f x) θ J :=
      ⟨F.map z,Order.extra R h,get List.mem_cons_self,Order.extra R sm,
        Order.extra R (carry g p),((O.map k).map g).map z,v.pair,
        DecoderArithmetic.Values.closedMap r L,NumberCases.obtainZero v.nums.seed⟩
    exact (body r θ J stage).inlineProof hi
  have live : Pf Δ Q (57+2^120) := carry i l.live
  have low : Pf Δ P (57+2^120) := carry i l.low
  exact pad ((b.inlineProof (Order.extra P live)).inlineProof low) (by omega)

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Union
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteRankUnionStage

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteRankUnionEligible
section


/-! # Returning the filtered name to the universe

All accepted rows lie in the one regular stage selected for their
parent. A subset of that stage belongs to the listed rank, hence
also to the high rank. The latter bound discharges the rank input
of the hereditary-row certificate.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Union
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
variable {θ J : Fin n}

open private setupLaws from Hub.CodeSearchProject

theorem Stage.eligible (s : Stage Γ α x θ J)
    (e : Force.extend α (expanded (target (site Ω))) Γ)
    (u : Universe Γ α U W M) (b : Live.Rows Γ (targetSite α) z)
    (r : Pf Γ (Order.Compose.sub z J) 512) :
    Inside Γ (targetSite α) (α 12) z (2^243) := by
  let Λ := Prepared.Bearing.HeadSite.Five.initial (site Ω)
  have k := (setupLaws Λ).map (comp (Select.headExtension (setupTheory Λ)) e)
  have lo := CheckRank.subsetIn s.low u.data.low s.small r
  have hi := CheckRank.memberIn u.data.low u.data.high u.data.rise lo
  have t := Live.ofRows u.data s.pair k.unions b (pad hi (by decide))
  exact ⟨pad lo (by decide),pad t (by decide)⟩

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Union
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteRankUnionEligible

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteBoundedName
section



/-! # Building a low forcing name by filtering a bounded set

Slot zero is the candidate row. The other slots of the filter are
parameters that stay fixed while the candidate varies. The application
supplies the row test and a proof that accepted pairs are legal entries.
The frontend handles substitution, Separation, the stage bound and
reopening the table in later contexts. -/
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

namespace BoundedName
open Order.Compose (sub iffF)
variable {k e : Nat} {J : Fin n} {σ : Fin k → Fin n}

structure Test (k : Nat) where
  code : HF.Formula (k+1)
  slots : k ≤ 9
  size : depth code ≤ 419

variable {P : Test k}

def Test.rule (P : Test k) :=
  GroundRules.Rule.separate P.code P.slots (P.size.trans (by decide))

def Test.atRow (P : Test k) (σ : Fin k → Fin n) (r : Fin n) :=
  rename (Fin.cases r σ) P.code

theorem rowMap (f : Fin n → Fin m) :
    rename f (P.atRow σ r) = P.atRow (f ∘ σ) (f r) := by
  rw [Test.atRow,Test.atRow,Line.rename_comp]
  exact congrArg (fun g => rename g P.code) (funext (Fin.cases rfl (fun _ => rfl)))

def describe (P : Test k) (σ : Fin k → Fin n) (J z : Fin n) : HF.Formula n :=
  .all (iffF (.mem 0 z.succ) (andF (.mem 0 J.succ) (P.atRow (Fin.succ ∘ σ) 0)))

theorem descMap (f : Fin n → Fin m) :
    rename f (describe P σ J z) = describe P (f ∘ σ) (f J) (f z) := by
  simp only [describe,iffF,rename,Line.rename_and,rowMap]
  rfl

theorem formula (P : Test k) (σ : Fin k → Fin n) (J : Fin n) :
    rename (Fin.cases J σ) (PathSeparate.schema P.code) =
      ex (describe P (Fin.succ ∘ σ) J.succ 0) := by
  have eq : (fun i => Fin.cases (0 : Fin (n+2)) (Fin.succ ∘
      fun i => Fin.cases (0 : Fin (n+1)) (Fin.succ ∘ Fin.cases J σ) i) i) ∘
        PathSeparate.indices k = Fin.cases 0 (Fin.succ ∘ Fin.succ ∘ σ) :=
    funext (Fin.cases rfl (fun _ => rfl))
  simp only [PathSeparate.schema,Line.rename_ex,rename,Line.rename_and,Line.rename_comp,eq]
  rfl

theorem cost (P : Test k) (σ : Fin k → Fin n) (J z : Fin n) :
    depth (describe P σ J z) ≤ 427 := by
  have := P.size
  simp only [describe,iffF,Test.atRow,depth,depth_and,depth_rename]
  omega

structure Table (Γ : List (HF.Formula n)) (P : Test k) (σ : Fin k → Fin n) (J z : Fin n) : Prop where
  law : Pf Γ (describe P σ J z) 0

theorem Table.map (h : Table Γ P σ J z) (i : Force.extend f Γ Δ) :
    Table Δ P (f ∘ σ) (f J) (f z) :=
  ⟨by rw [←descMap]; exact carry i h.law⟩

theorem Table.atRow (h : Table Γ P σ J z) (r : Fin n) :
    Hit Γ (iffF (.mem r z) (andF (.mem r J) (P.atRow σ r))) 2 := by
  have a := Hit.mk h.law ((cost ..).trans (by decide))
  unfold describe at a
  have g := a.atSlot r
  simp only [iffF,Line.rename_and,rename,rowMap] at g
  exact g

theorem Table.subset (h : Table Γ P σ J z) : Pf Γ (sub z J) 512 := by
  have i := Order.added (.mem 0 z.succ) Γ
  have t := (((h.map i).atRow 0).left.ap (get (d:=0) List.mem_cons_self)).left
  exact pad ((done t.pf).imp.all (of_decide_eq_true rfl)) (by decide)

theorem Table.selected (h : Table Γ P σ J z) (m : Pf Γ (.mem r z) 24) :
    Hit Γ (P.atRow σ r) 51 := ((h.atRow r).left.ap m).right

theorem Table.put (h : Table Γ P σ J z) (m : Pf Γ (.mem r J) d)
    (ok : Pf Γ (P.atRow σ r) e) : Pf Γ (.mem r z) (max d e+27) := by
  have step := (h.atRow r).right
  exact pad (ap step.pf (((done m).leftRight (done ok)) step.assume.size)) (by omega)

theorem withTable {rules : List GroundRules.Rule} (ready : GroundRules.Ready Γ rules)
    (paid : P.rule ∈ rules) (σ : Fin k → Fin n) (J : Fin n)
    (body : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ z, Table Δ P (f ∘ σ) (f J) z → Pf Δ .bot d) :
    Pf Γ .bot (d+96) := by
  have h := ready.separate paid J σ
  rw [formula] at h
  let V := describe P (Fin.succ ∘ σ) J.succ 0
  have sz : depth (ex V) ≤ 430 := by
    have l : depth V ≤ 427 := cost ..
    rw [depth_ex]; omega
  have bad := body (Order.added V Γ) 0 ⟨get List.mem_cons_self⟩
  have := P.slots
  exact pad (h.exE (q:=.bot) bad (Order.room sz) (of_decide_eq_true rfl)) (by omega)

end BoundedName
end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteBoundedName

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteBoundedNameUse
section


/-! # Reading a bounded name after extending the forcing context -/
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

namespace BoundedName
open Order.Compose (sub iffF)
variable {k e : Nat} {J : Fin n} {σ : Fin k → Fin n}

variable {P : Test k} {θ : Fin n}

private theorem opening {V : HF.Formula (n+1)} (_ : Hit Γ (ex V) d) :
    Force.extend Fin.succ Γ (V :: Γ.map (rename Fin.succ)) := Order.added V Γ

/-- Read both parts of the row that is active at this condition.
The entry, the condition test and the filter are all about that same row. -/
theorem Table.readAt (a : Table Γ P σ J z)
    (obs : Pf Γ (Atoms.EqLogic.active w t y z) e) (small : depth q ≤ 430)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ c r, Pf Δ (VonNeumannArithmetic.ordered (f y) c r) 24 →
      Pf Δ (Filter.mark (w.map f) (f t) c) 24 →
      Pf Δ (.mem r (f J)) 51 → Hit Δ (P.atRow (f ∘ σ) r) 51 →
      Pf Δ (rename f q) d) : Pf Γ q (max (max e 24) d+96) := by
  have b := Hit.mk obs ((activeDepth ..).trans (by decide))
  have j := b.opened.left
  have i := comp (opening b) (opening j)
  have v := ((a.map i).atRow 0).left.ap j.opened.right.pf
  have p := go i (Fin.succ 0) 0 j.opened.left.pf (carry (opening j) b.opened.right.pf)
    v.left.pf v.right
  have u := j.elim (p:=rename Fin.succ q) (e:=d)
    (by rw [Line.rename_comp]; exact done p) ((depth_rename ..).le.trans small)
  exact pad (b.elim (p:=q) (e:=max 24 d+48) (done u) small) (by omega)

theorem Table.readActive (a : Table Γ P σ J z)
    (obs : Pf Γ (Atoms.EqLogic.active w t y z) 512) (small : depth q ≤ 430)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ c r, Pf Δ (VonNeumannArithmetic.ordered (f y) c r) 24 →
      Pf Δ (Filter.mark (w.map f) (f t) c) 24 →
      Pf Δ (.mem r (f J)) 51 → Hit Δ (P.atRow (f ∘ σ) r) 51 →
      Pf Δ (rename f q) d) : Pf Γ q (max 512 d+96) :=
  a.readAt obs small go

/-- A legal row names a live child with an allowed tag. -/
theorem Table.live (a : Table Γ P σ J z)
    (ok : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ x c r, Pf Δ (VonNeumannArithmetic.ordered x c r) 24 →
      Hit Δ (P.atRow (f ∘ σ) r) 51 →
      Pf Δ (Family.entryClauses (f w.carrier) (f w.names) x c) (2^139)) :
    Live.Rows Γ w z := by
  intro m Δ f i x c v
  have g := Hit.mk v ((Graph.entDepth ..).trans (by decide))
  have j := comp i (opening g)
  have u := ok j x.succ c.succ 0 g.opened.left.pf ((a.map j).selected g.opened.right.pf)
  exact pad (g.elim (p:=Family.entryClauses (f w.carrier) (f w.names) x c)
    (e:=2^139) (done u) (of_decide_eq_true rfl)) (by decide)

theorem receipt (e : Force.extend α (expanded (target (site Ω))) Γ)
    {rule : GroundRules.Rule} (paid : closedAtInput rule.sentence ∈ Ω) :
    GroundRules.Ready Γ [rule] := by
  let Λ := Prepared.Bearing.HeadSite.Five.initial (site Ω)
  have c := (Order.Compose.Joint.Ordinals.headClosed (setupTheory Λ)).map e
  intro r hr
  obtain rfl := List.mem_singleton.mp hr
  exact c _ (setupKept (Prepared.Bearing.HeadSite.Five.keptInitial
    (Lookup.retained (.tail _ (.tail _ paid)))))

/-- The callback gets both the rank certificate and the membership law
for the very same new name. The whole step adds at most 96 to height. -/
theorem withName (P : Test k) (σ : Fin k → Fin n)
    (e : Force.extend α (expanded (target (site Ω))) Γ)
    (paid : closedAtInput P.rule.sentence ∈ Ω)
    (u : Universe Γ α U W M) (s : Union.Stage Γ α x θ J)
    (legal : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ z, Table Δ P (f ∘ σ) (f J) z → Live.Rows Δ (targetSite (f ∘ α)) z)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ z, Inside Δ (targetSite (f ∘ α)) (f (α 12)) z (2^243) →
      Table Δ P (f ∘ σ) (f J) z → Pf Δ .bot d) :
    Pf Γ .bot (d+96) := by
  refine withTable (P:=P) (receipt e paid) List.mem_cons_self σ J ?_
  intro m Δ f i z table
  exact go i z ((s.map i).eligible (comp e i) (u.map i) (legal i z table) table.subset) table

end BoundedName
end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteBoundedNameUse

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteRankCommonLaw
section



/-! # Common bounds from two fixed laws of the rank

Fix x and y in the named universe U. Use its pairing law to obtain
a member p of U containing x and y, using reflexivity at both points.
Use the union law of U on p to get a member z of U. For any ambient
t in x, transitivity puts t in U. Thus the restricted union test
can be instantiated at this very t, and x witnesses its inner
existential. This proves x ⊆ z. Repeat with y and return z.

Both existential eliminations below use exactly the guarded negated
universal that occurs in the relativized formulas. No witness is
chosen outside the continuation in which the two laws are available.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Common
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename)
open GraphKit (depth depth_and depth_ex)
open Measure (Pr R ask askI take specialize move)
open Superhuge (both subset)
open private Line.downF Line.commonF from Hub.ClassCost
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {U x y p z t : Fin n} {P : HF.Formula (n+1)}

def refl : HF.Formula n := .all (.eq 0 0)
def down (U : Fin n) : HF.Formula n :=
  .all (.all (.imp (.mem 1 U.succ.succ) (.imp (.mem 0 1) (.mem 0 U.succ.succ))))
def pair (U x y p : Fin n) : HF.Formula n :=
  .all (.imp (.mem 0 U.succ)
    (both (.mem 0 p.succ) (orF (.eq 0 x.succ) (.eq 0 y.succ))))
def union (U p z : Fin n) : HF.Formula n :=
  .all (.imp (.mem 0 U.succ)
    (both (.mem 0 z.succ) (ask U.succ (andF (.mem 0 p.succ.succ) (.mem 1 0)))))
def pairs (U : Fin n) : HF.Formula n :=
  .all (.imp (.mem 0 U.succ) (.all (.imp (.mem 0 U.succ.succ)
    (ask U.succ.succ (pair U.succ.succ.succ 2 1 0)))))
def unions (U : Fin n) : HF.Formula n :=
  .all (.imp (.mem 0 U.succ) (ask U.succ (union U.succ.succ 1 0)))
def bound (U x y : Fin n) : HF.Formula n :=
  ex (andF (.mem 0 U.succ) (andF (subset x.succ 0) (subset y.succ 0)))

theorem pairAt : pairs (0 : Fin 1) = Prepared.Tag.closedAt (PureZFCore.sentence .pairing) := rfl
theorem unionAt : unions (0 : Fin 1) = Prepared.Tag.closedAt (PureZFCore.sentence .union) := rfl

def openAt (Γ : List (HF.Formula n)) (U : Fin n) (P : HF.Formula (n+1)) :=
  P :: HF.Formula.mem 0 U.succ :: Γ.map (rename Fin.succ)

theorem enter (Γ : List (HF.Formula n)) (U : Fin n) (P : HF.Formula (n+1)) :
    Force.extend Fin.succ Γ (openAt Γ U P) :=
  fun _ i => .tail _ (.tail _ (List.mem_map_of_mem i))

theorem reject (u : Pr Γ (ask U P) d) (small : depth P ≤ 512)
    (bad : Pr (openAt Γ U P) .bot e) : Pr Γ .bot (max d (e+8)+1) := by
  have h : Pr Γ (.all (.imp (.mem 0 U.succ) (.imp P .bot))) (e+8) := by
    unfold openAt at bad
    apply bad.impI.impI.allI.enlarge _ le_rfl
    simp only [price,depth,Measure.R]
    omega
  exact Measure.ap u h

private theorem choose (a : Pr Γ (pair U x y p) 0) (live : Pr Γ (.mem t U) 0)
    (h : Pr Γ (orF (.eq t x) (.eq t y)) 16) : Pr Γ (.mem t p) 28 := by
  have atom : Pr Γ ((HF.Formula.mem t U).imp
      (both (.mem t p) (orF (.eq t x) (.eq t y)))) 2 :=
    specialize a t (of_decide_eq_true rfl)
  exact Measure.ap ((Measure.ap atom live).right (of_decide_eq_true rfl)) h

theorem first (r : Pr Γ refl 0) (a : Pr Γ (pair U x y p) 0) (h : Pr Γ (.mem x U) 0) :
    Pr Γ (.mem x p) 28 := by
  apply choose a h
  have eq : Pr Γ (.eq x x) 2 := specialize r x (of_decide_eq_true rfl)
  let D := HF.Formula.imp (.eq x x) .bot
  let E := HF.Formula.imp (.eq x y) .bot
  have bad : Pr (D :: Γ) .bot 3 :=
    Measure.ap (take (d:=0) List.mem_cons_self) (eq.weaken (fun _ i => .tail _ i))
  have no : Pr (E :: D :: Γ) .bot 3 := bad.weaken (fun _ i => .tail _ i)
  exact no.impI.classical.impI.enlarge (of_decide_eq_true rfl) (by decide)

theorem second (r : Pr Γ refl 0) (a : Pr Γ (pair U x y p) 0) (h : Pr Γ (.mem y U) 0) :
    Pr Γ (.mem y p) 28 := by
  apply choose a h
  have eq : Pr Γ (.eq y y) 2 := specialize r y (of_decide_eq_true rfl)
  have yes : Pr ((HF.Formula.imp (.eq y x) .bot) :: Γ) (.eq y y) 2 :=
    eq.weaken (fun _ i => .tail _ i)
  exact yes.impI.enlarge (of_decide_eq_true rfl) (by decide)

theorem includeOne (a : Pr Γ (down U) 0) (b : Pr Γ (union U p z) 0)
    (old : Pr Γ (.mem x U) 0) (h : Pr Γ (.mem x p) 28) :
    Pr Γ (subset x z) 65 := by
  let D := HF.Formula.mem 0 x.succ :: Γ.map (rename Fin.succ)
  have i : Force.extend Fin.succ Γ D := fun _ j => .tail _ (List.mem_map_of_mem j)
  have lo : Pr D (down U.succ) 0 := move i a
  have m : Pr D (.mem 0 x.succ) 0 := take List.mem_cons_self
  have v : Pr D (.mem x.succ U.succ) 0 := move i old
  have r : Pr D ((HF.Formula.mem x.succ U.succ).imp
      ((HF.Formula.mem 0 x.succ).imp (.mem 0 U.succ))) 4 :=
    specialize (specialize lo x.succ (of_decide_eq_true rfl)) 0 (of_decide_eq_true rfl)
  have l := Measure.ap (Measure.ap r v) m
  have u : Pr D (union U.succ p.succ z.succ) 0 := move i b
  let C := andF (HF.Formula.mem 0 p.succ.succ) (.mem 1 0)
  have q : Pr D ((HF.Formula.mem 0 U.succ).imp (both (.mem 0 z.succ) (ask U.succ C))) 2 :=
    specialize u 0 (of_decide_eq_true rfl)
  have c : Pr D (andF (.mem x.succ p.succ) (.mem 0 x.succ)) 52 :=
    (move i h).andI m (of_decide_eq_true rfl)
  have witness := askI (v:=C) x.succ v c (of_decide_eq_true rfl)
  have joined := Measure.ap ((Measure.ap q l).right (of_decide_eq_true rfl)) witness
  exact joined.impI.allI.enlarge (of_decide_eq_true rfl) le_rfl

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Common
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteRankCommonLaw

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteRankCommonProof
section


/-! # Discharge the pair and the union in the common-bound deduction -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Common
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename)
open GraphKit (depth depth_and depth_ex)
open Measure (Pr R ask askI take specialize move)
open Superhuge (both subset)
open private Line.downF Line.commonF from Hub.ClassCost
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {U x y p z t : Fin n} {P : HF.Formula (n+1)}

private theorem provide (dwn : Pr Γ (down U) 0) (r : Pr Γ refl 0)
    (pr : Pr Γ (pair U x y p) 0) (un : Pr Γ (union U p z) 0)
    (hx : Pr Γ (.mem x U) 0) (hy : Pr Γ (.mem y U) 0) (hz : Pr Γ (.mem z U) 0) :
    Pr Γ (bound U x y) 125 := by
  have h := includeOne dwn un hx (first r pr hx)
  have k := includeOne dwn un hy (second r pr hy)
  have both := h.andI k (of_decide_eq_true rfl)
  exact Deriv.exI (p:=andF (.mem 0 U.succ) (andF (subset x.succ 0) (subset y.succ 0))) z
    (hz.andI both (of_decide_eq_true rfl)) (of_decide_eq_true rfl)

private theorem afterPair (dwn : Pr Γ (down U) 0) (r : Pr Γ refl 0)
    (pr : Pr Γ (pair U x y p) 0) (un : Pr Γ (unions U) 0)
    (hx : Pr Γ (.mem x U) 0) (hy : Pr Γ (.mem y U) 0) (hp : Pr Γ (.mem p U) 0)
    (no : Pr Γ ((bound U x y).imp .bot) 0) : Pr Γ .bot 135 := by
  let G := union U.succ p.succ 0
  have h : Pr Γ ((HF.Formula.mem p U).imp (ask U G)) 2 := specialize un p (of_decide_eq_true rfl)
  refine reject (e:=126) (Measure.ap h hp) (of_decide_eq_true rfl) ?_
  have j := enter Γ U G
  have u := provide (U:=U.succ) (p:=p.succ) (x:=x.succ) (y:=y.succ) (z:=0)
    (move j dwn) (move j r) (move j pr) (take List.mem_cons_self)
    (move j hx) (move j hy) (take (.tail _ List.mem_cons_self))
  exact Measure.ap (move j no) u

private theorem refuted (dwn : Pr Γ (down U) 0) (r : Pr Γ refl 0)
    (pr : Pr Γ (pairs U) 0) (un : Pr Γ (unions U) 0)
    (hx : Pr Γ (.mem x U) 0) (hy : Pr Γ (.mem y U) 0)
    (no : Pr Γ ((bound U x y).imp .bot) 0) : Pr Γ .bot 144 := by
  have first := Measure.ap (specialize pr x (of_decide_eq_true rfl)) hx
  let P := pair U.succ x.succ y.succ 0
  have b : Pr Γ ((HF.Formula.mem y U).imp (ask U P)) 5 :=
    specialize first y (of_decide_eq_true rfl)
  refine reject (e:=135) (Measure.ap b hy) (of_decide_eq_true rfl) ?_
  have j := enter Γ U P
  exact afterPair (U:=U.succ) (p:=0) (x:=x.succ) (y:=y.succ)
    (move j dwn) (move j r) (take List.mem_cons_self) (move j un) (move j hx)
    (move j hy) (take (.tail _ List.mem_cons_self)) (move j no)

def assumptions : List (HF.Formula 1) :=
  [Line.downF,Prepared.Tag.closedAt (PureZFCore.sentence .pairing),
    Prepared.Tag.closedAt (PureZFCore.sentence .union),refl]

theorem proof : Pr assumptions Line.commonF 166 := by
  let C := (assumptions.map (rename Fin.succ)).map (rename Fin.succ)
  let D := (bound 2 1 (0 : Fin 3)).imp .bot :: HF.Formula.mem 0 2 :: HF.Formula.mem 1 2 :: C
  have a : Pr D (down 2) 0 :=
    take (.tail _ (.tail _ (.tail _ List.mem_cons_self)))
  have r : Pr D refl 0 :=
    take (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self))))))
  have b : Pr D (pairs 2) 0 :=
    take (.tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self))))
  have c : Pr D (unions 2) 0 :=
    take (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self)))))
  have no := refuted (x:=1) (y:=0) a r b c
    (take (.tail _ (.tail _ List.mem_cons_self))) (take (.tail _ List.mem_cons_self))
    (take List.mem_cons_self)
  exact no.impI.classical.impI.impI.allI.allI.enlarge (of_decide_eq_true rfl) le_rfl

theorem small : ∀ v ∈ assumptions, depth v ≤ 2^220 := by
  intro v i
  simp only [assumptions,List.mem_cons,List.not_mem_nil,or_false] at i
  rcases i with rfl|rfl|rfl|rfl <;> decide +kernel

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Common
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteRankCommonProof

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteRankCommon
section


/-! # Force the common-bound proof at the named rank -/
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
open Prepared.Tag (closedAt)
open Force (Bundle tr)
open private Line.downF Line.commonF from Hub.ClassCost
open private Below belowOf targetMap atPair from Hub.CodeSiteBuildRows
variable {α : Fin 19 → Fin n} {P : HF.Formula 1}

attribute [local irreducible] Force.tr

def Short (Ω : List (HF.Formula 1)) (P : HF.Formula 1) : Prop :=
  ∀ {n} {Γ : List (HF.Formula n)} {α : Fin 19 → Fin n},
    Force.extend α (expanded (target (site Ω))) Γ →
    ∀ {U W M}, Universe Γ α U W M →
    Pf Γ (tr (targetSite α) (α 13) (fun _ => U) P) (2^250)

theorem Short.test (h : Short Ω P) : Test Ω P := by
  intro n Γ α e U W M u
  exact pad (h e u) (by decide)

private theorem downAt (Ω : List (HF.Formula 1)) : Short Ω Line.downF := by
  intro n Γ α e U W M u
  unfold Line.downF
  refine pad (Decide.forallI (d:=2^249+42) (of_decide_eq_true rfl) ?_) (by decide)
  intro m Δ f i x _
  refine Decide.forallI (d:=2^249+36) (of_decide_eq_true rfl) ?_
  intro k Θ g j y _
  have chain := comp (comp e i) j
  have q : Below Θ (targetSite (g ∘ f ∘ α)) (g (f U)) := belowOf chain ((u.map i).map j)
  rw [targetMap,targetMap]
  exact atPair (Fin.cases y (g ∘ Fin.cases x (f ∘ (fun _ : Fin 1 => U))))
    (g (f (α 13))) q

private theorem same (A : Foundation.Data Γ w) (h : Pf Γ (Force.valid w p) T)
    (σ : Fin 1 → Fin n) : Pf Γ (tr w p σ Common.refl) (2^250) := by
  unfold Common.refl
  refine pad (Decide.forallI (d:=T+1) (of_decide_eq_true rfl) ?_) (by decide)
  intro m Δ f i x _
  unfold tr
  have l := ap ((A.map i).here.refl (f p) x) (Force.carryValid i h)
  unfold Atoms.EqLogic.eqAt tr at l
  exact l

theorem common (pair : Short Ω (closedAt (PureZFCore.sentence .pairing)))
    (union : Short Ω (closedAt (PureZFCore.sentence .union))) : Component Ω Line.commonF := by
  intro n Γ α e U W M u
  let Ξ := full (Joint.augment (baseList (site Ω)))
  have data := Measure.Pinned.siteAt e (setupSite (collectionInputs (Operation.base Ξ)))
  have v := Measure.Pinned.validAt e
  have k : Bundle.Ready Γ (targetSite α) (α 13) (fun _ => U) Common.assumptions (2^250) := by
    refine ⟨⟨fun p i => ?_⟩,v, fun _ => pad u.name (by decide)⟩
    rcases List.mem_cons.mp i with rfl | i
    · exact downAt Ω e u
    rcases List.mem_cons.mp i with rfl | i
    · exact pair e u
    rcases List.mem_cons.mp i with rfl | i
    · exact union e u
    obtain rfl := List.mem_singleton.mp i
    exact same data v _
  exact pad (k.force Common.proof le_rfl Common.small data.order (by decide)) (by decide)

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteRankCommon

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteRankUnionSpec
section



/-! # The common contract for the two-step union name -/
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

open Prepared.Tag
open Prepared.Bearing.HeadSite (expanded)
open Measure.Pinned (targetSite)
open Force (Bundle tr)
open private Line.downF Line.powersF Line.commonF Line.omegaF
  from Hub.ClassCost

open Force (valid edge carryValid carryEdge N)
open Atoms.EqLogic (eqAt memAt carryEq)
open SetArithmetic (three)
variable {s r t z u v a b j : Fin n} {α : Fin 19 → Fin n}

namespace Union
open Atoms.EqLogic (active)

/-- The two literal entries must be active at a single condition. -/
def Compress (Γ : List (HF.Formula n)) (w : Site n) (u z : Fin n) : Prop :=
  ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ t v a, Pf Δ (Force.valid (w.map f) t) 512 →
      Pf Δ (Atoms.EqLogic.active (w.map f) t v (f u)) 512 → Pf Δ (Atoms.EqLogic.active (w.map f) t a v) 512 →
      Pf Δ (Atoms.EqLogic.active (w.map f) t a (f z)) (2^243)

def Expand (Γ : List (HF.Formula n)) (w : Site n) (u z : Fin n) : Prop :=
  ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ t a, Pf Δ (Force.valid (w.map f) t) 512 → Pf Δ (Atoms.EqLogic.active (w.map f) t a (f z)) 512 →
    ∀ {d : Nat}, (∀ {k} {Ξ : List (HF.Formula k)} {g : Fin m → Fin k}, Force.extend g Δ Ξ →
      ∀ v, Pf Ξ (Atoms.EqLogic.active (w.map (g ∘ f)) (g t) v (g (f u))) 512 →
        Pf Ξ (Atoms.EqLogic.active (w.map (g ∘ f)) (g t) (g a) v) 512 → Pf Ξ .bot d) →
      Pf Δ .bot (d+2^243)

theorem Compress.map (p : Compress Γ w u z) (i : Force.extend f Γ Δ) :
    Compress Δ (w.map f) (f u) (f z) := fun j => p (comp i j)

theorem Expand.map (p : Expand Γ w u z) (i : Force.extend f Γ Δ) :
    Expand Δ (w.map f) (f u) (f z) := fun j => p (comp i j)

def query : HF.Formula 3 := Core.inside 2 (andF (.mem 0 2) (.mem 1 0))
def claim : HF.Formula 3 := Common.union 2 1 0

def Produce (Ω : List (HF.Formula 1)) : Prop :=
  ∀ {n} {Γ : List (HF.Formula n)} {α : Fin 19 → Fin n},
    Force.extend α (expanded (target (site Ω))) Γ →
    ∀ {U W M}, Universe Γ α U W M → ∀ p x u,
    Pf Γ (Force.valid (targetSite α) p) 512 → Pf Γ (eqAt (targetSite α) p x u) 512 →
    Inside Γ (targetSite α) (α 12) u (57+2^120) →
    (∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ → ∀ z,
      Inside Δ (targetSite (f ∘ α)) (f (α 12)) z (2^243) →
      Pf Δ (tr (targetSite (f ∘ α)) (f p) (Fin.cases z (two (f x) (f U))) claim) (2^249) →
      Pf Δ .bot (2^249+2^247)) → Pf Γ .bot (2^249+2^248)

end Union

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteRankUnionSpec

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteRankUnionReverseEntry
section




/-! # Two successive refinements for the reverse direction of Union

Keep the condition r denying a ∈ Z, as well as a path from each current
condition to r. The equality x = u travels down that same path. At a
condition with v ∈ x and a ∈ v, replace x by u and open v ∈ u. This
produces an actual child b with v = b. Transport a ∈ v to a ∈ b and open
it at another refinement. The result is an active c in b with a = c.
Lower the first activity b in u to this last refinement. Cut this lowered
activity into the context so that both arguments of Compress apply at
one condition and to this exact b. The active c in Z now forces a ∈ Z,
contradicting the original denial along the composite path. -/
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

open Prepared.Tag
open Prepared.Bearing.HeadSite (expanded)
open Measure.Pinned (targetSite)
open Force (Bundle tr)
open private Line.downF Line.powersF Line.commonF Line.omegaF
  from Hub.ClassCost

open Force (valid edge carryValid carryEdge N)
open Atoms.EqLogic (eqAt memAt carryEq)
open SetArithmetic (three)
variable {s r t z u v a b j : Fin n} {α : Fin 19 → Fin n}

namespace Union
open Atoms.EqLogic (active)

open Foundation (carryMem)
open Atoms.EqLogic (carryActive)
open private lower from Hub.CodeSiteBuildRows
variable {o : Fin n}

structure Denial (Γ : List (HF.Formula n)) (w : Site n) (r t a x u z : Fin n) (d : Nat) :
    Prop where
  data : Foundation.Data Γ w
  ord : Force.Preorder Γ w
  compress : Compress Γ w u z
  vr : Pf Γ (Force.valid w r) 512
  vt : Pf Γ (Force.valid w t) 512
  edge : Pf Γ (Force.edge w t r) d
  no : Pf Γ (notMem w r a z) 512
  eq : Pf Γ (eqAt w t x u) d

theorem Denial.map (h : Denial Γ w r t a x u z d) (i : Force.extend f Γ Δ) :
    Denial Δ (w.map f) (f r) (f t) (f a) (f x) (f u) (f z) d :=
  ⟨h.data.map i,h.ord.map i,Compress.map h.compress i, carryValid i h.vr, carryValid i h.vt,
    carryEdge i h.edge, carryNotMem i h.no, carryEq i h.eq⟩

theorem Denial.next (h : Denial Γ w r t a x u z d) (i : Force.extend f Γ Δ)
    (s : Fin m) (vs : Pf Δ (Force.valid (w.map f) s) 512)
    (st : Pf Δ (Force.edge (w.map f) s (f t)) 512) :
    Denial Δ (w.map f) (f r) s (f a) (f x) (f u) (f z) (max T d+5) := by
  let g := h.map i
  have a := Foundation.chain g.data (pad g.vr (by decide)) (pad g.vt (by decide))
    (pad vs (by decide)) st g.edge
  exact ⟨g.data,g.ord,g.compress,g.vr,vs,pad a (by unfold T;omega),g.no,
    pad (g.data.lowerEq g.vt vs st g.eq) (by unfold T;omega)⟩

private theorem Denial.last (h : Denial Γ w r t a x u z d)
    (first : Pf Γ (Atoms.EqLogic.active w t b u) (2^240)) (second : Pf Γ (Atoms.EqLogic.active w t c b) 512)
    (ac : Pf Γ (eqAt w t a c) 512) : Pf Γ .bot (max d Decide.H+800) := by
  let e := Force.addContext Γ (Atoms.EqLogic.active w t b u)
  have v := h.compress e t b c (carryValid e h.vt) (get List.mem_cons_self)
    (carryActive e second)
  have l := v.inlineProof first
  have yes := assignChild h.data h.vt (pad l (by decide)) ac
  exact pad (denyMem h.vt h.edge h.no yes) (by unfold Decide.H;omega)

private theorem Denial.second (h : Denial Γ w r t a x u z d)
    (first : Pf Γ (Atoms.EqLogic.active w t b u) 512)
    (ab : Pf Γ (memAt w t a b) (2^245)) : Pf Γ .bot (max d Decide.H+1100) := by
  have self := Force.self h.data.order (pad h.vt (by decide))
  refine pad (Foundation.witness (k:=max (max T d+5) Decide.H+800) ab (pad h.vt (by decide))
    self ?_) (by unfold Decide.H T;omega)
  intro m Δ f i s c vs st second ac
  let j := h.next i s vs st
  have v := Force.active_down (x:=f b) (y:=f u) j.ord (carryValid i h.vt)
    vs (pad st (by decide)) (carryActive i first)
  exact j.last (b:=f b) v second ac

theorem Denial.contradiction (h : Denial Γ w r t a x u z d)
    (vx : Pf Γ (memAt w t v x) (2^245)) (av : Pf Γ (memAt w t a v) 512) :
    Pf Γ .bot (max d Decide.H+1500) := by
  have vu := Decide.transport h.data h.vt (ap (h.data.here.refl t v) h.vt) h.eq vx
  have self := Force.self h.data.order (pad h.vt (by decide))
  refine pad (Foundation.witness (k:=max (max T d+5) Decide.H+1100) vu (pad h.vt (by decide))
    self ?_) (by unfold Decide.H T;omega)
  intro m Δ f i s b vs st first vb
  let j := h.next i s vs st
  have g := lower j.data (carryValid i h.vt) vs st (carryMem i av)
  have l := Decide.transport j.data vs (ap (j.data.here.refl s (f a)) vs) vb g
  exact j.second first (pad l (by decide))

end Union

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteRankUnionReverseEntry

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteRankUnionPreorder
section



/-! # The preorder of the terminal site

Transport the original setup's preorder along the same three context maps
used for the forcing laws. This retains the tighter bounds on reflexivity
and transitivity needed to lower active entries.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Union
open Q5Bounds.Q5.Lower
open LaverWA0
open CodeInduction
open Measure.Pinned (targetSite)
open Prepared.Bearing.HeadSite (expanded localExtension)

theorem preorderAt {n : Nat} {Γ : List (HF.Formula n)} {α : Fin 19 → Fin n}
    {Ω : List (HF.Formula 1)} (e : Force.extend α (expanded (target (site Ω))) Γ) :
    Force.Preorder Γ (targetSite α) := by
  let Ξ := full (Joint.augment (baseList (site Ω)))
  have data := setupSite (collectionInputs (Operation.base Ξ))
  have i := Select.localExtension (target (site Ω)) Prepared.Bearing.HeadSite.R
  exact ((data.order.map i).map (localExtension _)).map e

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Union
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteRankUnionPreorder

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteRankPowerSpec
section




/-! # A local criterion for a power name

One and the same name z must work for all ambient names Y in all
extensions. The first clause checks the two activations at a common
condition. The second asks only for a dense representative of Y. -/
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

open Force (tr valid edge carryValid carryEdge carryTr N)
open Atoms.EqLogic (eqAt memAt active carryEq)
open Foundation (carryMem)
open private Line.powersF from Hub.ClassCost
open private basis lower from Hub.CodeSiteBuildRows
open private atomicAt targetMap from Hub.CodeSiteBuildRows
namespace Power
variable {b : Fin n}

def query : HF.Formula 2 := Superhuge.subset 0 1

def Dense (Γ : List (HF.Formula n)) (w : Site n) (u z : Fin n) : Prop :=
  ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ t y, Pf Δ (Force.valid (w.map f) t) 512 → Pf Δ (named (w.map f) y) 512 →
    InclusionTest Δ (w.map f) t y (f u) →
    (∀ {k} {Ξ : List (HF.Formula k)} {g : Fin m → Fin k}, Force.extend g Δ Ξ →
      ∀ q b, Pf Ξ (Force.valid (w.map (g ∘ f)) q) 512 →
        Pf Ξ (edge (w.map (g ∘ f)) q (g t)) (2^245) →
        Pf Ξ (Atoms.EqLogic.active (w.map (g ∘ f)) q b (g (f z))) (2^246) →
        Pf Ξ (eqAt (w.map (g ∘ f)) q (g y) b) (2^248) →
        Pf Ξ .bot (2^248+1024)) → Pf Δ .bot (2^249+2^248)

structure Rows (Γ : List (HF.Formula n)) (w : Site n) (u z : Fin n) : Prop where
  cover : Union.Compress Γ w z u
  recode : Dense Γ w u z

theorem Rows.map (r : Rows Γ w u z) (i : Force.extend f Γ Δ) :
    Rows Δ (w.map f) (f u) (f z) :=
  ⟨Union.Compress.map r.cover i,fun j => r.recode (comp i j)⟩

def Produce (Ω : List (HF.Formula 1)) : Prop :=
  ∀ {n} {Γ : List (HF.Formula n)} {α : Fin 19 → Fin n},
    Force.extend α (expanded (target (site Ω))) Γ →
    ∀ {U W M}, Universe Γ α U W M → ∀ u,
    Inside Γ (targetSite α) (α 12) u (57+2^120) →
    (∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ → ∀ z,
      Inside Δ (targetSite (f ∘ α)) (f (α 12)) z (2^243) →
      Rows Δ (targetSite (f ∘ α)) (f u) z → Pf Δ .bot (2^250)) →
    Pf Γ .bot (2^250+2^249)

attribute [local irreducible] eqAt

/-- The implication for an arbitrary ambient member, deduced from
    the literal cover by opening the two memberships successively. -/
private theorem covered (A : Foundation.Data Γ w) (O : Force.Preorder Γ w)
    (rows : Rows Γ w u z) (vp : Pf Γ (Force.valid w p) 512)
    (yz : Pf Γ (memAt w p y z) 512) (ay : Pf Γ (memAt w p a y) 512) :
    Pf Γ (memAt w p a u) (2^247+16) := by
  refine Decide.regular (σ:=two a u) (d:=2^247) A vp (.mem 0 1) (by decide) ?_
  intro m Δ f i r vr rp no
  rw [SetArithmetic.two_map] at no
  have D := A.map i
  let link := Force.self D.order (pad vr (by decide))
  have j : Union.Denial Δ (w.map f) r r (f a) (f z) (f z) (f u) (2^245) :=
    ⟨D,O.map i,(rows.map i).cover,vr,vr,pad link (by decide),no,
      pad (ap (D.here.refl r (f z)) vr) (by decide)⟩
  have h := lower D (carryValid i vp) vr rp (carryMem i yz)
  let P := memAt (w.map f) r (f a) (f y)
  have k := Force.addContext Δ P
  have m := (j.map k).contradiction (v:=f y)
    (pad (carryMem k h) (by decide)) (get List.mem_cons_self)
  have g := lower D (carryValid i vp) vr rp (carryMem i ay)
  exact pad (m.inlineProof g) (by decide)

theorem forward (A : Foundation.Data Γ w) (O : Force.Preorder Γ w)
    (rows : Rows Γ w u z) (vp : Pf Γ (Force.valid w p) 512)
    (ux : Pf Γ (eqAt w p u x) (2^245)) (yz : Pf Γ (memAt w p y z) 512) :
    Pf Γ (tr w p (two y x) query) (2^248) := by
  unfold query Superhuge.subset
  refine pad (Decide.forallI (d:=2^247+2^246+10) (by decide) ?_) (by decide)
  intro m Δ f i a _
  refine Decide.belowI (d:=2^247+2^246) (by decide) ?_
  intro k Ξ g j t vt tp ay
  rw [atomicAt] at ay ⊢
  have l := comp i j
  have B := A.map l
  have b := B.lowerEq (carryValid l vp) vt tp (carryEq l ux)
  have yz' := lower B (carryValid l vp) vt tp (carryMem l yz)
  let P := memAt (w.map (g ∘ f)) t (g (f y)) (g (f z))
  have h := Force.addContext Ξ P
  have c := covered (a:=g a) (y:=g (f y)) (B.map h) ((O.map l).map h)
    ((rows.map l).map h) (carryValid h vt) (get List.mem_cons_self) (carryMem h ay)
  exact pad (Decide.transport B vt (ap (B.here.refl t (g a)) vt) b (c.inlineProof yz'))
    (by decide)

private theorem useSubset (h : Pf Γ (tr w p (two y x) query) 512)
    (vt : Pf Γ (Force.valid w t) 512) (tp : Pf Γ (edge w t p) (2^245))
    (live : Pf Γ (named w a) Decide.H) (l : Pf Γ (memAt w t a y) Decide.H) :
    Pf Γ (memAt w t a x) (Decide.H+8) := by
  unfold query Superhuge.subset at h
  have use := Force.allE (by decide) h live
  exact Force.mp (e:=Decide.H) (by decide) use (pad vt (by decide)) (pad tp (by decide)) l

private theorem asTest (A : Foundation.Data Γ w)
    (vp : Pf Γ (Force.valid w p) 512) (vt : Pf Γ (Force.valid w t) 512)
    (tp : Pf Γ (edge w t p) 512)
    (xu : Pf Γ (eqAt w p x u) (2^245)) (h : Pf Γ (tr w p (two y x) query) 512) :
    InclusionTest Γ w t y u := by
  intro m Δ f i r a vr rt na ay
  have D := A.map i
  have rp : Pf Δ (edge (w.map f) r (f p)) (2^245) :=
    pad (Foundation.chain D (pad (carryValid i vp) (by decide))
      (pad (carryValid i vt) (by decide)) (pad vr (by decide)) rt (carryEdge i tp)) (by decide)
  have eq := D.lowerEq (carryValid i vp) vr rp (carryEq i xu)
  have k := carryTr i h
  rw [SetArithmetic.two_map] at k
  exact pad (Decide.transport D vr (ap (D.here.refl r a) vr) eq (useSubset k vr rp na ay)) (by decide)

private theorem regularMember (A : Foundation.Data Γ w) (v : Pf Γ (Force.valid w p) 512)
    (step : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
       ∀ r, Pf Δ (Force.valid (w.map f) r) 512 → Pf Δ (edge (w.map f) r (f p)) 512 →
        Pf Δ (notMem (w.map f) r (f y) (f z)) 512 → Pf Δ .bot d) :
    Pf Γ (memAt w p y z) (max d T+16) := by
  refine Decide.regular (σ:=two y z) (d:=d) A v (.mem 0 1) (by decide) ?_
  intro m Δ f i r vr rp no
  rw [SetArithmetic.two_map] at no
  exact step i r vr rp no

attribute [local irreducible] tr memAt Atoms.EqLogic.active
set_option maxHeartbeats 45000 in
theorem backward (A : Foundation.Data Γ w) (rows : Rows Γ w u z)
    (vp : Pf Γ (Force.valid w p) 512) (live : Pf Γ (named w y) 512)
    (xu : Pf Γ (eqAt w p x u) (2^245)) (h : Pf Γ (tr w p (two y x) query) 512) :
    Pf Γ (memAt w p y z) (2^249+2^248+16) := by
  refine regularMember (d:=2^249+2^248) A vp ?_
  intro m Δ f i r vr rp no
  have k := carryTr i h
  rw [SetArithmetic.two_map] at k
  have l : InclusionTest Δ (w.map f) r (f y) (f u) := asTest (A.map i) (carryValid i vp) vr rp (carryEq i xu) k
  have ny : Pf Δ (named (w.map f) (f y)) 512 := carry i live
  refine Rows.recode rows i r (f y) vr ny l ?_
  intro a Ξ g j q b vq qr active eq
  have yes := assignChild (x:=g (f y)) (y:=b) (z:=g (f z)) (w:=w.map (g ∘ f)) (p:=q) (d:=2^248) (A.map (comp i j)) vq active eq
  exact pad (denyMem vq qr (carryNotMem j no) yes) (by decide)

end Power
end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteRankPowerSpec
