import Hub.CodeSitePowerCommonRows
import Hub.ForcingJointCut
import Hub.CodeSiteRankUnionProjectionRow
import Hub.CodeDecoderExchange

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSitePowerCommonRead
section


/-! An active quotient row recovers its ground datum and the actual
label under which the filter tested it. -/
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
open Source.Forcing.Realize (goodHead dcOrder allForceDC)
open GraphKit.Orders (carrierF edgeF coordinateF regularF)
open Prepared.Bearing.HeadSite (orderBody atCoordinate)
open private Order.Given Order.Given.mk Order.Given.pf Order.Given.size Order.Given.left
  Order.Given.right Order.Given.split Order.space from Hub.CodeEquationForward
variable {C R κ : Fin n}
open Order.Compose (renReg ordOfReg)
open GraphKit.Orders (cutF relationF)
open Prepared.Bearing.HeadSite.PinBuild (readCarrier diagonalCut)
open Force (checkAt)
open HeadForcing (Checks withCheck)
open Hierarchy.FirstHead
open Greatest.Permutation.Mixed (carryLaw)
variable {N X D : Fin n}
open HeadForcing.Dependent (Run atHead)
open HeadForcing.Dependent.Transition (params)
open HeadForcing.Dependent.Transition.Short (CheckedMoves)
open BoundedName (Table)
open Q5Bounds.Theory (ordinalFormula)
local notation "transition" => HeadForcing.Dependent.Transition.test
variable {B T : Fin n}
namespace QuotientRows
variable {L J E : Fin n} {Q : HF.Formula n}
open HeadForcing.Normal (Space Bounds withBounds withSpace)
variable {A : Args n} {k : Kind} {I : Fin n}

open private Union.single from Hub.CodeSiteRankPowerEntry

private theorem read (row : Hit Γ ((test k).atRow A.slots r) 51)
    (sz : price Q+64 ≤ K)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ E c p z, Pf Δ (op E c (f r)) 24 → Pf Δ (doubleton p p c) 24 →
      Pf Δ (.mem p (f A.C)) 48 → Pf Δ (checkAt E z) 72 →
      Pf Δ (payload k (A.map f) p z) 72 →
      Pf Δ (rename f Q) d) : Pf Γ Q (d+480) := by
  rw [eval] at row
  unfold clause at row
  refine pad (Union.single (d:=d+360) row sz ?_) (by omega)
  intro _ i h₁ s₁
  refine pad (Union.single (d:=d+288) h₁ s₁ ?_) (by omega)
  intro _ j h₂ s₂
  refine pad (Union.single (d:=d+216) h₂ s₂ ?_) (by omega)
  intro _ l h₃ s₃
  refine pad (Union.single (d:=d+144) h₃ s₃ ?_) (by omega)
  intro Ξ u h _
  unfold fields at h
  have split {P S Z : HF.Formula (n+4)} (a : Hit Ξ (andF P (andF S Z)) 0)
      (body : ∀ {Λ : List (HF.Formula (n+4))}, Force.extend id Ξ Λ →
        Pf Λ P 24 → Pf Λ S 24 → Hit Λ Z 24 → Pf Λ (rename
          (Fin.succ ∘ Fin.succ ∘ Fin.succ ∘ Fin.succ) Q) d) :
      Pf Ξ (rename (Fin.succ ∘ Fin.succ ∘ Fin.succ ∘ Fin.succ) Q)
        (d+144) := by
    let Λ := andF S Z :: Ξ
    have m : Force.extend id Ξ Λ := Atoms.EqLogic.keep (fun _ h => .tail _ h)
    have s : Hit Λ (andF S Z) 0 := ⟨get List.mem_cons_self,a.right.size⟩
    exact pad ((body m (Order.extra _ a.left.pf) s.left.pf s.right).inlineProof a.right.pf)
      (by omega)
  rw [Line.rename_comp,Line.rename_comp,Line.rename_comp]
  refine split h ?_
  intro Λ g o tag rest
  have ext := comp i (comp j (comp l (comp u g)))
  exact go ext 3 2 1 0 o tag rest.left.pf rest.right.left.pf rest.right.right.pf

private theorem moveCheck (e : Order.EqEnv Γ)
    (same : Pf Γ (.eq E x) 600) (c : Pf Γ (checkAt E z) 72) :
    Pf Γ (checkAt x z) 2000 := by
  let s : Fin 2 → Fin n := two E z
  let t : Fin 2 → Fin n := two x z
  have b : ∀ j, Pf Γ (.eq (s j) (t j)) 600 := Fin.cases same
    (Fin.cases (pad (e.refl z) (by decide)) (fun j => j.elim0))
  have size := CheckSeparation.checkHeight (0 : Fin 2) 1
  have h := e.substitute (checkAt 0 1) (size.le.trans (by decide)) s t b
  rw [renCheck,renCheck,size] at h
  exact pad (ap h c) (by decide)

theorem decode (h : Table Γ (test k) A.slots J U)
    (env : Order.EqEnv Γ) (act : Pf Γ (Atoms.EqLogic.active A.head q x U) e)
    (sz : depth Q ≤ 430)
    (body : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ p z, Pf Δ (.mem p (f A.C)) 48 → Pf Δ (edge (A.head.map f) (f q) p) 4096 →
      Pf Δ (checkAt (f x) z) 2000 → Pf Δ (payload k (A.map f) p z) 72 →
      Pf Δ (rename f Q) d) :
    Pf Γ Q (max (max e 24) d + 600) := by
  refine pad (h.readAt (d:=d+480) act sz ?_) (by omega)
  intro m Δ f i tag r o mark _ row
  rw [slotsMap] at row
  have room := Order.room ((depth_rename f Q).le.trans sz)
  refine read (d:=d) row room ?_
  intro l Ξ g j E c p z ord label v ck law
  have u := comp i j
  obtain ⟨l,r'⟩ := Union.Read.matchRow (env.map u) ord (carry j o)
  have down := Union.Read.below (w:=A.head.map (g ∘ f)) (t:=g (f q)) (env.map u)
    (carry j mark) label r'
  rw [Line.rename_comp]
  exact body u p z v down (moveCheck (env.map u) l ck) law

end QuotientRows

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Power.Recode.Common
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSitePowerCommonRead

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSitePowerCommonLinks
section




/-! Publication in the three tables, including the actual distinguished
starting point and the index picked in a good prefix. -/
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
open Source.Forcing.Realize (goodHead dcOrder allForceDC)
open GraphKit.Orders (carrierF edgeF coordinateF regularF)
open Prepared.Bearing.HeadSite (orderBody atCoordinate)
open private Order.Given Order.Given.mk Order.Given.pf Order.Given.size Order.Given.left
  Order.Given.right Order.Given.split Order.space from Hub.CodeEquationForward
variable {C R κ : Fin n}
open Order.Compose (renReg ordOfReg)
open GraphKit.Orders (cutF relationF)
open Prepared.Bearing.HeadSite.PinBuild (readCarrier diagonalCut)
open Force (checkAt)
open HeadForcing (Checks withCheck)
open Hierarchy.FirstHead
open Greatest.Permutation.Mixed (carryLaw)
variable {N X D : Fin n}
open HeadForcing.Dependent (Run atHead)
open HeadForcing.Dependent.Transition (params)
open HeadForcing.Dependent.Transition.Short (CheckedMoves)
open BoundedName (Table)
open Q5Bounds.Theory (ordinalFormula)
local notation "transition" => HeadForcing.Dependent.Transition.test
variable {B T : Fin n}
namespace QuotientRows
variable {L J E : Fin n} {Q : HF.Formula n}
open HeadForcing.Normal (Space Bounds withBounds withSpace)
variable {A : Args n} {k : Kind} {I : Fin n}
open GraphCollect.Assemble.Gap.Early.Index.DC.First
open HeadForcing.Dependent (Link)
open HeadForcing.Dependent.Transition (link)
open HeadForcing.Dependent.Transition.Short (Admits Arc)
open HeadForcing.Dependent.Transition.Short.Inject (checkPairTight)
open Atoms.Equation (openOne)
attribute [local irreducible] Q5Bounds.Choice.SetForcing.Atomic.translate checkAt

abbrev cost := 2^247+2^246+2^245+60000

theorem Names.active (h : Names Γ A X U B T) (paid : Receipt Γ)
    (O : Force.Preorder Γ A.head) (D : Foundation.Data Γ A.head)
    (space : Pf Γ (checkAt X A.w.carrier) 0) (vp : Pf Γ (Force.valid A.head p) 512)
    (hx : Pf Γ (Force.valid A.w x) 512) (cx : Pf Γ (checkAt c x) 0)
    (ok : Admits Γ A.head A.θ p x (2^246)) :
    Pf Γ (memAt A.head p c U) cost := by
  obtain ⟨J,sp,tab⟩ := h.domain
  exact pad (write tab sp paid O D vp space (pad hx (by decide)) cx
    (activePayload (A:=A) hx ok)) (by decide)

theorem Names.start (h : Names Γ A X U B T) (paid : Receipt Γ)
    (O : Force.Preorder Γ A.head) (D : Foundation.Data Γ A.head)
    (vp : Pf Γ (Force.valid A.head p) 512)
    (ca : Pf Γ (checkAt a i) 512) (cb : Pf Γ (checkAt b x) 512)
    (arc : Arc Γ A.head A.w A.w.carrier A.θ p i x (2^246)) :
    Pf Γ (Link A.head p B a b) cost := by
  refine pad (h.below.publish (d:=max (2^246) 512+180) paid O D vp arc.left arc.right ca cb ?_)
    (by decide)
  intro m Δ f j z o
  exact arcPayload (A:=A.map f) (arc.map j) o

theorem Names.decideAt (h : Names Γ A X U B T) (paid : Receipt Γ)
    (O : Force.Preorder Γ A.head) (D : Foundation.Data Γ A.head)
    (vp : Pf Γ (Force.valid A.head p) 512)
    (hi : Pf Γ (.mem i A.σ) 24) (hx : Pf Γ (Force.valid A.w x) 512)
    (ca : Pf Γ (checkAt a i) 512) (cb : Pf Γ (checkAt b x) 512)
    (ok : Pf Γ (ready A.w A.u A.σ A.y i x) 10) :
    Pf Γ (Link A.head p T a b) cost := by
  refine pad (h.decisions.publish (d:=608) paid O D vp (pad hi (by decide)) hx ca cb ?_)
    (by decide)
  intro m Δ f j z o
  have r := carry j ok
  rw [readyMap] at r
  exact decisionPayload (A:=A.map f) (carry j hi) (carryValid j hx) r o

/-- This also supplies the older, unoptimized posting contract. -/
theorem Names.post (h : Names Γ A X U B T) (paid : Receipt Γ)
    (O : Force.Preorder Γ A.head) :
    HeadForcing.Dependent.Transition.Short.Write Γ A.head A.w A.w.carrier A.θ B := by
  intro m Δ f j p x y vp arc l Θ g k z c o ck
  have jk := comp j k
  have code := arcPayload (A:=A.map (g ∘ f)) (arc.map k) o
  exact pad ((h.map jk).below.activeCode (paid.map jk) (O.map jk)
    (carryValid k vp) (carry k arc.left) (carry k arc.right) o ck code) (by decide)

end QuotientRows

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Power.Recode.Common
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSitePowerCommonLinks

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSitePowerCommonProject
section



/-! The cut of a full refinement lies below the cut of its parent
in the order chosen with the DC instance. -/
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

theorem Region.projectEdge (Z : Region Γ w θ H b M) (S : Slice Γ θ β σ C R κ)
    (vy : Pf Γ (Force.valid w y) 512) (vv : Pf Γ (.mem v C) 512)
    (cx : Pf Γ (cutF x θ q) 512) (cy : Pf Γ (cutF y θ v) 512)
    (xy : Pf Γ (edge w x y) (2^239)) :
    Pf Γ (entry R q v) (2^240) := by
  let L := Force.valid w y
  let A := Order.describes carrierF w.carrier b
  let J := HF.Formula.mem θ b
  let Y := cutF y θ v
  let X := cutF x θ q
  let E := relationF b x y
  let P := Order.describes edgeF R θ
  have j := Force.addContext Γ (edge w x y)
  have k : Pf Γ E (2^239+5318) :=
    (LowTag.Cut.readEdge (w:=w) (Z.env.ground.equality.map j) (Z.table.map j)
      (q:=x) (s:=y) (get List.mem_cons_self)).inlineProof xy
  let Δ := E :: X :: Y :: J :: A :: L :: Γ
  have i : Force.extend id Γ Δ := Atoms.EqLogic.keep fun _ h =>
    .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ h)))))
  have a := Z.map i
  have raw := rawOfMember (Γ:=Δ) (B:=w.carrier) (s:=b) (p:=y)
    (get (.tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self)))))
    (get (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self))))))
  have ab := cutOrder (t:=θ) (s:=b) (x:=x) (y:=y) (a:=q) (b:=v)
    a.env.ground (pad a.lo.reg (by decide)) (pad a.hi.reg (by decide))
    (get (.tail _ (.tail _ (.tail _ List.mem_cons_self)))) (get List.mem_cons_self)
    raw (get (.tail _ List.mem_cons_self)) (get (.tail _ (.tail _ List.mem_cons_self)))
  have e := ab.inlineProof (Order.extra X (Order.extra Y (Order.extra J (Order.extra A (Order.extra L k)))))
  have l := e.inlineProof (Order.extra Y (Order.extra J (Order.extra A (Order.extra L cx))))
  have s := l.inlineProof (Order.extra J (Order.extra A (Order.extra L cy)))
  have r := ((s.inlineProof (Order.extra A (Order.extra L Z.lt))).inlineProof (Order.extra L Z.table.carrier)).inlineProof vy
  have diag := ap (readCarrier (B:=C) (s:=θ) (pad S.choice.carrier (by decide)) v).1 vv
  have write := Order.Compose.Joint.Ordinals.writeAt (D:=R) (s:=θ)
    (d:=2^239+2^158) (get (u:=P) List.mem_cons_self) (.tail P Z.pair)
    (pad (Order.extra P r) (by decide)) (pad (Order.extra P diag) (by decide))
  exact pad (write.inlineProof S.choice.edges) (by decide)

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Power.Recode.Common
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSitePowerCommonProject

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSitePowerCommonNext
section



/-! A ground refinement below the mixed lower bound is a legal next step.
Its ground code supplies both comparisons and the requested decision.
No transitivity principle for arbitrary forced comparison names is needed. -/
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

private theorem groundedArc (h : Query Ω Γ α θ H u β M t y σ C R κ p X D)
    (vy : Pf Γ (Force.valid (targetSite α) x) 512) (vq : Pf Γ (.mem q C) 512)
    (cy : Pf Γ (cutF x θ q) 512) (qp : Pf Γ (entry R q p) (2^240))
    (below : Pf Γ (edge (targetSite α) x t) (2^245)) :
    Arc Γ ⟨C,R,α 16⟩ (targetSite α) (targetSite α).carrier θ q x t (2^246) := by
  refine ⟨vy,h.live,⟨q,cy,vq,pad (ap (h.order.refl q) vq) (by decide)⟩,
    ⟨p,pad h.start.cut.desc.pf (by decide),h.start.low,pad qp (by decide)⟩,?_⟩
  intro m Δ f j r vr ry _
  exact pad (chainJoin ((Union.preorderAt h.scope).map j)
    (carryValid j h.live) (carryValid j vy) vr ry (carryEdge j below)) (by decide)

theorem Query.next (h : Query Ω Γ α θ H u β M t y σ C R κ p X D)
    (names : Names Γ ⟨C,R,θ,targetSite α,u,σ,y⟩ X U B T)
    (hi : Pf Γ (.mem i σ) 24) (ca : Pf Γ (checkAt a i) 24)
    (vq : Pf Γ (.mem q C) 512) (qp : Pf Γ (entry R q p) (2^240))
    (vx : Pf Γ (Force.valid (targetSite α) x) 512) (cx : Pf Γ (cutF x θ q) 512)
    (xt : Pf Γ (edge (targetSite α) x t) (2^245))
    (hit : Pf Γ (ready (targetSite α) u σ y i x) 10)
    (ck : Pf Γ (checkAt Y x) 0)
    (past : Earlier Γ ⟨C,R,α 16⟩ q a s B Y QuotientRows.cost) :
    Pf Γ (memAt ⟨C,R,α 16⟩ q Y X) moveBudget ∧
    Pf Γ (StepAt ⟨C,R,α 16⟩ q a s Y U B T D) moveBudget := by
  have m := HeadForcing.putCheck (w:=⟨C,R,α 16⟩) (p:=q) h.zone.env.ground.equality
    h.zone.pair h.paid.zero h.paid.basis.unique h.start.space vx ck
  have down := groundedArc h vx vq cx qp xt
  have act := names.active h.paid h.order h.data h.start.space vq vx ck down.first
  have l := names.start h.paid h.order h.data vq
    (pad ck (by decide)) (pad h.start.point (by decide)) down
  have r := names.decideAt h.paid h.order h.data vq hi vx (pad ca (by decide))
    (pad ck (by decide)) hit
  exact ⟨pad (Decide.childMember h.data vq m) (by decide),
    pad (HeadForcing.Dependent.Transition.Short.issue (s:=s) (i:=a) (B:=B) (y:=Y)
      h.data h.order vq act l r past)
      (by decide)⟩

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Power.Recode.Common
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSitePowerCommonNext

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSitePowerCommonAdvance
section



/-! The remaining short-history obligation is closure under a mixed
condition. Once it is supplied, choose a deciding full refinement, restrict
that very refinement to the actual head, and issue all tags there. -/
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

structure Lower (Γ : List (HF.Formula n)) (w W : Site n) (θ v a s t B z : Fin n) : Prop where
  valid : Pf Γ (Force.valid W z) 512
  project : Pf Γ (cutF z θ v) 512
  first : Pf Γ (edge W z t) (2^244)
  past : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ q x Y, Pf Δ (Force.valid (w.map f) q) 512 →
    Pf Δ (edge (w.map f) q (f v)) 512 →
    Pf Δ (Force.valid (W.map f) x) 512 → Pf Δ (cutF x (f θ) q) 512 →
    Pf Δ (edge (W.map f) x (f z)) (2^239) → Pf Δ (checkAt Y x) 0 →
    Earlier Δ (w.map f) q (f a) (f s) (f B) Y QuotientRows.cost

theorem Query.advance (h : Query Ω Γ α θ H u β M t y σ C R κ p X D)
    (names : Names Γ ⟨C,R,θ,targetSite α,u,σ,y⟩ X U B T)
    (hi : Pf Γ (.mem i σ) 24) (ca : Pf Γ (checkAt a i) 24)
    (vv : Pf Γ (.mem v C) 512) (pv : Pf Γ (entry R v p) (2^239+18))
    (low : Lower Γ ⟨C,R,α 16⟩ (targetSite α) θ v a s t B z)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ q Y, Pf Δ (.mem q (f C)) 512 → Pf Δ (entry (f R) q (f v)) 512 →
        Pf Δ (memAt ⟨f C,f R,f (α 16)⟩ q Y (f X)) moveBudget →
        Pf Δ (StepAt ⟨f C,f R,f (α 16)⟩ q (f a) (f s) Y
          (f U) (f B) (f T) (f D)) moveBudget → Pf Δ .bot e) :
    Pf Γ .bot (e+2^241) := by
  refine pad (h.dense (d:=e+2^240+2^109) (Force.sameContext Γ) low.valid σ i
    ?_) (by omega)
  intro m Δ f j x vx xz hit
  have a₁ := h.map j
  refine withStart (d:=e+2^240) a₁.zone a₁.slice a₁.low a₁.paid.checks vx ?_
  intro l Θ g k q X' Y start
  have jk := comp j k
  have b := h.map jk
  have live := carryValid k vx
  have parent := carryValid jk low.valid
  have vv' := carry jk vv
  have cut := carry jk low.project
  rw [Order.Compose.renCut] at cut
  have cq := pad start.cut.desc.pf (by decide : 24 ≤ 512)
  have xz' := carryEdge k xz
  have down := b.zone.projectEdge b.slice parent vv' cq cut xz'
  let Z := entry (g (f R)) q (g (f v))
  have k' := Force.addContext Θ Z
  have all := comp jk k'
  have c₁ := h.map all
  have vq : Pf (Z :: Θ) (.mem q (g (f C))) 512 := Order.extra Z start.low
  have qv : Pf (Z :: Θ) Z 512 := get List.mem_cons_self
  have xp := chainJoin c₁.order c₁.start.low (carry all vv) vq qv (carry all pv)
  have x₁ := Order.extra Z live
  have xt := chainJoin (Union.preorderAt c₁.scope) c₁.live (carryValid all low.valid)
    x₁ (Order.extra Z xz') (carryEdge all low.first)
  have got := carry (comp k k') hit
  rw [readyMap] at got
  have ck := Order.extra Z start.point
  have history : Earlier (Z :: Θ) ⟨g (f C),g (f R),g (f (α 16))⟩ q (g (f a))
      (g (f s)) (g (f B)) Y QuotientRows.cost :=
    low.past all q (g x) Y vq qv x₁ (Order.extra Z cq)
    (Order.extra Z xz') ck
  obtain ⟨base,step⟩ := c₁.next (s:=g (f s)) (names.map all) (carry all hi)
    (carryCheck all ca) vq (pad xp (by decide)) x₁ (Order.extra Z cq)
    (pad xt (by decide)) got ck history
  exact pad ((go all q Y vq qv base step).inlineProof down) (by omega)

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Power.Recode.Common
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSitePowerCommonAdvance

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSitePowerCommonClosure
section


/-! Only two history lengths remain. In the short case the mixed
condition protects the earlier entries. In the full case a history
already supplied by DC is consumed at its actual transition table. -/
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

def ShortClosure (Ω : List (HF.Formula 1)) : Prop :=
  ∀ {n} {Γ : List (HF.Formula n)} {α : Fin 19 → Fin n}
    {θ H u β M t y σ C R κ p X D U B T},
    Query Ω Γ α θ H u β M t y σ C R κ p X D →
    Names Γ ⟨C,R,θ,targetSite α,u,σ,y⟩ X U B T →
    ∀ i a s v, Pf Γ (.mem i σ) 24 → Pf Γ (checkAt a i) 24 →
      Pf Γ (.mem v C) 512 → Pf Γ (entry R v p) (2^239+18) →
      Pf Γ (History ⟨C,R,α 16⟩ v a X s) (2^247) →
      Pf Γ (GoodAt ⟨C,R,α 16⟩ v a s U B T D) (2^247) →
    ∀ {e : Nat}, (∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m},
      Force.extend f Γ Δ → ∀ z,
        Lower Δ ⟨f C,f R,f (α 16)⟩ (targetSite (f ∘ α)) (f θ) (f v)
          (f a) (f s) (f t) (f B) z → Pf Δ .bot e) →
      Pf Γ .bot (max moveBudget e + 2^244)

def FullClosure (Ω : List (HF.Formula 1)) : Prop :=
  ∀ {n} {Γ : List (HF.Formula n)} {α : Fin 19 → Fin n}
    {θ H u β M t y σ C R κ p X D U B T},
    Query Ω Γ α θ H u β M t y σ C R κ p X D →
    Names Γ ⟨C,R,θ,targetSite α,u,σ,y⟩ X U B T →
    Close Γ α C R p κ σ X D U B T u H t y

theorem byClosure (short : ShortClosure Ω) (full : FullClosure Ω) : ByRows Ω := by
  intro n Γ α θ H u β M t y σ C R κ p X D U B T h names
  refine ⟨?_,full h names⟩
  intro m Δ f j i a s v hi ca vv vp hist ok e go
  have hj := h.map j
  have nj := names.map j
  refine pad (short (e:=e+2^241) hj nj i a s v hi ca vv vp hist ok ?_) (by omega)
  intro l Θ g k z lower
  have jk := comp j k
  refine (h.map jk).advance (e:=e) (s:=g s) (names.map jk)
    (carry k hi) (carryCheck k ca) (carryValid k vv) (carryEdge k vp) lower ?_
  intro o Λ c r q Y vq qv base step
  exact go (comp k r) q Y vq qv base step

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Power.Recode.Common
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSitePowerCommonClosure

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSitePowerShortBase
section


/-! The common lower bound works also at the full length. Each index has
a dense set of heads witnessing the corresponding decision. -/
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

def DensePast (Γ : List (HF.Formula n)) (w W : Site n) (u σ y i z v : Fin n) : Prop :=
  ∀ {m d} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ h j, Pf Δ (.mem j (f i)) 48 → Pf Δ (Force.valid (w.map f) h) 512 →
      Pf Δ (edge (w.map f) h (f v)) 512 →
    (∀ {k} {Ξ : List (HF.Formula k)} {g : Fin m → Fin k}, Force.extend g Δ Ξ →
      ∀ a s, Pf Ξ (Force.valid (w.map (g ∘ f)) a) 512 →
      Pf Ξ (edge (w.map (g ∘ f)) a (g h)) 512 → Pf Ξ (Force.valid (W.map (g ∘ f)) s) 512 →
      Pf Ξ (ready (W.map (g ∘ f)) (g (f u)) (g (f σ)) (g (f y)) (g j) s) 512 →
      Pf Ξ (covers (W.map (g ∘ f)) (g (f z)) a s) 512 → Pf Ξ .bot d) →
    Pf Δ .bot (max d moveBudget + 2^243)

def HistoryClosure (Ω : List (HF.Formula 1)) : Prop :=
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
        Lower Δ ⟨f C,f R,f (α 16)⟩ (targetSite (f ∘ α)) (f θ) (f v)
          (f a) (f s) (f t) (f B) z →
        DensePast Δ ⟨f C,f R,f (α 16)⟩ (targetSite (f ∘ α)) (f u) (f σ) (f y)
          (f i) z (f v) → Pf Δ .bot e) →
      Pf Γ .bot (max moveBudget e + 2^244)

theorem HistoryClosure.short (k : HistoryClosure Ω) : ShortClosure Ω := by
  intro n Γ α θ H u β M t y σ C R κ p X D U B T h names i a s v hi ca vv vp hist ok e go
  exact k h names i a s v (.inl hi) ca vv vp hist ok
    (fun j z low _ => go j z low)

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Power.Recode.Common
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSitePowerShortBase

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSitePowerRunRule
section


/-! # Induction on checked indices of a run

Fix the condition and the solution of dependent choice. Induct on a ground
index below the ordinal. The assertion says that at every check of this
index the solution forces every entry to satisfy the step test. The forced
implication quantifies over all refinements, so the induction hypothesis
continues to apply after deciding an entry.

To prove the assertion, read the restriction supplied by dependent choice.
Each earlier index can be refined to a check of a ground predecessor. Its
induction hypothesis gives the step for the whole solution, hence for the
restriction by inclusion of earlier entries. Thus the prefix test holds and
the transition must satisfy its positive clause. To transfer that step to
the whole solution, use totality of the restriction and functionality of the
solution to identify their entries at every predecessor. The same refinement
to ground representatives now gives the prefix test at the full length. -/

set_option pp.maxSteps 1500
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Power.Recode.Common
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_ex depth_rename)
open Force (Pf K Site get ap pad carry comp edge carryEdge carryValid checkAt)
open Atoms.EqLogic (eqAt memAt carryEq)
open Foundation (carryMem)
open Decide (carryCheck)
open HeadForcing.Dependent (Link History nextLaw)
open HeadForcing.Dependent.Transition (GoodAt StepAt prefixArgs prefixMap validStep validPrefix)
open HeadForcing.Dependent.Transition.Short (Rules linkSlots carryLink belowLink)
open GraphCollect.Assemble.Gap.Early.Index.DC.First
open Q5Bounds.Theory (ordinalFormula)
variable {n m d e k : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {w : Site n} {f : Fin n → Fin m} {Ω : List (HF.Formula 1)}
  {U B T D u v t x y z i j a b c I J p q r s κ σ X Y : Fin n}

open Measure.Pinned (targetSite)
open QuotientRows (Names)
open HeadForcing.Dependent (Link History Run nextLaw parts)
open HeadForcing.Dependent.Transition (GoodAt mapTable params)
open GraphCollect.Assemble.Gap.Early.Index.DC.First (tr chainJoin)
open BoundedName (Table)
local notation "transition" => HeadForcing.Dependent.Transition.test

def GoodRun (Ω : List (HF.Formula 1)) : Prop :=
  ∀ {n} {Γ : List (HF.Formula n)} {α : Fin 19 → Fin n}
    {θ H u β M t y σ C R κ p X D U B T},
    Query Ω Γ α θ H u β M t y σ C R κ p X D →
    Names Γ ⟨C,R,θ,targetSite α,u,σ,y⟩ X U B T →
    ∀ v bound r s, Pf Γ (.mem v C) 512 → Pf Γ (entry R v p) (2^239+18) →
    Table Γ transition (params ⟨C,R,α 16⟩ κ X U B T D) bound r →
    Pf Γ (History ⟨C,R,α 16⟩ v κ X s) (2^240) →
    Pf Γ (tr v C R (Fin.cases s (three r X κ)) nextLaw) 0 →
    Pf Γ (GoodAt ⟨C,R,α 16⟩ v κ s U B T D) (2^247)

namespace RunProof

def row : HF.Formula 6 := .all (.imp (entry 2 1 0) validStep)

abbrev RowAt (w : Site n) (v I s U B T D : Fin n) :=
  tr v w.carrier w.order (prefixArgs I s U B T D) row

def claim (w : Site n) (v σ s U B T D i : Fin n) : HF.Formula n :=
  .imp (.mem i σ) (.all (.imp (checkAt 0 i.succ)
    (RowAt (w.map Fin.succ) v.succ 0 s.succ U.succ B.succ T.succ D.succ)))

theorem rowMap (f : Fin n → Fin m) : rename f (RowAt w v I s U B T D) =
    RowAt (w.map f) (f v) (f I) (f s) (f U) (f B) (f T) (f D) := by
  unfold RowAt tr
  rw [Hierarchy.FirstHead.renameAtomic,prefixMap]
  rfl

theorem claimMap (f : Fin n → Fin m) : rename f (claim w v σ s U B T D i) =
    claim (w.map f) (f v) (f σ) (f s) (f U) (f B) (f T) (f D) (f i) := by
  rw [claim,rename,rename,rename,rename,Decide.renCheck,rowMap]
  rfl

theorem rowSize (w : Site n) (v I s U B T D : Fin n) :
    depth (RowAt w v I s U B T D) ≤ 646 :=
  (Source.Forcing.Realize.Critical.forceDepth row v w.carrier w.order
    (prefixArgs I s U B T D)).trans (by decide +kernel)

theorem claimSize (w : Site n) (v σ s U B T D i : Fin n) :
    depth (claim w v σ s U B T D i) ≤ 650 := by
  have r := rowSize (w.map Fin.succ) v.succ 0 s.succ U.succ B.succ T.succ D.succ
  have c := Decide.checkDepth (0 : Fin (n+1)) i.succ
  simp only [claim,depth]
  omega

def predicate : HF.Formula 11 := claim ⟨1,2,3⟩ 4 5 6 7 8 9 10 0

end RunProof

def goodRunRule : GroundRules.Rule :=
  GroundRules.Rule.induct RunProof.predicate (by decide)
    ((RunProof.claimSize ..).trans (by decide))

namespace RunProof
open Line.Ground (inductionF progressiveF beforeF)

def earlier (w : Site n) (v σ s U B T D i : Fin n) : HF.Formula n :=
  .all (.imp (.mem 0 i.succ) (claim (w.map Fin.succ) v.succ σ.succ
    s.succ U.succ B.succ T.succ D.succ 0))

theorem earlierMap (f : Fin n → Fin m) : rename f (earlier w v σ s U B T D i) =
    earlier (w.map f) (f v) (f σ) (f s) (f U) (f B) (f T) (f D) (f i) := by
  rw [earlier,rename,rename,rename,claimMap]
  rfl

theorem earlierSize (w : Site n) (v σ s U B T D i : Fin n) :
    depth (earlier w v σ s U B T D i) ≤ 652 := by
  have := claimSize (w.map Fin.succ) v.succ σ.succ s.succ U.succ B.succ T.succ D.succ 0
  simp only [earlier,depth]
  omega

def stage (w : Site n) (v σ s U B T D : Fin n) : HF.Formula n :=
  .all (.imp (earlier (w.map Fin.succ) v.succ σ.succ s.succ U.succ B.succ T.succ D.succ 0)
    (claim (w.map Fin.succ) v.succ σ.succ s.succ U.succ B.succ T.succ D.succ 0))

def complete (w : Site n) (v σ s U B T D : Fin n) : HF.Formula n :=
  .all (claim (w.map Fin.succ) v.succ σ.succ s.succ U.succ B.succ T.succ D.succ 0)

open private Line.rename_comp from Hub.ClassCost
private theorem moveInduction {k : Nat} (φ : HF.Formula (k+1)) (ρ : Fin k → Fin n) :
    rename ρ (inductionF φ) =
      inductionF (rename (Fin.cases 0 (Fin.succ ∘ ρ)) φ) := by
  simp only [inductionF,progressiveF,beforeF,rename,Line.rename_comp]
  congr 6 <;> funext i <;> cases i using Fin.cases <;> rfl

theorem ordinary (h : GroundRules.Ready Γ [goodRunRule]) (w : Site n) (v σ s U B T D : Fin n) :
    Pf Γ ((stage w v σ s U B T D).imp (complete w v σ s U B T D)) 20 := by
  let ρ : Fin 10 → Fin n := Fin.cases w.carrier (Fin.cases w.order (Fin.cases w.names
    (Fin.cases v (Fin.cases σ (Fin.cases s (Fin.cases U (three B T D)))))))
  have r := h.induct (P:=predicate) (a:=by decide)
    (s:=(claimSize ..).trans (by decide)) List.mem_cons_self ρ
  rw [moveInduction,predicate,claimMap] at r
  unfold inductionF progressiveF beforeF at r
  rw [claimMap] at r
  exact r

abbrev work := 2^246 + 2^245 + 2^244

def Advance (Γ : List (HF.Formula n)) (w : Site n) (v σ s U B T D : Fin n) : Prop :=
  ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ i I, Pf Δ (.mem i (f σ)) 0 → Pf Δ (checkAt I i) 0 →
      Pf Δ (earlier (w.map f) (f v) (f σ) (f s) (f U) (f B) (f T) (f D) i) 0 →
      Pf Δ (RowAt (w.map f) (f v) I (f s) (f U) (f B) (f T) (f D)) work

private theorem closeStage {P Q : HF.Formula (n+1)} {R S : HF.Formula (n+2)}
    (h : Pf (R :: (Q :: P :: Γ.map (rename Fin.succ)).map (rename Fin.succ)) S d)
    (a : depth P ≤ 652) (b : depth Q ≤ 1) (c : depth R ≤ 430) (l : depth S ≤ 646) :
    Pf Γ (.all (.imp P (.imp Q (.all (.imp R S))))) (d+14) := by
  apply h.impI.allI.impI.impI.allI.enlarge _ le_rfl
  simp only [price,depth,K]
  omega

theorem progress (h : Advance Γ w v σ s U B T D) :
    Pf Γ (stage w v σ s U B T D) (work+14) := by
  let E := earlier (w.map Fin.succ) v.succ σ.succ s.succ U.succ B.succ T.succ D.succ 0
  let L := HF.Formula.mem 0 σ.succ :: E :: Γ.map (rename Fin.succ)
  have a : Force.extend Fin.succ Γ L := fun _ g => .tail _ (.tail _ (List.mem_map_of_mem g))
  let J := checkAt 0 (1 : Fin (n+2)) :: L.map (rename Fin.succ)
  have b : Force.extend Fin.succ L J := fun _ g => .tail _ (List.mem_map_of_mem g)
  have old : Pf L E 0 := get (.tail _ List.mem_cons_self)
  have old' := carry b old
  unfold E at old'
  rw [earlierMap] at old'
  have y := h (comp a b) 1 0 (carry b (get List.mem_cons_self)) (get List.mem_cons_self) old'
  have sz := earlierSize (w.map Fin.succ) v.succ σ.succ s.succ U.succ B.succ T.succ D.succ 0
  have r := rowSize (w.map (Fin.succ ∘ Fin.succ)) v.succ.succ 0 s.succ.succ
    U.succ.succ B.succ.succ T.succ.succ D.succ.succ
  have c := Decide.checkDepth (0 : Fin (n+2)) 1
  exact closeStage (Γ:=Γ) (P:=E) (Q:=.mem 0 σ.succ)
    (R:=checkAt 0 (1 : Fin (n+2))) y sz (Nat.zero_le 1) c r

def Rows (Γ : List (HF.Formula n)) (w : Site n) (v i s U B T D : Fin n) (d : Nat) : Prop :=
  ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ j J, Pf Δ (.mem j (f i)) 24 → Pf Δ (checkAt J j) 24 →
      Pf Δ (RowAt (w.map f) (f v) J (f s) (f U) (f B) (f T) (f D)) d

theorem useClaim (h : Pf Γ (claim w v σ s U B T D i) d)
    (hi : Pf Γ (.mem i σ) 54) (ci : Pf Γ (checkAt I i) 24) :
    Pf Γ (RowAt w v I s U B T D) (max d 54 + 4) := by
  have c := claimSize w v σ s U B T D i
  unfold claim at c h
  have r := ((ap h hi).allE I).enlarge
    (max_le le_rfl (by simp only [price,depth,K] at c ⊢; omega)) le_rfl
  rw [rename,Decide.renCheck,rowMap] at r
  exact pad (ap r ci) (by omega)

theorem before (o : Pf Γ (ordinalFormula σ) 24) (hi : Pf Γ (.mem i σ) 0)
    (old : Pf Γ (earlier w v σ s U B T D i) 0) : Rows Γ w v i s U B T D 72 := by
  intro l Ξ g a j J hj cj
  have h := carry a old
  rw [earlierMap] at h
  have size := earlierSize (w.map g) (g v) (g σ) (g s) (g U) (g B) (g T) (g D) (g i)
  unfold earlier at size h
  have r := (h.allE j).enlarge
    (max_le le_rfl (by simp only [price,depth,K] at size ⊢; omega)) le_rfl
  rw [rename,claimMap] at r
  have o' := carry a o
  rw [Order.Compose.renOrd] at o'
  exact pad (useClaim (ap r hj) (Order.Compose.trans o' (carry a hi) hj) cj) (by decide)

theorem induction (h : GroundRules.Ready Γ [goodRunRule]) (a : Advance Γ w v σ s U B T D) :
    Rows Γ w v σ s U B T D (work+32) := by
  have ok := ap (ordinary h w v σ s U B T D) (progress a)
  intro m Δ f b j J hj cj
  have t := carry b ok
  rw [complete,rename,claimMap] at t
  have c := claimSize ((w.map f).map Fin.succ) (f v).succ (f σ).succ (f s).succ
    (f U).succ (f B).succ (f T).succ (f D).succ 0
  change Pf Δ (complete (w.map f) (f v) (f σ) (f s) (f U) (f B) (f T) (f D)) _ at t
  unfold complete at t
  have r := (t.allE j).enlarge (max_le le_rfl (by simp only [price,depth,K]; omega)) le_rfl
  rw [claimMap] at r
  exact pad (useClaim r (pad hj (by decide)) cj) (by decide)

end RunProof
end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Power.Recode.Common
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSitePowerRunRule

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeHeadShortActive
section


/-! # Reading an activated pair from the actual forced relation -/
set_option pp.maxSteps 2500
noncomputable section
namespace Q5Bounds.Frontend.SetProof.HeadForcing
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename two three)
open GraphKit (depth)
open Force (Pf K Site get pad ap carry comp checkAt edge carryEdge carryValid)
open Atoms.EqLogic (eqAt memAt carryEq carryActive)
open Foundation (carryMem)
open GraphCollect.Assemble.Gap.Early.Index.DC.First
open Q5Bounds.Theory (ordinalFormula)
open Q5Bounds.Choice (seqFormula)
open Decide (carryCheck)
open Decide.Graph (carryPair)
open Search.Reflection.Operation.Forward.Joint.Lookup.Listing.BoundedName (Table)
open private lower from Hub.CodeSiteBuildRows
namespace Dependent.Transition
variable {n m d h e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {w : Site n} {f : Fin n → Fin m}
  {p q z s i κ I X Y R B V H L U J T t b y a : Fin n}

namespace Short
open GraphKit.Orders (cutF)
open GraphKit (depth_rename)
open private Line.rename_comp from Hub.ClassCost
variable {W : Site n} {v u r x c l F : Fin n}

/-- Replace the last coordinate by the name actually activated at q. -/
private theorem replaceCode (A : Foundation.Data Γ w) (vp : Pf Γ (Force.valid w p) 512)
    (eq : Pf Γ (eqAt w p z c) 512) (pair : Pf Γ (pairAt w p x y z) (2^241)) :
    Pf Γ (pairAt w p x y c) (2^246) := by
  have refl (a : Fin n) : Pf Γ (eqAt w p a a) (2^245) :=
    pad (ap (A.here.refl p a) vp) (by decide)
  have same : EqualAt Γ w p (three x y z) (three x y c) (2^245) :=
    ⟨Fin.cases (refl x) (Fin.cases (refl y) (Fin.cases (pad eq (by decide)) fun i => i.elim0)),
      Fin.cases (refl x) (Fin.cases (refl y)
        (Fin.cases (pad (A.symmetry vp eq) (by decide)) fun i => i.elim0))⟩
  have small : depth (ordered (0:Fin 3) 1 2) ≤ 140 := by decide +kernel
  exact pad (ap (same.transfer A vp (by decide) small) pair) (by decide +kernel)

theorem openLink (C : Rules Γ w) (vp : Pf Γ (Force.valid w p) 512)
    (v : Pf Γ (Link w p B x y) d)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ q c, Pf Δ (Force.valid (w.map f) q) 512 → Pf Δ (edge (w.map f) q (f p)) 512 →
        Pf Δ (Atoms.EqLogic.active (w.map f) q c (f B)) 512 →
        Pf Δ (pairAt (w.map f) q (f x) (f y) c) (2^246) → Pf Δ .bot e) :
    Pf Γ .bot (max d (max e (2^241))+230) := by
  unfold Link entry at v
  refine pad (openEx (e:=max e (2^241)+200) C.O vp (by decide +kernel) v ?_) (by omega)
  intro m Δ f j q t vq qp val
  have vq' := pad vq (show 0 ≤ 512 by decide)
  refine pad (openBoth (e:=max e (2^241)+170) (a:=ordered (2:Fin 4) 3 0)
    (C.O.map j) vq' .arrow (by decide +kernel) val ?_) (by omega)
  intro k Ξ g i r vr rq pr mem
  have ji := comp j i
  have vr' : Pf Ξ (Force.valid (w.map (g ∘ f)) r) 512 := pad vr (by decide)
  have hq := carryValid i vq'
  have rq' : Pf Ξ (edge (w.map (g ∘ f)) r (g q)) (2^239) := rq
  have rp := chainJoin (C.O.map ji) (carryValid ji vp) hq vr' rq' (carry i qp)
  have pp : Pf Ξ (pairAt (w.map (g ∘ f)) r (g (f x)) (g (f y)) (g t)) (2^240) := by
    erw [indexPair (w:=w.map (g ∘ f))] at pr
    exact pr
  have mm : Pf Ξ (memAt (w.map (g ∘ f)) r (g t) (g (f B))) 0 := mem
  have rr := ap ((C.O.map ji).refl r) vr'
  refine pad (Foundation.witness (q:=r) (k:=max e (2^241)+7) mm (pad vr' (by decide)) rr ?_)
    (by omega)
  intro l Θ h k s c vs sr act eq
  have all := comp ji k
  have O := C.O.map all
  have hr := carryValid k vr'
  have rp' := carryEdge (w:=w.map (g ∘ f)) k rp
  have sp := chainJoin O (carryValid all vp) hr vs sr rp'
  have v' := carry k pp
  rw [Inject.pairRename] at v'
  have low := pairBelow O hr vs (pad sr (by decide)) v'
  have yes := replaceCode (C.A.map all) vs eq (pad low (by decide))
  let P := edge (w.map (h ∘ g ∘ f)) s (h (g (f p)))
  have b := Force.addContext Θ P
  have out := go (comp all b) s c (Order.extra P vs) (get List.mem_cons_self)
    (Order.extra P act) (Order.extra P yes)
  apply (sp.cut out).enlarge _ (by omega)
  exact of_decide_eq_true rfl
end Short
end Dependent.Transition
end Q5Bounds.Frontend.SetProof.HeadForcing
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeHeadShortActive

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeHeadShortArc
section



/-! # The comparison test on ground conditions

A common extension that reaches the later head also reaches the
earlier head. This makes a listed comparison persist. Two comparisons
compose after the equality test on checks identifies the middle value. -/
set_option pp.maxSteps 2500
noncomputable section
namespace Q5Bounds.Frontend.SetProof.HeadForcing
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename two three)
open GraphKit (depth)
open Force (Pf K Site get pad ap carry comp checkAt edge carryEdge carryValid)
open Atoms.EqLogic (eqAt memAt carryEq carryActive)
open Foundation (carryMem)
open GraphCollect.Assemble.Gap.Early.Index.DC.First
open Q5Bounds.Theory (ordinalFormula)
open Q5Bounds.Choice (seqFormula)
open Decide (carryCheck)
open Decide.Graph (carryPair)
open Search.Reflection.Operation.Forward.Joint.Lookup.Listing.BoundedName (Table)
open private lower from Hub.CodeSiteBuildRows
namespace Dependent.Transition
variable {n m d h e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {w : Site n} {f : Fin n → Fin m}
  {p q z s i κ I X Y R B V H L U J T t b y a : Fin n}

namespace Short
open GraphKit.Orders (cutF)
open GraphKit (depth_rename)
open private Line.rename_comp from Hub.ClassCost
variable {W : Site n} {v u r x c l F : Fin n}
attribute [local irreducible] Q5Bounds.Choice.SetForcing.Atomic.translate

def Preserves (Γ : List (HF.Formula n)) (w W : Site n) : Prop :=
  ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ p q, Pf Δ (Force.valid (w.map f) p) 512 → Pf Δ (Force.valid (w.map f) q) 512 →
      Pf Δ (edge (w.map f) q p) (2^240) → ∀ r, Pf Δ (Force.valid (W.map f) r) 512 →
        Pf Δ (edge (W.map f) r q) 512 → Pf Δ (edge (W.map f) r p) (2^243)

theorem Admits.down (u : Admits Γ w κ p x d) (O : Force.Preorder Γ w)
    (vp : Pf Γ (Force.valid w p) 512) (vq : Pf Γ (Force.valid w q) 512)
    (qp : Pf Γ (edge w q p) (2^240)) : Admits Γ w κ q x (max d (2^243)+12) := by
  obtain ⟨z,c,v,e⟩ := u
  exact ⟨z,c,v,pad (chainJoin O v vp vq qp e) (by omega)⟩

theorem Arc.down (u : Arc Γ w W F κ p x y d) (O : Force.Preorder Γ w)
    (route : Preserves Γ w W)
    (vp : Pf Γ (Force.valid w p) 512) (vq : Pf Γ (Force.valid w q) 512)
    (qp : Pf Γ (edge w q p) (2^240)) : Arc Γ w W F κ q x y (max d (2^243)+12) := by
  refine ⟨u.left,u.right,u.first.down O vp vq qp,u.second.down O vp vq qp,?_⟩
  intro m Δ f j r vr rx rq
  have rp := route j (f p) (f q) (carryValid j vp) (carryValid j vq) (carryEdge j qp) r vr rq
  let P := edge (W.map f) r (f p)
  have k : Force.extend f Γ (P :: Δ) := fun _ h => .tail _ (j _ h)
  have z := u.below k r (Order.extra P vr) (Order.extra P rx) (get List.mem_cons_self)
  apply (rp.cut z).enlarge _ (by omega)
  have dep (s t : Fin m) : depth (edge (W.map f) s t) = 24 := rfl
  simp only [price,depth,K,dep]
  omega

private theorem changeRight (E : Order.EqEnv Γ) (eq : Pf Γ (.eq x y) d)
    (step : Pf Γ (edge W r x) h) : Pf Γ (edge W r y) (max d h + 1000) := by
  let a := max d 512
  have same : ∀ i, Pf Γ (.eq (three W.order r x i) (three W.order r y i)) a :=
    Fin.cases (pad (E.refl _) (by unfold a;omega)) (Fin.cases (pad (E.refl _) (by unfold a;omega))
      (Fin.cases (pad eq (by unfold a;omega)) fun i => i.elim0))
  have sm : depth (entry (0:Fin 3) 1 2) ≤ 32 := by decide +kernel
  have mp := E.substitute (entry (0:Fin 3) 1 2) (sm.trans (by decide)) _ _ same
  exact pad (ap mp step) (by unfold a;omega)

theorem Arc.join (u : Arc Γ w W F κ p x y (2^245))
    (v : Arc Γ w W F κ p a z (2^245))
    (E : Order.EqEnv Γ) (same : Pf Γ (.eq y a) (2^248+100000)) :
    Arc Γ w W F κ p x z (2^248+1000000) := by
  obtain ⟨i,ci,vi,pi⟩ := u.first
  obtain ⟨j,cj,vj,pj⟩ := v.second
  refine ⟨u.left,v.right,⟨i,ci,vi,pad pi (by decide)⟩,⟨j,cj,vj,pad pj (by decide)⟩,?_⟩
  intro m Δ f k r vr rx rp
  have ry := u.below k r vr rx rp
  have ra := changeRight (W:=W.map f) (x:=f y) (y:=f a) (E.map k) (carry k same) ry
  let P := edge (W.map f) r (f a)
  have h : Force.extend f Γ (P :: Δ) := fun _ z => .tail _ (k _ z)
  have end' := v.below h r (Order.extra P vr) (get List.mem_cons_self) (Order.extra P rp)
  apply (ra.cut end').enlarge _ (by decide)
  have dep (s t : Fin m) : depth (edge (W.map f) s t) = 24 := rfl
  simp only [price,depth,K,dep]
  omega

open Search.Reflection
theorem sameMap (j : Force.extend f Γ Δ) (h : Pf Γ (Same.allChecks w) (2^246+31)) :
    Pf Δ (Same.allChecks (w.map f)) (2^246+31) := by
  have z := carry j h
  rw [Same.allChecks,rename,Same.renClaim] at z
  exact z
end Short
end Dependent.Transition
end Q5Bounds.Frontend.SetProof.HeadForcing
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeHeadShortArc

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeHeadShortInjectLow
section


/-! # Pair projections below the bound for first-order reads

Opening the two existential witnesses costs less than 2^241. Keep this
smaller bound through the two doubleton splits and discharge the
resulting coordinate equalities by cuts in the final common context. -/
set_option pp.maxSteps 2500
noncomputable section
namespace Q5Bounds.Frontend.SetProof.HeadForcing
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename two three)
open GraphKit (depth)
open Force (Pf K Site get pad ap carry comp checkAt edge carryEdge carryValid)
open Atoms.EqLogic (eqAt memAt carryEq carryActive)
open Foundation (carryMem)
open GraphCollect.Assemble.Gap.Early.Index.DC.First
open Q5Bounds.Theory (ordinalFormula)
open Q5Bounds.Choice (seqFormula)
open Decide (carryCheck)
open Decide.Graph (carryPair)
open Search.Reflection.Operation.Forward.Joint.Lookup.Listing.BoundedName (Table)
open private lower from Hub.CodeSiteBuildRows
namespace Dependent.Transition
variable {n m d h e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {w : Site n} {f : Fin n → Fin m}
  {p q z s i κ I X Y R B V H L U J T t b y a : Fin n}

namespace Short
namespace Inject
open Normal
open Decide (carryNotEq carryNotMem denyEq denyMem)
variable {v u r x c l : Fin n}
attribute [local irreducible] Q5Bounds.Choice.SetForcing.Atomic.translate

open private Normal.Double.carryBelow from Hub.CodeSiteRankPairReverse
namespace Low
private def dataF : HF.Formula 5 :=
  andF (doubleton 2 2 1) (andF (doubleton 2 3 0) (doubleton 1 0 4))

private theorem extract (O : Force.Preorder Γ w) (vp : Pf Γ (Force.valid w p) 512)
    (pair : Pf Γ (pairAt w p u v z) (2^239+218))
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ q i x, Pf Δ (Force.valid (w.map f) q) 512 → Pf Δ (edge (w.map f) q (f p)) (2^239+32) →
      Pf Δ (doubleAt (w.map f) q (f u) (f u) i) (2^245) →
      Pf Δ (doubleAt (w.map f) q (f u) (f v) x) (2^245) →
      Pf Δ (doubleAt (w.map f) q i x (f z)) (2^245) → Pf Δ .bot e) :
    Pf Γ .bot (max (2^240) e+88) := by
  change Pf Γ (tr p w.carrier w.order (three u v z) (ex (ex dataF))) _ at pair
  refine pad (openEx (e:=max (2^240) e+69) O vp (by decide +kernel) pair ?_) (by omega)
  intro m Δ f k q i vq qp h
  have vq' := pad vq (by decide : 0 ≤ 512)
  refine pad (openEx (e:=max (2^240) e+50) (O.map k) vq' (by decide +kernel) h ?_) (by omega)
  intro l Θ g j r x vr rq h'
  have kj := comp k j
  have vr' := pad vr (by decide : 0 ≤ 512)
  have v₁ := carryValid j vq'
  have rp := chainJoin (O.map kj) (carryValid kj vp) v₁ vr' rq (carry j qp)
  unfold dataF at h'
  refine pad (openBoth (a:=doubleton (2:Fin 5) 2 1) (e:=max (2^240) e+25) (O.map kj) vr' (.every .arrow)
    (by decide +kernel) h' ?_) (by omega)
  intro b Λ h₁ a t vt tr' one rest
  have kja := comp kj a
  have vt' := pad vt (by decide : 0 ≤ 512)
  have v₂ := carryValid a vr'
  have tp := chainJoin (O.map kja) (carryValid kja vp) v₂ vt' tr' (carry a rp)
  refine pad (openBoth (a:=doubleton (2:Fin 5) 3 0) (e:=e) (O.map kja) vt' (.every .arrow)
    (by decide +kernel) rest ?_) (by omega)
  intro b' Ξ h₂ a' s vs st both outer
  have full := comp kja a'
  have vs' := pad vs (by decide : 0 ≤ 512)
  have v₃ := carryValid a' vt'
  have sp := chainJoin (O.map full) (carryValid full vp) v₃ vs' st (carry a' tp)
  erw [indexDouble (w:=w.map (h₁ ∘ g ∘ f))] at one
  erw [indexDouble (w:=w.map (h₂ ∘ h₁ ∘ g ∘ f))] at both outer
  have one' := Normal.Double.carryBelow a' (O.map kja) vt' vs' st one
  exact go full s (h₂ (h₁ (g i))) (h₂ (h₁ x)) vs' (pad sp (by decide))
    (pad one' (by decide)) (pad both (by decide)) (pad outer (by decide))

theorem unpack (O : Force.Preorder Γ w) (vp : Pf Γ (Force.valid w p) 512)
    (pair : Pf Γ (pairAt w p x y z) d)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ q u v, Pf Δ (Force.valid (w.map f) q) 512 → Pf Δ (edge (w.map f) q (f p)) 512 →
      Pf Δ (doubleAt (w.map f) q (f x) (f x) u) (2^245) →
      Pf Δ (doubleAt (w.map f) q (f x) (f y) v) (2^245) →
      Pf Δ (doubleAt (w.map f) q u v (f z)) (2^245) → Pf Δ .bot e) :
    Pf Γ .bot (max d (max e (2^240))+120) := by
  have k := Force.addContext Γ (pairAt w p x y z)
  have step : Pf (pairAt w p x y z :: Γ) .bot (max e (2^240)+100) := by
    have v := carryValid k vp
    refine pad (extract (e:=max e (2^240)+8) (u:=x) (v:=y) (z:=z)
      (w:=w) (p:=p) (O.map k) v (get List.mem_cons_self) ?_) (by omega)
    intro m Δ f j q u t vq qp l r c
    let P := edge (w.map f) q (f p)
    have g : Force.extend f Γ (P :: Δ) := fun _ h => .tail _ (j _ (.tail _ h))
    have out := go g q u t (Order.extra P vq) (get List.mem_cons_self)
      (Order.extra P l) (Order.extra P r) (Order.extra P c)
    apply (qp.cut out).enlarge _ (by omega)
    exact of_decide_eq_true rfl
  apply (pair.cut step).enlarge _ (by omega)
  have sm := pairSize w p x y z
  simp only [price,depth,K]; omega

/-- The first coordinates have already been identified. One
second coordinate belongs to the other's doubleton, and conversely. -/
private theorem last (A : Foundation.Data Γ w) (O : Force.Preorder Γ w)
    (vp : Pf Γ (Force.valid w p) 512)
    (first : Pf Γ (eqAt w p x a) (2^245+20000))
    (hx : Pf Γ (doubleAt w p x y v) (2^245+20000))
    (ha : Pf Γ (doubleAt w p a b u) (2^245+20000))
    (hy : Pf Γ (memAt w p y u) (2^245+20000))
    (hb : Pf Γ (memAt w p b v) (2^245+20000)) :
    Pf Γ (eqAt w p y b) (2^245+30000) := by
  unfold eqAt
  refine pad (Decide.regular (d:=2^245+29000) (σ:=two y b) A vp (.eq 0 1) (by decide) ?_) (by decide)
  intro m Δ f i q vq qp no
  rw [SetArithmetic.two_map] at no
  have l := dropDouble i O vp vq qp ha
  have m' := lower (A.map i) (carryValid i vp) vq qp (carryMem i hy)
  refine pad (splitMember (e:=2^245+28000) (A.map i) (O.map i) vq l m' ?_) (by decide)
  intro j Ξ g k r vr rq split
  have ik := comp i k
  have neg := carryNotEq (w:=w.map f) (p:=q) (x:=f y) (y:=f b) k no
  rcases split with ya | yb
  · have op := O.map ik
    have B := A.map ik
    have hq := carryValid k vq
    have hp := carryValid ik vp
    have pq := carryEdge k qp
    have rp := chainJoin op hp hq vr rq pq
    have xa := B.lowerEq hp vr rp (carryEq ik first)
    have ax := flipEq B vr xa
    have yx := ap (ap (ap (B.here.trans _ _ _ _) vr) ya) ax
    have l' := dropDouble ik O vp vr rp hx
    have m'' := lower B hp vr rp (carryMem ik hb)
    refine pad (splitMember (e:=2^245+26000) B op vr l' m'' ?_) (by decide)
    intro j' Θ t s w' vw wr split'
    have C := B.map s
    have hq' := carryValid s hq
    have hr := carryValid s vr
    have rw' := carryEdge s rq
    have wq := chainJoin (op.map s) hq' hr vw wr rw'
    have no' := carryNotEq s neg
    rcases split' with bx | by'
    · have xy := C.lowerEq hr vw wr (carryEq s yx)
      have yes := ap (ap (ap (C.here.trans _ _ _ _) vw) xy) (C.symmetry vw bx)
      exact pad (denyEq vw wq no' yes) (by decide)
    · exact pad (denyEq vw wq no' (C.symmetry vw by')) (by decide)
  · exact pad (denyEq vr rq neg yb) (by decide)

structure Parts (Γ : List (HF.Formula n)) (w : Site n) (p x y z s t : Fin n) : Prop where
  one : Pf Γ (doubleAt w p x x s) (2^245+1000)
  both : Pf Γ (doubleAt w p x y t) (2^245+1000)
  outer : Pf Γ (doubleAt w p s t z) (2^245+1000)

theorem Parts.into (A : Foundation.Data Γ w) (O : Force.Preorder Γ w)
    (vp : Pf Γ (Force.valid w p) 512)
    (left : Parts Γ w p x y z s t) (right : Parts Γ w p a b z u v) :
    Pf Γ (memAt w p y v) (2^245+20000) := by
  have mem := hasMember A O vp left.outer (.inr rfl)
  have hit := hasMember A O vp left.both (.inr rfl)
  exact pad (covered (d:=2^245+1600) A O vp (pad right.outer (by decide))
    (pad right.one (by decide)) (pad right.both (by decide))
    (pad mem (by decide)) (pad hit (by decide))) (by decide)

/-- A common outer name gives both coordinate equalities. -/
theorem unique (A : Foundation.Data Γ w) (O : Force.Preorder Γ w)
    (vp : Pf Γ (Force.valid w p) 512)
    (left : Parts Γ w p x y z s t) (right : Parts Γ w p a b z u v) :
    Pf Γ (eqAt w p x a) (2^245+30000) ∧ Pf Γ (eqAt w p y b) (2^245+30000) := by
  have mem := hasMember A O vp right.outer (.inl rfl)
  have aa := hasMember A O vp left.one (.inl rfl)
  have ab := hasMember A O vp left.both (.inl rfl)
  have hit := common (d:=2^245+1600) A O vp (pad left.outer (by decide))
    (pad mem (by decide)) (pad aa (by decide)) (pad ab (by decide))
  have first := pad (singleton A O vp right.one hit) (show _ ≤ 2^245+20000 by decide)
  exact ⟨pad first (by decide),last A O vp first (pad left.both (by decide))
    (pad right.both (by decide)) (Parts.into A O vp left right) (Parts.into A O vp right left)⟩

end Low

theorem injectLow (A : Foundation.Data Γ w) (O : Force.Preorder Γ w)
    (vp : Pf Γ (Force.valid w p) 512)
    (left : Pf Γ (pairAt w p x y z) d) (right : Pf Γ (pairAt w p a b z) h)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ q, Pf Δ (Force.valid (w.map f) q) 512 → Pf Δ (edge (w.map f) q (f p)) (2^238+6) →
      Pf Δ (eqAt (w.map f) q (f x) (f a)) (2^245) →
      Pf Δ (eqAt (w.map f) q (f y) (f b)) (2^245) → Pf Δ .bot e) :
    Pf Γ .bot (max (max d h) (max e (2^245+31000))+510) := by
  refine pad (Low.unpack (e:=max h (max e (2^245+31000))+380) O vp left ?_) (by omega)
  intro m Δ f j q s t vq qp one both outer
  have r' := carry j right
  rw [pairRename] at r'
  have down := pairBelow (O.map j) (carryValid j vp) vq (pad qp (by decide)) r'
  refine pad (Low.unpack (e:=max e (2^245+31000)+8) (O.map j) vq down ?_) (by omega)
  intro l Ξ g k r u v vr rq l' m' t'
  have jk := comp j k
  have op := O.map jk
  have q' := carryValid k vq
  have pq' := carryEdge k qp
  have rp := chainJoin op (carryValid jk vp) q' vr rq pq'
  have one' := dropDouble k (O.map j) vq vr rq one
  have both' := dropDouble k (O.map j) vq vr rq both
  have outer' := dropDouble k (O.map j) vq vr rq outer
  have h1 : Low.Parts Ξ (w.map (g ∘ f)) r (g (f x)) (g (f y)) (g (f z)) (g s) (g t) :=
    ⟨pad one' (by decide),pad both' (by decide),pad outer' (by decide)⟩
  have h2 : Low.Parts Ξ (w.map (g ∘ f)) r (g (f a)) (g (f b)) (g (f z)) u v :=
    ⟨pad l' (by decide),pad m' (by decide),pad t' (by decide)⟩
  obtain ⟨lq,rq'⟩ := Low.unique (A.map jk) op vr h1 h2
  let L := eqAt (w.map (g ∘ f)) r (g (f x)) (g (f a))
  let R := eqAt (w.map (g ∘ f)) r (g (f y)) (g (f b))
  have ext : Force.extend (g ∘ f) Γ (L :: R :: Ξ) := fun _ h => .tail _ (.tail _ (jk _ h))
  have done := go ext r (Order.extra L (Order.extra R vr))
    (Order.extra L (Order.extra R (pad rp (by decide))))
    (get List.mem_cons_self) (get (.tail _ List.mem_cons_self))
  apply (rq'.cut ((Order.extra R lq).cut done)).enlarge _ (by omega)
  have hl := Atoms.EqLogic.eqDepth (w.map (g ∘ f)) r (g (f x)) (g (f a))
  have hr := Atoms.EqLogic.eqDepth (w.map (g ∘ f)) r (g (f y)) (g (f b))
  simp only [price,depth,K]
  omega
end Inject
end Short
end Dependent.Transition
end Q5Bounds.Frontend.SetProof.HeadForcing
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeHeadShortInjectLow
