import Hub.CodeHeadBoundsSubset
import Hub.CodeSiteRankPairReverse

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSitePowerCommonRows
section


/-! The three ground filters used by the head's dependent choice.
A condition is active if its projection is in the filter. Comparison
is tested on every common full extension, and the ready relation
uses the original full order and the actual index of a decision. -/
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

inductive Kind
  | member
  | below
  | decides

structure Args (n : Nat) where
  C : Fin n
  R : Fin n
  θ : Fin n
  w : Site n
  u : Fin n
  σ : Fin n
  y : Fin n

def Args.map (a : Args n) (f : Fin n → Fin m) : Args m :=
  ⟨f a.C, f a.R, f a.θ, a.w.map f, f a.u, f a.σ, f a.y⟩

def Args.slots (a : Args n) : Fin 9 → Fin n :=
  Fin.cases a.C (Fin.cases a.R (Fin.cases a.θ (Fin.cases a.w.carrier
    (Fin.cases a.w.order (Fin.cases a.w.names (three a.u a.σ a.y))))))

variable {k : Kind} {A : Args n}

theorem slotsMap (f : Fin n → Fin m) : f ∘ A.slots = (A.map f).slots :=
  funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl
    (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl
    (Fin.cases rfl (fun i => i.elim0))))))))))

def feeds (A : Args n) (p x : Fin n) :=
  ex (andF (cutF x.succ A.θ.succ 0) (andF (.mem 0 A.C.succ) (entry A.R.succ p.succ 0)))

def activeAt (A : Args n) (p x : Fin n) :=
  andF (Force.valid A.w x) (feeds A p x)

def belowAt (A : Args n) (p z x a : Fin n) :=
  andF (op x a z) (andF (activeAt A p x)
    (andF (activeAt A p a) (covers A.w x p a)))

def decidesAt (A : Args n) (z i s : Fin n) :=
  andF (op i s z) (andF (.mem i A.σ)
    (andF (Force.valid A.w s) (ready A.w A.u A.σ A.y i s)))

def payload (k : Kind) (A : Args n) (p z : Fin n) : HF.Formula n :=
  let a := A.map (Fin.succ ∘ Fin.succ)
  match k with
  | .member => activeAt A p z
  | .below => ex (ex (belowAt a p.succ.succ z.succ.succ 1 0))
  | .decides => ex (ex (decidesAt a z.succ.succ 1 0))

theorem feedsMap (f : Fin n → Fin m) :
    rename f (feeds A p x) = feeds (A.map f) (f p) (f x) := by
  simp only [feeds,Line.rename_ex,Line.rename_and,Order.Compose.renCut]
  rfl

theorem payloadMap (f : Fin n → Fin m) :
    rename f (payload k A p z) = payload k (A.map f) (f p) (f z) := by
  cases k <;> simp only [payload,Line.rename_ex,belowAt,decidesAt,
    activeAt,Line.rename_and,feedsMap,coversMap,readyMap] <;> rfl

def fields (k : Kind) (A : Args n) (r E c p z : Fin n) :=
  andF (op E c r) (andF (doubleton p p c)
    (andF (.mem p A.C) (andF (checkAt E z) (payload k A p z))))

theorem fieldsMap (f : Fin n → Fin m) :
    rename f (fields k A r E c p z) = fields k (A.map f) (f r) (f E) (f c) (f p) (f z) := by
  simp only [fields,Line.rename_and,renCheck,payloadMap]
  rfl

def clause (k : Kind) (A : Args n) (r : Fin n) :=
  let j : Fin n → Fin (n+4) := Fin.succ ∘ Fin.succ ∘ Fin.succ ∘ Fin.succ
  ex (ex (ex (ex (fields k (A.map j) (j r) 3 2 1 0))))

theorem clauseMap (f : Fin n → Fin m) :
    rename f (clause k A r) = clause k (A.map f) (f r) := by
  simp only [clause,Line.rename_ex,fieldsMap]
  rfl

def args : Args 10 := ⟨1,2,3,⟨4,5,6⟩,7,8,9⟩

def test (k : Kind) : BoundedName.Test 9 :=
  ⟨clause k args 0, by decide, by cases k <;> decide +kernel⟩

theorem eval (k : Kind) (A : Args n) (r : Fin n) :
    (test k).atRow A.slots r = clause k A r := by
  change rename _ (clause k args 0) = _
  rw [clauseMap]
  rfl

end QuotientRows

def quotientRules : List GroundRules.Rule :=
  [ (QuotientRows.test .member).rule, (QuotientRows.test .below).rule,
    (QuotientRows.test .decides).rule ]

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Power.Recode.Common
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSitePowerCommonRows

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSitePowerCommonTables
section


/-! Actual names for the quotient and its two relations. The first
filter ranges over tagged children of the checked carrier. The other
two range over checked pairs, in the ground domains Q × Q and σ × Q.
All bounds and Separation witnesses are chosen before DC is used. -/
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

def Args.head (A : Args n) : Site n := ⟨A.C,A.R,A.w.names⟩

def Domain (Γ : List (HF.Formula n)) (A : Args n) (X U : Fin n) : Prop :=
  ∃ J, Space Γ A.head X J ∧ Table Γ (test .member) A.slots J U

def Relation (Γ : List (HF.Formula n)) (A : Args n) (k : Kind) (I U : Fin n) : Prop :=
  ∃ L V J Y, HeadForcing.Normal.Bounds Γ A.head I A.w.carrier L V J Y ∧
    Table Γ (test k) A.slots J U

structure Names (Γ : List (HF.Formula n)) (A : Args n) (X U B T : Fin n) : Prop where
  domain : Domain Γ A X U
  below : Relation Γ A .below A.w.carrier B
  decisions : Relation Γ A .decides A.σ T

theorem Domain.map (a : Domain Γ A X U) (i : Force.extend f Γ Δ) :
    Domain Δ (A.map f) (f X) (f U) := by
  obtain ⟨J,s,t⟩ := a
  exact ⟨f J,Space.map s i,slotsMap f ▸ t.map i⟩

theorem Relation.map (a : Relation Γ A k I U) (i : Force.extend f Γ Δ) :
    Relation Δ (A.map f) k (f I) (f U) := by
  obtain ⟨L,V,J,Y,b,t⟩ := a
  exact ⟨f L,f V,f J,f Y,b.map i,slotsMap f ▸ t.map i⟩

theorem Names.map (a : Names Γ A X U B T) (i : Force.extend f Γ Δ) :
    Names Δ (A.map f) (f X) (f U) (f B) (f T) :=
  ⟨a.domain.map i,a.below.map i,a.decisions.map i⟩

private theorem binary (A : Args n) (k : Kind) (I : Fin n)
    (paid : Receipt Γ) (laws : GroundRules.Ready Γ quotientRules)
    (un : Atoms.Equation.Unions Γ) (reg : (test k).rule ∈ quotientRules)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ U, Relation Δ (A.map f) k (f I) U → Pf Δ .bot d) :
    Pf Γ .bot (max 626 d+680) := by
  have b := paid.basis
  refine pad (withBounds (d:=d+96) A.head I A.w.carrier b.ords.ground.equality
    b.pair un b.power paid.checks ?_) (by omega)
  intro m Δ f i L V J Y bounds
  apply BoundedName.withTable (P:=test k) (laws.map i) reg (A.map f).slots J
  intro o Θ g j U a
  rw [slotsMap] at a
  exact go (comp i j) U ⟨g L,g V,g J,g Y,bounds.map j,a⟩

theorem build (A : Args n) (X : Fin n)
    (paid : Receipt Γ) (laws : GroundRules.Ready Γ quotientRules)
    (un : Atoms.Equation.Unions Γ)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ U B T, Names Δ (A.map f) (f X) U B T → Pf Δ .bot d) :
    Pf Γ .bot (max 626 d+1800) := by
  have b := paid.basis
  refine pad (withSpace (d:=max 626 d+1460) A.head X b.ords.ground.equality
    b.pair un b.power ?_) (by omega)
  intro m Δ f i J space
  refine pad (BoundedName.withTable (P:=test .member) (d:=max 626 d+1360)
    (laws.map i) List.mem_cons_self (A.map f).slots J ?_) (by omega)
  intro o Θ g j U a
  rw [slotsMap] at a
  have ij := comp i j
  have dom : Domain Θ (A.map (g ∘ f)) (g (f X)) U := ⟨g J,Space.map space j,a⟩
  refine pad (binary (d:=max 626 d+680) (A.map (g ∘ f)) .below (g (f A.w.carrier))
    (paid.map ij) (laws.map ij) (un.map ij) (.tail _ List.mem_cons_self) ?_) (by omega)
  intro l Ξ h k B first
  have ijk := comp ij k
  refine binary (d:=d) (A.map (h ∘ g ∘ f)) .decides (h (g (f A.σ)))
    (paid.map ijk) (laws.map ijk) (un.map ijk) (.tail _ (.tail _ List.mem_cons_self)) ?_
  intro r Λ u v T second
  exact go (comp ijk v) (u (h U)) (u B) T ⟨dom.map (comp k v),first.map v,second⟩

end QuotientRows

open QuotientRows (Names)

def ByRows (Ω : List (HF.Formula 1)) : Prop :=
  ∀ {n} {Γ : List (HF.Formula n)} {α : Fin 19 → Fin n}
    {θ H u β M t y σ C R κ p X D U B T},
    Query Ω Γ α θ H u β M t y σ C R κ p X D →
    Names Γ ⟨C,R,θ,targetSite α,u,σ,y⟩ X U B T →
    CheckedMoves Γ ⟨C,R,α 16⟩ p σ X U B T D moveBudget ∧
    Close Γ α C R p κ σ X D U B T u H t y

theorem byTables (fees : ∀ r ∈ quotientRules, closedAtInput r.sentence ∈ Ω)
    (residual : ByRows Ω) : Quotient Ω := by
  intro n Γ α θ H u β M t y σ C R κ p X D a go
  have rules : GroundRules.Ready Γ quotientRules := fun r h =>
    BoundedName.receipt a.scope (fees r h) _ List.mem_cons_self
  refine pad (QuotientRows.build (d:=2^248+2^245+2^244+80000)
    ⟨C,R,θ,targetSite α,u,σ,y⟩ X a.paid rules a.zone.un ?_) (by decide)
  intro m Δ f i U B T names
  obtain ⟨moves,close⟩ := residual (a.map i) names
  exact go i U B T moves close

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Power.Recode.Common
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSitePowerCommonTables

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSitePowerCommonWrite
section


/-! A checked ground payload satisfying the appropriate row test
at p is forced to be a member of the chosen name at p. -/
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

private theorem put (h : Table Γ (test k) A.slots J U) (l : Pf Γ (.mem r J) d)
    (o : Pf Γ (op E c r) d) (tag : Pf Γ (doubleton p p c) d)
    (vp : Pf Γ (.mem p A.C) d) (ck : Pf Γ (checkAt E z) d)
    (law : Pf Γ (payload k A p z) d) :
    Pf Γ (.mem r U) (d+192) := by
  have b : Goal Γ (fields k A r E c p z) (d+96) := by
    unfold fields
    exact ((done o).leftRight ((done tag).leftRight
      ((done vp).leftRight ((done ck).leftRight (done law))))).raise (by omega)
  have u : Goal Γ (clause k A r) (d+144) := by
    unfold clause
    refine Goal.witness (d:=d+132) E ?_
    simp only [Line.rename_ex,fieldsMap]
    refine Goal.witness (d:=d+120) c ?_
    simp only [Line.rename_ex,fieldsMap]
    refine Goal.witness (d:=d+108) p ?_
    simp only [Line.rename_ex,fieldsMap]
    refine Goal.witness (d:=d+96) z ?_
    rw [fieldsMap]
    exact b
  rw [← eval] at u
  exact pad (h.put (e:=d+144) l (u ((depth_rename ..).le.trans
    ((test k).size.trans (by decide))))) (by omega)

private theorem writeAt (h : Table Γ (test k) A.slots J U)
    (vp : Pf Γ (Force.valid A.head p) 512)
    (pp : Pf Γ (edge A.head p p) (2^239))
    (ck : Pf Γ (checkAt E z) 0) (law : Pf Γ (payload k A p z) d)
    (tag : Pf Γ (doubleton p p c) 0) (o : Pf Γ (op E c r) 0)
    (room : Pf Γ (.mem r J) (2^245)) :
    Pf Γ (Atoms.EqLogic.active A.head p E U) (max d (2^245)+320) := by
  let l := max d (2^245)
  have m := put (d:=l) h (pad room (le_max_right ..))
    (pad o (Nat.zero_le _)) (pad tag (Nat.zero_le _))
    (pad vp (by unfold l; omega)) (pad ck (Nat.zero_le _)) (pad law (le_max_left ..))
  have x := Decide.Graph.entryIntro o m
  exact pad (Filter.activateAt vp vp pp tag x (by unfold l; omega)) (by unfold l; omega)

theorem activate (h : Table Γ (test k) A.slots J U)
    (sp : Space Γ A.head X J) (paid : Receipt Γ)
    (O : Force.Preorder Γ A.head)
    (vp : Pf Γ (Force.valid A.head p) 512)
    (space : Pf Γ (checkAt X W) 0) (mem : Pf Γ (.mem z W) 1536)
    (ck : Pf Γ (checkAt E z) 0) (law : Pf Γ (payload k A p z) d) :
    Pf Γ (Atoms.EqLogic.active A.head p E U) (max d (2^245)+460) := by
  let pair := paid.basis.pair
  let C := doubleton p.succ p.succ 0
  let P := op E.succ.succ 1 0
  let Δ := C :: Γ.map (rename Fin.succ)
  let Ξ := P :: Δ.map (rename Fin.succ)
  have i := Order.added C Γ
  have j := Order.added P Δ
  have g := comp i j
  have c : Pf Ξ (doubleton p.succ.succ p.succ.succ 1) 0 :=
    carry j (get (u:=C) List.mem_cons_self)
  have o : Pf Ξ P 0 := get List.mem_cons_self
  have extra := Force.addContext Γ (.mem z W)
  have basis := paid.basis.map extra
  have act := (HeadForcing.putCheck (w:=A.head) (p:=p) basis.ords.ground.equality
    basis.pair (Order.extra _ paid.zero) basis.unique (Order.extra _ space)
    (get List.mem_cons_self) (Order.extra _ ck)).inlineProof mem
  have room : Pf Ξ (.mem 0 J.succ.succ) (2^245) := by
    let L := Atoms.EqLogic.active (A.head.map (Fin.succ ∘ Fin.succ))
      p.succ.succ E.succ.succ X.succ.succ
    have e : Force.extend id Ξ (L :: Ξ) := Atoms.EqLogic.keep (fun _ s => .tail _ s)
    have a := sp (comp g e) E.succ.succ p.succ.succ 1 0 (carryValid (comp g e) vp)
      (get (u:=L) List.mem_cons_self) (Order.extra _ c) (Order.extra _ o)
    exact pad (a.inlineProof (carryActive g act)) (by decide)
  have t := h.map g
  rw [slotsMap] at t
  have l := carry g law
  rw [payloadMap] at l
  have r := writeAt t (carryValid g vp)
    (carryEdge g (pad (ap (O.refl p) vp) (by decide))) (carryCheck g ck) l c o room
  let b := max d (2^245)
  have sz := (Atoms.EqLogic.activeDepth A.head p E U).trans (by decide : _ ≤ 430)
  have ac := (Order.makePairs (Decide.Graph.carryPair i pair) E.succ 0).exE
    (q:=rename Fin.succ (Atoms.EqLogic.active A.head p E U)) (e:=b+320)
    (by rw [Line.rename_comp]; exact pad r (by unfold b; omega))
    (of_decide_eq_true rfl) (Order.room (by rw [depth_rename]; exact sz))
  have out := (Atoms.Equation.makeSet pair p p).exE (q:=Atoms.EqLogic.active A.head p E U) ac
    (of_decide_eq_true rfl) (Order.room sz)
  exact pad out (by unfold b; omega)

theorem write (h : Table Γ (test k) A.slots J U)
    (sp : Space Γ A.head X J) (paid : Receipt Γ)
    (O : Force.Preorder Γ A.head) (D : Foundation.Data Γ A.head)
    (vp : Pf Γ (Force.valid A.head p) 512)
    (space : Pf Γ (checkAt X W) 0) (mem : Pf Γ (.mem z W) 1536)
    (ck : Pf Γ (checkAt E z) 0) (law : Pf Γ (payload k A p z) d) :
    Pf Γ (memAt A.head p E U) (max d (2^245)+512) :=
  pad (Decide.childMember D vp (activate h sp paid O vp space mem ck law))
    (by unfold Force.T; omega)

end QuotientRows

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Power.Recode.Common
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSitePowerCommonWrite

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeHeadShortEarlier
section


/-! # A transition that is below every earlier value

The caller supplies one comparison on demand. Quantifying the
comparisons in forcing uses the two actual refinements from the index
and graph-entry implications. -/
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

private theorem rawLinkSlots {k : Nat} {σ : Fin k → Fin n} {C D : Fin n} (r x y : Fin k) :
    tr p C D σ (entry r x y) = tr p C D (three (σ r) (σ x) (σ y)) (entry 0 1 2) := by
  rw [show entry r x y = rename (three r x y) (entry 0 1 2) by rfl,
    reindex,SetArithmetic.three_map]

theorem linkSlots {k : Nat} {σ : Fin k → Fin n} (r x y : Fin k) :
    tr p w.carrier w.order σ (entry r x y) = Link w p (σ r) (σ x) (σ y) := rawLinkSlots r x y

theorem carryLink (j : Force.extend f Γ Δ) (l : Pf Γ (Link w p R s y) d) :
    Pf Δ (Link (w.map f) (f p) (f R) (f s) (f y)) d := by
  have g := carryAt j l
  rw [SetArithmetic.three_map] at g
  exact g

theorem belowLink (O : Force.Preorder Γ w) (vp : Pf Γ (Force.valid w p) 512)
    (vq : Pf Γ (Force.valid w q) 512) (qp : Pf Γ (edge w q p) (2^239))
    (l : Pf Γ (Link w p R s y) d) :
    Pf Γ (Link w q R s y) (max d (2^239) + 1500) := by
  have sm : depth (entry (0:Fin 3) 1 2) ≤ 140 := by decide +kernel
  exact pad (descend (a:=entry (0:Fin 3) 1 2) O .arrow sm vp vq qp l) (by omega)

/-- At any refinement, a single actual earlier entry receives a comparison. -/
def Earlier (Γ : List (HF.Formula n)) (w : Site n) (p i s B y : Fin n) (d : Nat)
    (edgeCost : Nat := 2^238+6) : Prop :=
  ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ q j z, Pf Δ (Force.valid (w.map f) q) 512 →
      Pf Δ (edge (w.map f) q (f p)) edgeCost →
      Pf Δ (memAt (w.map f) q j (f i)) (2^245) →
      Pf Δ (Link (w.map f) q (f s) j z) 0 →
      Pf Δ (Link (w.map f) q (f B) (f y) z) d

private def earlierF : HF.Formula 7 :=
  .all (.imp (.mem 0 2) (.all (.imp (entry 4 1 0) (entry 6 2 0))))

private theorem earlier {σ : Fin 7 → Fin n} (A : Foundation.Data Γ w)
    (O : Force.Preorder Γ w) (vp : Pf Γ (Force.valid w p) 512)
    (u : Earlier Γ w p (σ 1) (σ 2) (σ 4) (σ 0) d) :
    Pf Γ (tr p w.carrier w.order σ earlierF) (d+10+4+10+4) := by
  apply introEvery (by decide +kernel)
  intro m Δ f a j
  apply introAt _ (by decide +kernel)
  intro l Ξ g b r vr rp hit
  have h : Pf Ξ (memAt (w.map (g ∘ f)) r (g j) (g (f (σ 1)))) 0 := hit
  apply introEvery (by decide +kernel)
  intro o Θ α c z
  apply introAt _ (by decide +kernel)
  intro t Λ β v q vq qr got
  have ab := comp a b
  have cv := comp c v
  have all := comp ab cv
  have hp := carryValid all vp
  have hr := pad (carry cv vr) (by decide : 0 ≤ 512)
  have hq := pad vq (by decide : 0 ≤ 512)
  have qp := chainJoin (O.map all) hp hr hq qr (carry cv rp)
  have find := carryMem cv h
  have small := lower (A.map all) hr hq qr find
  rw [rawLinkSlots] at got ⊢
  exact u all q (β (α (g j))) (β z) hq (pad qp (by decide)) (pad small (by decide)) got

theorem issue (A : Foundation.Data Γ w) (O : Force.Preorder Γ w)
    (vp : Pf Γ (Force.valid w p) 512)
    (active : Pf Γ (memAt w p y U) d)
    (start : Pf Γ (Link w p B y t) d) (meet : Pf Γ (Link w p T i y) d)
    (past : Earlier Γ w p i s B y d) :
    Pf Γ (StepAt w p i s y U B T t) (max d (2^244)+4900) := by
  let σ : Fin 7 → Fin n := Fin.cases y (prefixArgs i s U B T t)
  have last : Pf Γ (tr p w.carrier w.order σ earlierF) (d+10+4+10+4) :=
    earlier (σ:=σ) A O vp past
  have r : Pf Γ (tr p w.carrier w.order σ (entry 5 1 0)) d := by
    rw [linkSlots (w:=w)]; exact meet
  have e : Pf Γ (tr p w.carrier w.order σ (entry 4 0 6)) d := by
    rw [linkSlots (w:=w)]; exact start
  have h : Pf Γ (tr p w.carrier w.order σ (.mem 0 3)) d := active
  have x := forceBoth (P:=entry 5 1 0) (S:=earlierF) A O vp
    (.inl .arrow) (.every .arrow) (by decide +kernel) r last
  have y := forceBoth (P:=entry 4 0 6) (S:=andF (entry 5 1 0) earlierF)
    A O vp (.inl .arrow) .arrow (by decide +kernel) e x
  exact pad (forceBoth (P:=.mem 0 3) (S:=andF (entry 4 0 6) (andF (entry 5 1 0) earlierF))
    A O vp (.inr ⟨0,3,rfl⟩) .arrow (by decide +kernel) h y) (by omega)

end Short
end Dependent.Transition
end Q5Bounds.Frontend.SetProof.HeadForcing
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeHeadShortEarlier

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeHeadShortMix
section


/-! # From a ground lower bound to the requested step

For a short history the cone F is the value set. Taking U to be
its check leaves activity certified by the row test T. The mix keeps
the distinguished first value t. Meet one row below that mix, then
compose its comparison with every comparison on the prefix. -/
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
variable {v F Z : Fin n}

/-- Transitivity of the comparison name B at a single condition. -/
def Composes (Γ : List (HF.Formula n)) (w : Site n) (B : Fin n) (d : Nat) : Prop :=
  ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ q x y z, Pf Δ (Force.valid (w.map f) q) 512 →
      Pf Δ (Link (w.map f) q (f B) x y) (max d (2^244)+1500) →
      Pf Δ (Link (w.map f) q (f B) y z) (max d (2^244)+1500) →
      Pf Δ (Link (w.map f) q (f B) x z) (max d (2^244)+2^246)

/-- Start with any checked index x and ground lower bound z projecting
to v. The requested row is met by an actual ground y below z. -/
def Meets (Γ : List (HF.Formula n)) (w : Site n) (I F B T κ : Fin n) (d : Nat) : Prop :=
  ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ x a v z Z, Pf Δ (.mem x (f I)) 24 → Pf Δ (checkAt a x) 24 →
      Pf Δ (Force.valid (w.map f) v) 512 → Pf Δ (.mem z (f F)) 512 →
      Pf Δ (cutF z (f κ) v) 512 → Pf Δ (checkAt Z z) 512 →
      ∀ {e : Nat}, (∀ {l} {Ξ : List (HF.Formula l)} {g : Fin m → Fin l}, Force.extend g Δ Ξ →
        ∀ q y b, Pf Ξ (Force.valid (w.map (g ∘ f)) q) 512 →
          Pf Ξ (edge (w.map (g ∘ f)) q (g v)) 512 →
          Pf Ξ (.mem y (g (f F))) 512 → Pf Ξ (checkAt b y) 512 →
          Pf Ξ (Link (w.map (g ∘ f)) q (g (f B)) b (g Z)) d →
          Pf Ξ (Link (w.map (g ∘ f)) q (g (f T)) (g a) b) d → Pf Ξ .bot e) →
      Pf Δ .bot (max d e + 2^244)

/-- The distinguished record in the mix pays for the edge to t, even
when the history has no ordinary entries. The cut must be exactly v. -/
def Mix (Γ : List (HF.Formula n)) (w : Site n) (p I X F B T t κ : Fin n) (d : Nat) : Prop :=
  ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ x a s v, Pf Δ (.mem x (f I)) 24 → Pf Δ (checkAt a x) 24 →
      Pf Δ (Force.valid (w.map f) v) 512 → Pf Δ (edge (w.map f) v (f p)) (2^239+18) →
      Pf Δ (History (w.map f) v a (f X) s) (2^247) →
      Pf Δ (GoodAt (w.map f) v a s (f X) (f B) (f T) (f t)) (2^247) →
      ∀ {e : Nat}, (∀ {l} {Ξ : List (HF.Formula l)} {g : Fin m → Fin l}, Force.extend g Δ Ξ →
        ∀ z Z, Pf Ξ (.mem z (g (f F))) 512 → Pf Ξ (cutF z (g (f κ)) (g v)) 512 →
          Pf Ξ (checkAt Z z) 512 → Pf Ξ (Link (w.map (g ∘ f)) (g v) (g (f B)) Z (g (f t))) d →
          Earlier Ξ (w.map (g ∘ f)) (g v) (g a) (g s) (g (f B)) Z d (2^238+12) →
          Pf Ξ .bot e) →
      Pf Δ .bot (max d e + 2^244)

theorem Composes.map (u : Composes Γ w B d) (j : Force.extend f Γ Δ) :
    Composes Δ (w.map f) (f B) d := fun k => u (comp j k)

theorem Composes.step (u : Composes Γ w B d) (A : Foundation.Data Γ w)
    (O : Force.Preorder Γ w) (vp : Pf Γ (Force.valid w p) 512)
    (vq : Pf Γ (Force.valid w q) 512) (qp : Pf Γ (edge w q p) 512)
    (value : Pf Γ (memAt w q y X) (2^245))
    (floor : Pf Γ (Link w p B z t) d) (hit : Pf Γ (Link w q T i y) d)
    (down : Pf Γ (Link w q B y z) d) (all : Earlier Γ w p i s B z d (2^238+12)) :
    Pf Γ (StepAt w q i s y X B T t) (max d (2^244)+2^246+4900) := by
  have start := belowLink O vp vq (pad qp (by decide)) floor
  have first := u (Force.sameContext Γ) q y z t vq (pad down (by omega)) (pad start (by omega))
  refine pad (issue (d:=max d (2^244)+2^246) A O vq
    (pad value (by omega)) first (pad hit (by omega)) ?_) (by omega)
  intro m Δ f j r x a vr rq idx cell
  have o := O.map j
  have vq' := carryValid j vq
  have rp := chainJoin o (carryValid j vp) vq' vr rq (carryEdge j qp)
  have right := all j r x a vr (pad rp (by decide)) idx cell
  have left := belowLink o vq' vr (pad rq (by decide)) (carryLink j down)
  exact u j r (f y) (f z) a vr (pad left (by omega)) (pad right (by omega))

theorem Mix.checked (u : Mix Γ w p I X F B T t κ d)
    (meet : Meets Γ w I F B T κ d) (trans : Composes Γ w B d)
    (A : Foundation.Data Γ w) (O : Force.Preorder Γ w) (E : Order.EqEnv Γ)
    (pair : Order.pairLaw n ∈ Γ) (zero : Pf Γ (ex (empty 0)) 512)
    (uniq : Decide.CheckUnique.Small Γ) (cy : Pf Γ (checkAt X F) 512) :
    CheckedMoves Γ w p I X X B T t (max d (2^244)+2^246+4900) := by
  intro m Δ f j x a s v hx ca vv pv sq pre e go
  refine pad (u (e:=max d e + 2^244) j x a s v hx ca vv pv sq pre ?_) (by omega)
  intro l Ξ g k z Z hz cut ck floor past
  have jk := comp j k
  have hv := carryValid k vv
  have ch := carryCheck k ca
  refine meet (e:=e) jk (g x) (g a) (g v) z Z (carry k hx) ch hv hz cut ck ?_
  intro o Θ α r q y b vq qp hy cb lt hit
  have jkr := comp jk r
  have kr := comp k r
  have b' := A.map jkr
  have act := Decide.Graph.realiseAt (w.map (α ∘ (g ∘ f))) q (E.map jkr)
    (carryPair jkr pair) (carry jkr zero) (uniq.map jkr) (carryCheck jkr cy) hy cb
  have value := pad (Decide.childMember b' vq act) (by decide : _ ≤ 2^245)
  have below := carryLink r floor
  have prev : Earlier Θ (w.map (α ∘ (g ∘ f))) (α (g v)) (α (g a)) (α (g s)) (α (g (f B)))
      (α Z) d (2^238+12) := by
    intro v Λ β i
    exact past (comp r i)
  have actv := carryValid r hv
  have step := Composes.step (p:=α (g v)) (q:=q) (s:=α (g s)) (i:=α (g a)) (t:=α (g (f t)))
    (X:=α (g (f X))) (T:=α (g (f T))) (z:=α Z) (y:=b)
    (trans.map jkr) b' (O.map jkr) actv vq qp
    value below hit lt prev
  exact go kr q b vq qp (pad value (by omega)) step

end Short
end Dependent.Transition
end Q5Bounds.Frontend.SetProof.HeadForcing
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeHeadShortMix

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeHeadShortDouble
section



/-! # The two dense alternatives for a member of a forced doubleton

Use the forward implication at the point obtained from the doubleton.
A denial of the first equality there forces the second. The reverse
implication supplies both canonical memberships by atomic regularity.
-/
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
open private Normal.Double.point Normal.Double.send Normal.Double.receive
  Normal.Double.eitherAt Normal.Double.carryBelow
  from Hub.CodeSiteRankPairReverse
open Decide (carryNotEq carryNotMem denyEq denyMem)
variable {v u r x c l : Fin n}
attribute [local irreducible] Q5Bounds.Choice.SetForcing.Atomic.translate

theorem splitMember (A : Foundation.Data Γ w) (O : Force.Preorder Γ w)
    (vp : Pf Γ (Force.valid w p) 512) (law : Pf Γ (doubleAt w p u v z) d)
    (mem : Pf Γ (memAt w p x z) h)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ q, Pf Δ (Force.valid (w.map f) q) 512 → Pf Δ (edge (w.map f) q (f p)) (2^240) →
        (Pf Δ (eqAt (w.map f) q (f x) (f u)) 512 ∨
         Pf Δ (eqAt (w.map f) q (f x) (f v)) 512) → Pf Δ .bot e) :
    Pf Γ .bot (max (max d h) (max e (2^245))+120) := by
  let Θ := memAt w p x z :: Γ
  have j : Force.extend id Γ Θ := Force.addContext _ _
  have inc : ∀ φ ∈ Γ, φ ∈ Θ := fun _ h => .tail _ h
  have step : Pf Θ .bot (max d (max e (2^245))+100) := by
    refine pad (Normal.Double.point (e:=max e (2^245)+60) x (O.map j)
      (vp.weaken inc) (law.weaken inc) ?_) (by omega)
    intro m Δ f k q vq qp fw _
    have jk := comp j k
    have B := A.map jk
    have hp := carryValid jk vp
    have h0 : Pf Θ (memAt w p x z) 0 := get List.mem_cons_self
    have hx := lower B hp vq qp (carryMem k h0)
    have c := Normal.Double.send (w:=w.map f) vq (pad (ap ((O.map jk).refl q) vq) (by decide))
      fw (pad hx (by decide))
    have neg : Pf Δ (Decide.notEq (w.map f) q (f x) (f u)) (e+10) := by
      refine Decide.belowI (σ:=two (f x) (f u)) (a:=.eq 0 1) (b:=.bot) (by decide) ?_
      intro l Ξ g i r vr rq xu
      rw [SetArithmetic.two_map] at xu
      have hq := carryValid i vq
      have hpi := carryValid i hp
      have hqp := carryEdge i qp
      have rp := chainJoin (O.map (comp jk i)) hpi hq vr rq hqp
      exact go (comp jk i) r vr (pad rp (by decide)) (.inl xu)
    have xv : Pf Δ (eqAt (w.map f) q (f x) (f v)) (max (2^245) (max e (2^245)+10)+5) :=
      Force.mp (σ:=three (f x) (f u) (f v)) (a:=Force.N (.eq 0 1)) (b:=.eq 0 2)
        (e:=max e (2^245)+10) (by decide) c (pad vq (by omega))
        (pad (ap ((O.map jk).refl q) vq) (by omega)) (pad neg (by omega))
    have t := Force.addContext Δ (eqAt (w.map f) q (f x) (f v))
    have hv := carryValid t vq
    have ht := carryEdge t qp
    have out := go (comp jk t) q hv
      (pad ht (by decide)) (.inr (get List.mem_cons_self))
    apply (xv.cut out).enlarge _ (by omega)
    have b := Atoms.EqLogic.eqDepth (w.map f) q (f x) (f v)
    simp only [price,depth,K]; omega
  apply (mem.cut step).enlarge _ (by omega)
  have m0 : depth (memAt w p x z) ≤ 86 := Atoms.Mem.memDepth w p x z
  simp only [price,depth,K]; omega

theorem hasMember (A : Foundation.Data Γ w) (O : Force.Preorder Γ w)
    (vp : Pf Γ (Force.valid w p) 512) (law : Pf Γ (doubleAt w p u v z) d)
    (which : x = u ∨ x = v) : Pf Γ (memAt w p x z) (max d (2^245)+500) := by
  unfold memAt
  refine pad (Decide.regular (d:=max d (2^245)+450) (σ:=two x z)
    A vp (.mem 0 1) (by decide) ?_) (by unfold Force.T; omega)
  intro m Δ f i q vq qp no
  rw [SetArithmetic.two_map] at no
  have l := Normal.Double.carryBelow i O vp vq (pad qp (by decide)) law
  refine pad (Normal.Double.point (e:=2^245+200) (f x) (O.map i) vq l ?_) (by omega)
  intro j Ξ g k s vs sq _ bw
  have ik := comp i k
  have B := A.map ik
  have yes : Pf Ξ (Normal.Double.eitherAt (w.map (g ∘ f)) s (g (f x)) (g (f u)) (g (f v)))
      (2^245+120) := by
    refine Decide.belowI (σ:=three (g (f x)) (g (f u)) (g (f v)))
      (a:=Force.N (.eq 0 1)) (b:=.eq 0 2) (d:=2^245+110) (by decide) ?_
    intro l Λ t a r vr rs denied
    rw [SetArithmetic.three_map] at denied ⊢
    have refl := ap ((B.map a).here.refl r (t (g (f x)))) vr
    rcases which with rfl | rfl
    · have bot := denyEq vr (ap ((O.map (comp ik a)).refl r) vr) denied refl
      let goal := eqAt ((w.map (g ∘ f)).map t) r (t (g (f x))) (t (g (f v)))
      change Pf Λ goal _
      apply (Order.extra (goal.imp .bot) bot).impI.classical.enlarge _ (by decide)
      have depth₀ := Atoms.EqLogic.eqDepth ((w.map (g ∘ f)).map t) r (t (g (f x))) (t (g (f v)))
      simp only [price,depth,K,goal]; omega
    · exact pad refl (by decide)
  have result := Normal.Double.receive (O.map ik) vs bw yes
  exact pad (denyMem vs sq (carryNotMem k no) result) (by decide)

end Inject
end Short
end Dependent.Transition
end Q5Bounds.Frontend.SetProof.HeadForcing
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeHeadShortDouble

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeHeadShortCover
section


/-! # Intersection and union of the two components of a forced pair -/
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
open private Normal.Double.carryBelow from Hub.CodeSiteRankPairReverse
open Decide (carryNotEq carryNotMem denyEq denyMem)
variable {v u r x c l : Fin n}
attribute [local irreducible] Q5Bounds.Choice.SetForcing.Atomic.translate

theorem dropDouble (k : Force.extend f Γ Δ) {q : Fin m}
    (O : Force.Preorder Γ w) (vp : Pf Γ (Force.valid w p) 512)
    (vq : Pf Δ (Force.valid (w.map f) q) 512)
    (qp : Pf Δ (edge (w.map f) q (f p)) e)
    (h : Pf Γ (doubleAt w p u v z) d) :
    Pf Δ (doubleAt (w.map f) q (f u) (f v) (f z)) (max d (max e (2^239))+210) := by
  let Φ := edge (w.map f) q (f p)
  have i : Force.extend f Γ (Φ :: Δ) := fun _ h => .tail _ (k _ h)
  have ans := Normal.Double.carryBelow i O vp (Order.extra Φ vq) (get List.mem_cons_self) h
  apply (qp.cut ans).enlarge _ (by omega)
  have sm : depth (doubleAt (w.map f) q (f u) (f v) (f z)) ≤ 640 :=
    (Source.Forcing.Realize.Critical.forceDepth (doubleton (0:Fin 3) 1 2) q
      (f w.carrier) (f w.order) (three (f u) (f v) (f z))).trans (by decide +kernel)
  have h : depth Φ ≤ 100 := by unfold Φ edge entry; simp only [GraphKit.depth_ex,GraphKit.depth_and,depth]; exact of_decide_eq_true rfl
  simp only [price,depth,K, show edge (w.map f) q (f p) = Φ from rfl]
  omega

theorem flipEq (A : Foundation.Data Γ w) (vp : Pf Γ (Force.valid w p) 512)
    (eq : Pf Γ (eqAt w p x y) d) : Pf Γ (eqAt w p y x) (max d (2^244)+4) := by
  have j := Force.addContext Γ (eqAt w p x y)
  have v := carryValid j vp
  have h := (A.map j).symmetry (x:=x) (y:=y) v (get List.mem_cons_self)
  apply (eq.cut h).enlarge _ (by unfold Force.T; omega)
  have l := Atoms.EqLogic.eqDepth w p x y
  have r := Atoms.EqLogic.eqDepth w p y x
  change max (max K (price ((eqAt w p x y).imp (eqAt w p y x)))) K ≤ K
  simp only [K,price,depth]; omega

/-- Every member of a Kuratowski pair contains the left coordinate. -/
theorem common (A : Foundation.Data Γ w) (O : Force.Preorder Γ w)
    (vp : Pf Γ (Force.valid w p) 512) (law : Pf Γ (doubleAt w p u v z) d)
    (mem : Pf Γ (memAt w p x z) d) (a : Pf Γ (memAt w p y u) d)
    (b : Pf Γ (memAt w p y v) d) :
    Pf Γ (memAt w p y x) (max d (2^245)+1000) := by
  unfold memAt
  refine pad (Decide.regular (d:=max d (2^245)+940) (σ:=two y x)
    A vp (.mem 0 1) (by decide) ?_) (by unfold Force.T; omega)
  intro m Δ f i q vq qp no
  rw [SetArithmetic.two_map] at no
  have outer := Normal.Double.carryBelow i O vp vq (pad qp (by decide)) law
  have c := lower (A.map i) (carryValid i vp) vq qp (carryMem i mem)
  refine pad (splitMember (e:=max d (2^245)+800)
    (A.map i) (O.map i) vq outer c ?_) (by unfold Force.T; omega)
  intro l Ξ g j r vr rq split
  have ij := comp i j
  have U := A.map ij
  have hq := carryValid j vq
  have hqp := carryEdge j qp
  have rp := chainJoin (O.map ij) (carryValid ij vp) hq vr rq hqp
  have use {t : Fin n} (a' : Pf Γ (memAt w p y t) d)
      (et : Pf Ξ (eqAt (w.map (g ∘ f)) r (g (f x)) (g (f t))) 512) := by
    have h := lower U (carryValid ij vp) vr rp (carryMem ij a')
    have yes := Decide.transport U vr (ap (U.here.refl _ _) vr) (U.symmetry vr et) h
    exact pad (denyMem vr rq (carryNotMem j no) yes)
      (show _ ≤ max d (2^245)+800 by unfold Force.T; omega)
  exact split.elim (use a) (use b)

theorem singleton (A : Foundation.Data Γ w) (O : Force.Preorder Γ w)
    (vp : Pf Γ (Force.valid w p) 512) (law : Pf Γ (doubleAt w p u u z) d)
    (mem : Pf Γ (memAt w p x z) h) : Pf Γ (eqAt w p x u) (max (max d h) (2^245)+560) := by
  unfold eqAt
  refine pad (Decide.regular (d:=max (max d h) (2^245)+500) (σ:=two x u)
    A vp (.eq 0 1) (by decide) ?_) (by unfold Force.T; omega)
  intro m Δ f i q vq qp no
  rw [SetArithmetic.two_map] at no
  have law' := Normal.Double.carryBelow i O vp vq (pad qp (by decide)) law
  have c := lower (A.map i) (carryValid i vp) vq qp (carryMem i mem)
  refine pad (splitMember (e:=2^241)
    (A.map i) (O.map i) vq law' c ?_) (by unfold Force.T; omega)
  intro l Ξ g j r vr rq split
  exact pad (denyEq vr rq (carryNotEq j no) (split.elim id id)) (by decide)

/-- Every possible second coordinate belongs to the inner doubleton.
For the singleton alternative, first identify it with the left
coordinate, which itself belongs to that doubleton. -/
theorem covered (A : Foundation.Data Γ w) (O : Force.Preorder Γ w)
    (vp : Pf Γ (Force.valid w p) 512) (law : Pf Γ (doubleAt w p u v z) d)
    (one : Pf Γ (doubleAt w p a a u) d) (both : Pf Γ (doubleAt w p a b v) d)
    (mem : Pf Γ (memAt w p x z) d) (h : Pf Γ (memAt w p y x) d) :
    Pf Γ (memAt w p y v) (max d (2^245)+3000) := by
  unfold memAt
  refine pad (Decide.regular (d:=max d (2^245)+2900) (σ:=two y v)
    A vp (.mem 0 1) (by decide) ?_) (by unfold Force.T; omega)
  intro m Δ f i q vq qp no
  rw [SetArithmetic.two_map] at no
  have outer := Normal.Double.carryBelow i O vp vq (pad qp (by decide)) law
  have c := lower (A.map i) (carryValid i vp) vq qp (carryMem i mem)
  refine pad (splitMember (e:=max d (2^245)+2700)
    (A.map i) (O.map i) vq outer c ?_) (by unfold Force.T; omega)
  intro l Ξ g j r vr rq split
  have ij := comp i j
  have U := A.map ij
  have J := O.map ij
  have hq := carryValid j vq
  have hqp := carryEdge j qp
  have hp := carryValid ij vp
  have rp := chainJoin J hp hq vr rq hqp
  have mem' := lower U hp vr rp (carryMem ij h)
  have refl := ap (U.here.refl r (g (f y))) vr
  have deny := carryNotMem j no
  rcases split with eq | eq
  · have yes := Decide.transport U vr refl eq mem'
    have one' := dropDouble ij O vp vr rp one
    have same := pad (singleton U J vr one' yes)
      (show _ ≤ max d (2^245)+1500 by unfold Force.T; omega)
    have left := hasMember A O vp both (.inl rfl)
    have left' := pad (lower U hp vr rp (carryMem ij left))
      (show _ ≤ max d (2^245)+520 by unfold Force.T; omega)
    have rev := pad (flipEq U vr same) (show _ ≤ max d (2^245)+1520 by omega)
    have result := Decide.transport U vr rev (ap (U.here.refl _ _) vr) left'
    exact pad (denyMem vr rq deny result) (by unfold Force.T; omega)
  · exact pad (denyMem vr rq deny (Decide.transport U vr refl eq mem')) (by unfold Force.T; omega)

end Inject
end Short
end Dependent.Transition
end Q5Bounds.Frontend.SetProof.HeadForcing
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeHeadShortCover

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeHeadShortProjection
section


/-! # The two projections of a forced Kuratowski pair -/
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

/-- The first coordinates have already been identified. One
second coordinate belongs to the other's doubleton, and conversely. -/
private theorem last (A : Foundation.Data Γ w) (O : Force.Preorder Γ w)
    (vp : Pf Γ (Force.valid w p) 512)
    (first : Pf Γ (eqAt w p x a) (2^248+20000))
    (hx : Pf Γ (doubleAt w p x y v) (2^248+20000))
    (ha : Pf Γ (doubleAt w p a b u) (2^248+20000))
    (hy : Pf Γ (memAt w p y u) (2^248+20000))
    (hb : Pf Γ (memAt w p b v) (2^248+20000)) :
    Pf Γ (eqAt w p y b) (2^248+30000) := by
  unfold eqAt
  refine pad (Decide.regular (d:=2^248+29000) (σ:=two y b) A vp (.eq 0 1) (by decide) ?_) (by decide)
  intro m Δ f i q vq qp no
  rw [SetArithmetic.two_map] at no
  have l := dropDouble i O vp vq qp ha
  have m' := lower (A.map i) (carryValid i vp) vq qp (carryMem i hy)
  refine pad (splitMember (e:=2^248+28000) (A.map i) (O.map i) vq l m' ?_) (by decide)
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
    refine pad (splitMember (e:=2^248+26000) B op vr l' m'' ?_) (by decide)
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
  one : Pf Γ (doubleAt w p x x s) (2^248+1000)
  both : Pf Γ (doubleAt w p x y t) (2^248+1000)
  outer : Pf Γ (doubleAt w p s t z) (2^248+1000)

theorem Parts.into (A : Foundation.Data Γ w) (O : Force.Preorder Γ w)
    (vp : Pf Γ (Force.valid w p) 512)
    (left : Parts Γ w p x y z s t) (right : Parts Γ w p a b z u v) :
    Pf Γ (memAt w p y v) (2^248+20000) := by
  have mem := hasMember A O vp left.outer (.inr rfl)
  have hit := hasMember A O vp left.both (.inr rfl)
  exact pad (covered (d:=2^248+1600) A O vp (pad right.outer (by decide))
    (pad right.one (by decide)) (pad right.both (by decide))
    (pad mem (by decide)) (pad hit (by decide))) (by decide)

/-- A common outer name gives both coordinate equalities. -/
theorem unique (A : Foundation.Data Γ w) (O : Force.Preorder Γ w)
    (vp : Pf Γ (Force.valid w p) 512)
    (left : Parts Γ w p x y z s t) (right : Parts Γ w p a b z u v) :
    Pf Γ (eqAt w p x a) (2^248+30000) ∧ Pf Γ (eqAt w p y b) (2^248+30000) := by
  have mem := hasMember A O vp right.outer (.inl rfl)
  have aa := hasMember A O vp left.one (.inl rfl)
  have ab := hasMember A O vp left.both (.inl rfl)
  have hit := common (d:=2^248+1600) A O vp (pad left.outer (by decide))
    (pad mem (by decide)) (pad aa (by decide)) (pad ab (by decide))
  have first := pad (singleton A O vp right.one hit) (show _ ≤ 2^248+20000 by decide)
  exact ⟨pad first (by decide),last A O vp first (pad left.both (by decide))
    (pad right.both (by decide)) (Parts.into A O vp left right) (Parts.into A O vp right left)⟩

end Inject
end Short
end Dependent.Transition
end Q5Bounds.Frontend.SetProof.HeadForcing
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeHeadShortProjection

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeHeadShortChecked
section


/-! # Checked pair names at the actual tag condition

Use the two contributions of the outer check for the two inner
doubletons. This avoids choosing a canonical implementation of names. -/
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

open Atoms.Equation (openOne)
open Order.Compose (Hit)
open Decide.Graph (withContribution)
open GraphKit (depth_rename)
open private Line.rename_comp from Hub.ClassCost

theorem pairSize (w : Site n) (p a b c : Fin n) : depth (pairAt w p a b c) ≤ 256 :=
  (Source.Forcing.Realize.Critical.forceDepth (ordered (0:Fin 3) 1 2)
    p w.carrier w.order (three a b c)).trans (by decide +kernel)

theorem pairRename (f : Fin n → Fin m) : rename f (pairAt w p a b c) =
    pairAt (w.map f) (f p) (f a) (f b) (f c) := by
  unfold pairAt tr
  rw [Hierarchy.FirstHead.renameAtomic,SetArithmetic.three_map]
  rfl

attribute [local irreducible] Q5Bounds.Choice.SetForcing.Atomic.translate

private def core : HF.Formula 5 :=
  andF (doubleton 2 2 1) (andF (doubleton 2 3 0) (doubleton 1 0 4))

private abbrev doubleBudget := 2^247+2^246+2^245+20000

private theorem fromParts (A : Foundation.Data Γ w) (O : Force.Preorder Γ w)
    (vp : Pf Γ (Force.valid w p) 512)
    (one : Pf Γ (doubleAt w p x x s) (doubleBudget)) (both : Pf Γ (doubleAt w p x y t) (doubleBudget))
    (outer : Pf Γ (doubleAt w p s t z) (doubleBudget)) :
    Pf Γ (pairAt w p x y z) (doubleBudget+6200) := by
  let vec : Fin 5 → Fin n := Fin.cases t (Fin.cases s (three x y z))
  have h₁ : Pf Γ (tr p w.carrier w.order vec (doubleton 2 2 1)) (doubleBudget) := by
    rw [indexDouble (w:=w)]
    exact one
  have h₂ : Pf Γ (tr p w.carrier w.order vec (doubleton 2 3 0)) (doubleBudget) := by
    rw [indexDouble (w:=w)]
    exact both
  have h₃ : Pf Γ (tr p w.carrier w.order vec (doubleton 1 0 4)) (doubleBudget) := by
    rw [indexDouble (w:=w)]
    exact outer
  have tail := forceBoth (P:=doubleton (2:Fin 5) 3 0) (S:=doubleton 1 0 4)
    A O vp (.inl (.every .arrow)) (.every .arrow) (by decide +kernel) h₂ h₃
  have v := forceBoth (P:=doubleton (2:Fin 5) 2 1)
    (S:=andF (doubleton 2 3 0) (doubleton 1 0 4)) A O vp
    (.inl (.every .arrow)) .arrow (by decide +kernel) h₁ tail
  have a := forceEx (φ:=core) (σ:=Fin.cases s (three x y z)) (i:=t)
    O vp .arrow (by decide +kernel) v
  change Pf Γ (tr p w.carrier w.order (three x y z) (ex (ex core))) _
  have b := forceEx (φ:=ex core) (σ:=three x y z) (i:=s)
    O vp .arrow (by decide +kernel) a
  exact pad b (by decide)

private theorem fromDoubleChecks (A : Foundation.Data Γ w) (E : Order.EqEnv Γ)
    (O : Force.Preorder Γ w) (pair : Order.pairLaw n ∈ Γ)
    (zero : Pf Γ (ex (empty 0)) 512) (uniq : Decide.CheckUnique.Small Γ)
    (vp : Pf Γ (Force.valid w p) 512)
    (ca : Pf Γ (checkAt a i) 512) (cb : Pf Γ (checkAt b x) 512)
    (cc : Pf Γ (checkAt c r) 512)
    (one : Pf Γ (doubleton i i s) 48) (both : Pf Γ (doubleton i x t) 48)
    (outer : Pf Γ (doubleton s t r) 48)
    : Pf Γ (pairAt w p a b c) (doubleBudget+6400) := by
  have room := Order.room ((pairSize w p a b c).trans (by decide))
  refine pad (withContribution (d:=doubleBudget+6304) cc (pad (E.leftMem outer) (by decide))
    room ?_) (by decide)
  intro m Δ f j S cs _
  rw [pairRename]
  have room' := Order.room ((pairSize (w.map f) (f p) (f a) (f b) (f c)).trans (by decide))
  refine pad (withContribution (d:=doubleBudget+6208) (carryCheck j cc)
    (pad (carry j (E.rightMem outer)) (by decide)) room' ?_) (by decide)
  intro l Θ g k T ct _
  rw [pairRename]
  have jk := comp j k
  have checked {y z d a b c : Fin l} :=
    checkedDoubleTight (i:=y) (x:=z) (s:=d) (a:=a) (b:=b) (c:=c)
      (A.map jk) (E.map jk) (carryPair jk pair) (carry jk zero)
      (uniq.map jk) (carryValid jk vp)
  have ca' := carryCheck jk ca
  have cs' := carryCheck k cs
  have dl := checked ca' ca' cs' (carry jk one)
  have dr := checked ca' (carryCheck jk cb) ct (carry jk both)
  have dz := checked cs' ct (carryCheck jk cc) (carry jk outer)
  have vq := carryValid jk vp
  exact pad (fromParts (w:=w.map (g ∘ f)) (A.map jk) (O.map jk) vq dl dr dz) (by decide)

/-- The check of a ground Kuratowski pair realizes the ordered pair of its checks. -/
theorem checkPairTight (A : Foundation.Data Γ w) (E : Order.EqEnv Γ)
    (O : Force.Preorder Γ w) (pair : Order.pairLaw n ∈ Γ)
    (zero : Pf Γ (ex (empty 0)) 512) (uniq : Decide.CheckUnique.Small Γ)
    (vp : Pf Γ (Force.valid w p) 512)
    (ca : Pf Γ (checkAt a i) 512) (cb : Pf Γ (checkAt b x) 512)
    (cc : Pf Γ (checkAt c r) 512) (ord : Pf Γ (ordered i x r) 24)
    : Pf Γ (pairAt w p a b c) (doubleBudget+6500) := by
  have sm := (pairSize w p a b c).trans (by decide : _ ≤ 256)
  unfold ordered at ord
  refine pad (openOne (e:=doubleBudget+6448) ord (of_decide_eq_true rfl) sm ?_) (by decide)
  intro Δ j first
  refine pad (openOne (e:=doubleBudget+6400) first (of_decide_eq_true rfl)
    ((depth_rename ..).le.trans sm) ?_) (by decide)
  intro Θ k second
  rw [Line.rename_comp,pairRename]
  have jk := comp j k
  have h := Hit.mk second (of_decide_eq_true rfl)
  exact fromDoubleChecks (s:=1) (t:=0) (A.map jk) (E.map jk) (O.map jk)
    (carryPair jk pair) (carry jk zero) (uniq.map jk) (carryValid jk vp)
    (carryCheck jk ca) (carryCheck jk cb) (carryCheck jk cc)
    (pad h.left.pf (by decide)) h.right.left.pf h.right.right.pf

theorem checkPair (A : Foundation.Data Γ w) (E : Order.EqEnv Γ)
    (O : Force.Preorder Γ w) (pair : Order.pairLaw n ∈ Γ)
    (zero : Pf Γ (ex (empty 0)) 512) (uniq : Decide.CheckUnique.Small Γ)
    (vp : Pf Γ (Force.valid w p) 512)
    (ca : Pf Γ (checkAt a i) 512) (cb : Pf Γ (checkAt b x) 512)
    (cc : Pf Γ (checkAt c r) 512) (ord : Pf Γ (ordered i x r) 24)
    : Pf Γ (pairAt w p a b c) (2^248+6500) :=
  pad (checkPairTight A E O pair zero uniq vp ca cb cc ord) (by decide)

end Inject
end Short
end Dependent.Transition
end Q5Bounds.Frontend.SetProof.HeadForcing
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeHeadShortChecked

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeHeadShortInject
section


/-! # Dense reading of equal ordered pairs -/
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

open private Normal.Pair.extract from Hub.CodeSiteRankPairReverse

theorem unpack (O : Force.Preorder Γ w) (vp : Pf Γ (Force.valid w p) 512)
    (pair : Pf Γ (pairAt w p x y z) d)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ q u v, Pf Δ (Force.valid (w.map f) q) 512 → Pf Δ (edge (w.map f) q (f p)) 512 →
      Pf Δ (doubleAt (w.map f) q (f x) (f x) u) (2^248) →
      Pf Δ (doubleAt (w.map f) q (f x) (f y) v) (2^248) →
      Pf Δ (doubleAt (w.map f) q u v (f z)) (2^248) → Pf Δ .bot e) :
    Pf Γ .bot (max d (max e (2^240))+120) := by
  have k := Force.addContext Γ (pairAt w p x y z)
  have step : Pf (pairAt w p x y z :: Γ) .bot (max e (2^240)+100) := by
    have v := carryValid k vp
    refine pad (Normal.Pair.extract (e:=max e (2^240)+8) (u:=x) (v:=y) (z:=z)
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

theorem inject (A : Foundation.Data Γ w) (O : Force.Preorder Γ w)
    (vp : Pf Γ (Force.valid w p) 512)
    (left : Pf Γ (pairAt w p x y z) d) (right : Pf Γ (pairAt w p a b z) h)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ q, Pf Δ (Force.valid (w.map f) q) 512 → Pf Δ (edge (w.map f) q (f p)) (2^238+6) →
      Pf Δ (eqAt (w.map f) q (f x) (f a)) (2^248+30000) →
      Pf Δ (eqAt (w.map f) q (f y) (f b)) (2^248+30000) → Pf Δ .bot e) :
    Pf Γ .bot (max (max d h) (max e (2^240))+510) := by
  refine pad (unpack (e:=max h (max e (2^240))+380) O vp left ?_) (by omega)
  intro m Δ f j q s t vq qp one both outer
  have r' := carry j right
  rw [pairRename] at r'
  have down := pairBelow (O.map j) (carryValid j vp) vq (pad qp (by decide)) r'
  refine pad (unpack (e:=e) (O.map j) vq down ?_) (by omega)
  intro l Ξ g k r u v vr rq l' m' t'
  have jk := comp j k
  have op := O.map jk
  have q' := carryValid k vq
  have pq' := carryEdge k qp
  have rp := chainJoin op (carryValid jk vp) q' vr rq pq'
  have one' := dropDouble k (O.map j) vq vr rq one
  have both' := dropDouble k (O.map j) vq vr rq both
  have outer' := dropDouble k (O.map j) vq vr rq outer
  have h1 : Parts Ξ (w.map (g ∘ f)) r (g (f x)) (g (f y)) (g (f z)) (g s) (g t) :=
    ⟨pad one' (by decide),pad both' (by decide),pad outer' (by decide)⟩
  have h2 : Parts Ξ (w.map (g ∘ f)) r (g (f a)) (g (f b)) (g (f z)) u v :=
    ⟨pad l' (by decide),pad m' (by decide),pad t' (by decide)⟩
  obtain ⟨lq,rq'⟩ := unique (A.map jk) op vr h1 h2
  exact go jk r vr (pad rp (by decide)) lq rq'
end Inject
end Short
end Dependent.Transition
end Q5Bounds.Frontend.SetProof.HeadForcing
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeHeadShortInject

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeHeadShortTag
section


/-! # Ground data for the two singleton-tagged names

An entry is published at its head by checking only the ground pair,
then using its activation. The comparison test records what happens
to every common extension in the larger order. -/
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

structure Rules (Γ : List (HF.Formula n)) (w : Site n) : Prop where
  A : Foundation.Data Γ w
  O : Force.Preorder Γ w
  E : Order.EqEnv Γ
  pair : Order.pairLaw n ∈ Γ
  zero : Pf Γ (ex (empty 0)) 512
  uniq : Decide.CheckUnique.Small Γ
  checks : Checks Γ

theorem Rules.map (C : Rules Γ w) (j : Force.extend f Γ Δ) : Rules Δ (w.map f) :=
  ⟨C.A.map j,C.O.map j,C.E.map j,carryPair j C.pair,carry j C.zero,Decide.CheckUnique.Small.map C.uniq j,C.checks.map j⟩

/-- The tag is witnessed by the activated check of the actual ordered pair. -/
def Posts (Γ : List (HF.Formula n)) (w : Site n) (p R x y : Fin n) : Prop :=
  ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ r c, Pf Δ (ordered (f x) (f y) r) 0 → Pf Δ (checkAt c r) 0 →
    Pf Δ (Atoms.EqLogic.active (w.map f) (f p) c (f R)) (2^248 + 2^247)

theorem Posts.link (post : Posts Γ w p R x y) (C : Rules Γ w)
    (vp : Pf Γ (Force.valid w p) 512) (ca : Pf Γ (checkAt a x) 512)
    (cb : Pf Γ (checkAt b y) 512) : Pf Γ (Link w p R a b) (2^249) := by
  have sz : depth (Link w p R a b) ≤ 256 :=
    (Source.Forcing.Realize.Critical.forceDepth (entry (0:Fin 3) 1 2) p
      w.carrier w.order (three R a b)).trans (by decide +kernel)
  refine pad (Atoms.Equation.openOne (e:=2^249-48) (Order.makePairs C.pair x y)
    (of_decide_eq_true rfl) sz ?_) (by decide)
  intro Δ j pr
  refine pad (withCheck (d:=2^249-96) (C.checks.map j) 0
    (Order.room ((depth_rename ..).le.trans (sz.trans (by decide)))) ?_) (by decide)
  intro l Θ g k c cc
  rw [Line.rename_comp]
  unfold Link tr
  rw [Hierarchy.FirstHead.renameAtomic,SetArithmetic.three_map]
  have jk := comp j k
  have v := carryValid jk vp
  have pair : Pf Θ (ordered (g x.succ) (g y.succ) (g 0)) 0 := carry k pr
  have u := post jk (g 0) c pair cc
  have D := C.map jk
  have checked := Inject.checkPair D.A D.E D.O D.pair D.zero D.uniq v
    (carryCheck jk ca) (carryCheck jk cb) (pad cc (by decide)) (pad pair (by decide))
  exact pad (Transition.link D.A D.O v checked (Decide.childMember D.A v u)) (by decide)

/-- The lower condition lies below the projection of the listed value. -/
def Admits (Γ : List (HF.Formula n)) (w : Site n) (κ p x : Fin n) (d : Nat) : Prop :=
  ∃ v, Pf Γ (cutF x κ v) 512 ∧ Pf Γ (Force.valid w v) 512 ∧ Pf Γ (edge w p v) d

structure Arc (Γ : List (HF.Formula n)) (w W : Site n) (F κ p x y : Fin n) (d : Nat) : Prop where
  left : Pf Γ (.mem x F) 512
  right : Pf Γ (.mem y F) 512
  first : Admits Γ w κ p x d
  second : Admits Γ w κ p y d
  below : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ r, Pf Δ (Force.valid (W.map f) r) 512 → Pf Δ (edge (W.map f) r (f x)) 512 →
    Pf Δ (edge (W.map f) r (f p)) 512 → Pf Δ (edge (W.map f) r (f y)) d

theorem Admits.map (u : Admits Γ w κ p x d) (j : Force.extend f Γ Δ) :
    Admits Δ (w.map f) (f κ) (f p) (f x) d := by
  obtain ⟨v,c,h,e⟩ := u
  have c' := carry j c
  rw [Order.Compose.renCut] at c'
  exact ⟨f v,c',carryValid j h,carryEdge j e⟩

theorem Arc.map (u : Arc Γ w W F κ p x y d) (j : Force.extend f Γ Δ) :
    Arc Δ (w.map f) (W.map f) (f F) (f κ) (f p) (f x) (f y) d :=
  ⟨carry j u.left,carry j u.right,u.first.map j,u.second.map j,fun k => u.below (comp j k)⟩

def Write (Γ : List (HF.Formula n)) (w W : Site n) (F κ B : Fin n) : Prop :=
  ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ p x y, Pf Δ (Force.valid (w.map f) p) 512 →
      Arc Δ (w.map f) (W.map f) (f F) (f κ) p x y (2^248+1000000) →
      Posts Δ (w.map f) p (f B) x y
end Short
end Dependent.Transition
end Q5Bounds.Frontend.SetProof.HeadForcing
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeHeadShortTag

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSitePowerCommonPublish
section



/-! Publishing relation entries using a freshly checked pair, in the
actual table with both ground coordinates shared by the pair law. -/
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

theorem Relation.activeCode (h : Relation Γ A k I U) (paid : Receipt Γ)
    (O : Force.Preorder Γ A.head) (vp : Pf Γ (Force.valid A.head p) 512)
    (hi : Pf Γ (.mem i I) 512) (hx : Pf Γ (Force.valid A.w x) 512)
    (pair : Pf Γ (op i x z) 0) (cc : Pf Γ (checkAt c z) 0)
    (law : Pf Γ (payload k A p z) d) :
    Pf Γ (Atoms.EqLogic.active A.head p c U) (max d (2^245)+460) := by
  obtain ⟨L,V,H,Y,space,tab⟩ := h
  have bound : Pf Γ (.mem z L) 1536 := by
    let M := HF.Formula.mem i I
    let J := HF.Formula.mem x A.w.carrier
    have ext : Force.extend id Γ (J :: M :: Γ) :=
      Atoms.EqLogic.keep (fun _ h => .tail _ (.tail _ h))
    have u := space.pairs ext i x z
      (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
      (pad (Order.extra J (Order.extra M pair)) (by decide))
    exact (u.inlineProof (Order.extra M hx)).inlineProof hi
  exact activate tab space.tags paid O vp space.checked bound cc law

theorem Relation.publish (h : Relation Γ A k I U) (paid : Receipt Γ)
    (O : Force.Preorder Γ A.head) (D : Foundation.Data Γ A.head)
    (vp : Pf Γ (Force.valid A.head p) 512)
    (hi : Pf Γ (.mem i I) 512) (hx : Pf Γ (Force.valid A.w x) 512)
    (ca : Pf Γ (checkAt a i) 512) (cb : Pf Γ (checkAt b x) 512)
    (law : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m},
      Force.extend f Γ Δ → ∀ z, Pf Δ (op (f i) (f x) z) 0 →
      Pf Δ (payload k (A.map f) (f p) z) d) :
    Pf Γ (Link A.head p U a b) (max d (2^247+2^246+2^245+30000)+2000) := by
  have sz : depth (Link A.head p U a b) ≤ 256 :=
    (Source.Forcing.Realize.Critical.forceDepth (entry (0:Fin 3) 1 2) p
      A.head.carrier A.head.order (three U a b)).trans (by decide +kernel)
  let budget := max d (2^247+2^246+2^245+30000)
  refine pad (openOne (e:=budget+1800) (Order.makePairs paid.basis.pair i x)
    (of_decide_eq_true rfl) sz ?_) (by unfold budget; omega)
  intro Δ j pr
  refine pad (withCheck (d:=budget+1600) (paid.checks.map j) 0
    (Order.room ((depth_rename ..).le.trans (sz.trans (by decide)))) ?_) (by omega)
  intro l Θ g u c cc
  rw [Line.rename_comp]
  unfold Link tr
  rw [renameAtomic,SetArithmetic.three_map]
  have ju := comp j u
  have v := carryValid ju vp
  have pair : Pf Θ (op (g i.succ) (g x.succ) (g 0)) 0 := carry u pr
  have p' := paid.map ju
  have chk := checkPairTight (D.map ju) p'.basis.ords.ground.equality (O.map ju)
    p'.basis.pair p'.zero p'.basis.unique v (carryCheck ju ca) (carryCheck ju cb)
    (pad cc (by decide)) (pad pair (by decide))
  have pp := pad chk (by decide : _ ≤ 2^247+2^246+2^245+30000)
  have use := (h.map ju).activeCode p' (O.map ju) v (carry ju hi)
    (carryValid ju hx) pair cc (law ju (g 0) pair)
  exact pad (link (D.map ju) (O.map ju) v pp (Decide.childMember (D.map ju) v use))
    (by unfold budget Force.T; omega)

end QuotientRows

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Power.Recode.Common
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSitePowerCommonPublish

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSitePowerCommonTags
section



/-! The actual arc and decision tests as formulas in a ground row. -/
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
variable {A : Args n} {k : Kind} {I : Fin n}
open GraphCollect.Assemble.Gap.Early.Index.DC.First
open HeadForcing.Dependent (Link)
open HeadForcing.Dependent.Transition (link)
open HeadForcing.Dependent.Transition.Short (Admits Arc)
open HeadForcing.Dependent.Transition.Short.Inject (checkPairTight)
open Atoms.Equation (openOne)
attribute [local irreducible] Q5Bounds.Choice.SetForcing.Atomic.translate checkAt

theorem payloadSize (k : Kind) (A : Args n) (p z : Fin n) :
    depth (payload k A p z) ≤ 430 := by
  let src : Args 11 := ⟨2,3,4,⟨5,6,7⟩,8,9,10⟩
  let j : Fin 11 → Fin n := Fin.cases p (Fin.cases z A.slots)
  have h := depth_rename j (payload k src 0 1)
  rw [payloadMap] at h
  exact h.le.trans (by cases k <;> decide +kernel)

private theorem toActive (hx : Pf Γ (Force.valid A.w x) 512)
    (u : Admits Γ A.head A.θ p x d) : Goal Γ (activeAt A p x) (max d 512+84) := by
  obtain ⟨v,cut,m,e⟩ := u
  have f : Goal Γ (feeds A p x) (max d 512+60) := by
    unfold feeds
    refine Goal.witness (d:=max d 512+48) v ?_
    simp only [Line.rename_and,Order.Compose.renCut]
    exact ((done cut).leftRight ((done m).leftRight (done e))).raise (by omega)
  unfold activeAt
  exact ((done hx).leftRight f).raise (by omega)

theorem activePayload (hx : Pf Γ (Force.valid A.w x) 512)
    (u : Admits Γ A.head A.θ p x d) :
    Pf Γ (payload .member A p x) (max d 512+84) :=
  toActive hx u (payloadSize .member A p x)

private theorem belowMap (f : Fin n → Fin m) :
    rename f (belowAt A p z i x) = belowAt (A.map f) (f p) (f z) (f i) (f x) := by
  simp only [belowAt,Line.rename_and,activeAt,feedsMap,coversMap]
  rfl

theorem arcPayload (h : Arc Γ A.head A.w A.w.carrier A.θ p i x d)
    (pair : Pf Γ (op i x z) 0) :
    Pf Γ (payload .below A p z) (max d 512+180) := by
  let W := A.w.map Fin.succ
  let Δ := edge W 0 p.succ :: edge W 0 i.succ :: Force.valid W 0 :: Γ.map (rename Fin.succ)
  have u : Force.extend Fin.succ Γ Δ := fun _ k =>
    .tail _ (.tail _ (.tail _ (List.mem_map_of_mem k)))
  have c : Goal Γ (covers A.w i p x) (d+10) :=
    (done (h.below u 0 (get (.tail _ (.tail _ List.mem_cons_self)))
      (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self))).imp.imp.imp.all
  have b : Goal Γ (belowAt A p z i x) (max d 512+156) := by
    unfold belowAt
    exact ((done pair).leftRight ((toActive (A:=A) h.left h.first).leftRight
      ((toActive (A:=A) h.right h.second).leftRight c))).raise (by omega)
  refine (show Goal Γ (payload .below A p z) (max d 512+180) from ?_)
    (payloadSize .below A p z)
  unfold payload
  refine Goal.witness (d:=max d 512+168) i ?_
  rw [Line.rename_ex,belowMap]
  refine Goal.witness (d:=max d 512+156) x ?_
  rw [belowMap]
  exact b

private theorem decideMap (f : Fin n → Fin m) :
    rename f (decidesAt A z i x) = decidesAt (A.map f) (f z) (f i) (f x) := by
  simp only [decidesAt,Line.rename_and,readyMap]
  rfl

theorem decisionPayload (hi : Pf Γ (.mem i A.σ) 24) (hx : Pf Γ (Force.valid A.w x) 512)
    (h : Pf Γ (ready A.w A.u A.σ A.y i x) 10) (pair : Pf Γ (op i x z) 0) :
    Pf Γ (payload .decides A p z) 608 := by
  have b : Goal Γ (decidesAt A z i x) 584 := by
    unfold decidesAt
    exact (done pair).leftRight ((done hi).leftRight ((done hx).leftRight (done h)))
  refine (show Goal Γ (payload .decides A p z) 608 from ?_) (payloadSize .decides A p z)
  unfold payload
  refine Goal.witness (d:=596) i ?_
  rw [Line.rename_ex,decideMap]
  refine Goal.witness (d:=584) x ?_
  rw [decideMap]
  exact b

end QuotientRows

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Power.Recode.Common
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSitePowerCommonTags
