import Hub.CodeInitialHistoryStage
import Hub.CodeInitialExclusionPick
import Hub.CodeSitePowerShortEarlier
import Hub.CodeSiteRankPairLive
import Hub.CodeInitialHistoryEarlier
import Hub.CodeHeadShortDensity

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeInitialListingGraphRows
section



/-! # Publishing and reading checked indices at a common condition -/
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

open Hierarchy.FirstHead (renameAtomic)
open Atoms.Equation (joinIntro)
open private Line.rename_ex from Hub.ClassCost
open private Union.single from Hub.CodeSiteRankPowerEntry
open private Line.rename_comp from Hub.ClassCost
open private PathName.replace from Hub.CodeInitialExclusionPick
open Power.Recode.Common (downIndex Agreement)

structure Mark (Γ : List (HF.Formula n)) (w : Site n) (σ E p a i b u : Fin n) : Prop where
  valid : Pf Γ (Force.valid w p) 512
  lt : Pf Γ (.mem a σ) 512
  check : Pf Γ (checkAt i a) 512
  name : Pf Γ (entry E u b) 512
  row : Pf Γ (assigned w σ p a u) 512

theorem Mark.map (h : Mark Γ w σ E p a i b u) (k : Force.extend f Γ Δ) :
    Mark Δ (w.map f) (f σ) (f E) (f p) (f a) (f i) (f b) (f u) := by
  have r := carry k h.row
  rw [assignedMap] at r
  exact ⟨carryValid k h.valid,carry k h.lt,carryCheck k h.check,carry k h.name,r⟩

/-- Open the seven existential witnesses of either kind of index record. -/
theorem readSeven {P : HF.Formula (n+7)} (row : Hit Γ (ex (ex (ex (ex (ex (ex (ex P))))))) 51)
    (go : ∀ {Δ : List (HF.Formula (n+7))}, Force.extend (fun i => i.succ.succ.succ.succ.succ.succ.succ) Γ Δ →
      Hit Δ P 0 → Pf Δ .bot d) : Pf Γ .bot (d+600) := by
  refine pad (Union.single (Q:=.bot) (d:=d+432) row (of_decide_eq_true rfl) ?_) (by omega)
  intro _ i h₁ s₁
  refine pad (Union.single (d:=d+360) h₁ s₁ ?_) (by omega)
  intro _ j h₂ s₂
  refine pad (Union.single (d:=d+288) h₂ s₂ ?_) (by omega)
  intro _ k h₃ s₃
  refine pad (Union.single (d:=d+216) h₃ s₃ ?_) (by omega)
  intro _ l h₄ s₄
  refine pad (Union.single (d:=d+144) h₄ s₄ ?_) (by omega)
  intro _ u h₅ s₅
  refine pad (Union.single (d:=d+72) h₅ s₅ ?_) (by omega)
  intro _ v h₆ s₆
  refine pad (Union.single (d:=d) h₆ s₆ ?_) (by omega)
  intro Ξ e h _
  exact go (comp i (comp j (comp k (comp l (comp u (comp v e)))))) h

private theorem read (row : Hit Γ (test.atRow (params w σ E) r) 51)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ z c p a i b u, Hit Δ (fields (w.map f) (f σ) (f E) (f r) z c p a i b u) 0 →
      Pf Δ .bot d) : Pf Γ .bot (d+600) := by
  rw [evalRow] at row
  unfold clause at row
  exact readSeven row fun h v => go h 6 5 4 3 2 1 0 v

theorem put (h : Name Γ w σ E H F) (l : Pf Γ (.mem r H) d)
    (o : Pf Γ (op z c r) d) (tag : Pf Γ (doubleton p p c) d)
    (v : Pf Γ (Force.valid w p) d) (low : Pf Γ (entry E u b) d)
    (lt : Pf Γ (.mem a σ) d) (chk : Pf Γ (checkAt i a) d)
    (pr : Pf Γ (pairAt w p i b z) d) (go : Pf Γ (assigned w σ p a u) d) :
    Pf Γ (.mem r F) (d+292) := by
  have row : Order.Compose.Goal Γ (fields w σ E r z c p a i b u) (d+168) := by
    unfold fields
    exact ((done go).leftRight ((done pr).leftRight ((done o).leftRight ((done tag).leftRight
      ((done v).leftRight ((done lt).leftRight ((done chk).leftRight (done low)))))))).raise
      (by omega)
  have ok : Order.Compose.Goal Γ (clause w σ E r) (d+252) := by
    unfold clause
    refine Order.Compose.Goal.witness (d:=d+240) z ?_
    simp only [Line.rename_ex,fieldsMap]
    refine Order.Compose.Goal.witness (d:=d+228) c ?_
    simp only [Line.rename_ex,fieldsMap]
    refine Order.Compose.Goal.witness (d:=d+216) p ?_
    simp only [Line.rename_ex,fieldsMap]
    refine Order.Compose.Goal.witness (d:=d+204) a ?_
    simp only [Line.rename_ex,fieldsMap]
    refine Order.Compose.Goal.witness (d:=d+192) i ?_
    simp only [Line.rename_ex,fieldsMap]
    refine Order.Compose.Goal.witness (d:=d+180) b ?_
    simp only [Line.rename_ex,fieldsMap]
    refine Order.Compose.Goal.witness (d:=d+168) u ?_
    rw [fieldsMap]
    exact row
  rw [←evalRow] at ok
  exact pad (h.put (e:=d+252) l (ok ((depth_rename ..).le.trans
    (test.size.trans (by decide))))) (by omega)

/-- Both index graphs publish the same tagged pair. The client supplies
only the final membership deduction for its own row predicate. -/
theorem publishIndexTag {I : Fin n} (C : Short.Rules Γ w)
    (bi : Pf Γ (Atoms.Equation.bounded w I S) 24) (gr : HeadForcing.Dependent.Transition.Ground Γ w I Y H)
    (vp : Pf Γ (Force.valid w p) 512) (parent : Pf Γ (checkAt S σ) 512)
    (lt : Pf Γ (.mem a σ) 512) (ck : Pf Γ (checkAt i a) 512)
    (y : Pf Γ (Atoms.EqLogic.active w p b Y) 512)
    (post : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ z c r, Pf Δ (pairAt (w.map f) (f p) (f i) (f b) z) (2^248+6200) →
      Pf Δ (doubleton (f p) (f p) c) 0 → Pf Δ (op z c r) 0 →
      Pf Δ (.mem r (f H)) (2^246+3200) → Pf Δ (.mem r (f F)) (2^248+6492)) :
    Pf Γ (Link w p F i b) (2^248+9000) := by
  obtain ⟨D,M,L,ε,bd,mix,union,c⟩ := gr.data
  have ix := Decide.Graph.realiseAt w p C.E C.pair C.zero C.uniq parent lt ck
  have xI := (Atoms.Equation.child (w:=w) (D:=I) (s:=p) (u:=i)
    (Order.extra (Atoms.EqLogic.active w p i S) bi) (Force.get List.mem_cons_self)).inlineProof ix
  have yD := (Atoms.Equation.child (w:=w) (D:=D) (s:=p) (u:=b)
    (Order.extra (Atoms.EqLogic.active w p b Y) bd) (Force.get List.mem_cons_self)).inlineProof y
  have xl := joinIntro union (C.E.leftMem mix) xI
  have yl := joinIntro union (C.E.rightMem mix) yD
  have sz := Source.Forcing.Realize.Critical.forceDepth (entry 0 1 2)
    p w.carrier w.order (three F i b)
  have n₂ : depth (entry (0:Fin 3) 1 2) = 24 := by decide +kernel
  rw [n₂] at sz
  refine pad (c.withPair (Q:=Link w p F i b) (d:=2^248+8000)
    (k:=2^246) C.A C.O C.E C.pair vp (pad xl (by decide)) (pad yl (by decide))
    (sz.trans (by decide)) ?_) (by decide)
  intro m Δ f j z pr room
  let A := C.A.map j
  let O := C.O.map j
  have pair := carryPair j C.pair
  have v := carryValid j vp
  unfold Link tr
  rw [renameAtomic,SetArithmetic.three_map]
  let P := doubleton (f p).succ (f p).succ 0
  let Q := op z.succ.succ 1 0
  let Θ := P :: Δ.map (rename Fin.succ)
  let Ξ := Q :: Θ.map (rename Fin.succ)
  have k := Order.added P Δ
  have l := Order.added Q Θ
  have g := comp k l
  have tag : Pf Ξ (doubleton (f p).succ.succ (f p).succ.succ 1) 0 :=
    carry l (Force.get (u:=P) List.mem_cons_self)
  have o : Pf Ξ Q 0 := Force.get List.mem_cons_self
  have pr' := carryAt g pr
  rw [SetArithmetic.three_map] at pr'
  have posted := post (comp j g) z.succ.succ 1 0 pr' tag o (room g 1 0 tag o)
  have vg := carryValid g v
  have active := Filter.activateAt vg vg (pad (ap ((O.map g).refl _) vg) (by decide))
    tag (Decide.Graph.entryIntro o posted) (by decide)
  have size := (Atoms.EqLogic.activeDepth (w.map f) (f p) z (f F)).trans (by decide : _ ≤ 430)
  have ac := (Order.makePairs (Decide.Graph.carryPair k pair) z.succ 0).exE
    (q:=rename Fin.succ (Atoms.EqLogic.active (w.map f) (f p) z (f F))) (e:=2^248+6800)
    (by rw [Line.rename_comp]; exact pad active (by decide))
    (of_decide_eq_true rfl) (Order.room (by rw [depth_rename]; exact size))
  have act := (Atoms.Equation.makeSet pair (f p) (f p)).exE (q:=Atoms.EqLogic.active (w.map f) (f p) z (f F)) ac
    (of_decide_eq_true rfl) (Order.room size)
  exact pad (link A O v pr (Decide.childMember A v act)) (by unfold Force.T; omega)

theorem Table.insert (tab : Table Γ w S σ Y E F) (C : Short.Rules Γ w)
    (vp : Pf Γ (Force.valid w p) 512) (edge : Pf Γ (entry E u b) (2^246))
    (parent : Pf Γ (checkAt S σ) 512) (lt : Pf Γ (.mem a σ) 512) (ck : Pf Γ (checkAt i a) 512)
    (y : Pf Γ (Atoms.EqLogic.active w p b Y) 512) (go : Pf Γ (assigned w σ p a u) (2^246)) :
    Pf Γ (Link w p F i b) (2^248+9000) := by
  obtain ⟨I,H,bi,gr,db⟩ := tab.witnesses
  refine publishIndexTag C bi gr vp parent lt ck y ?_
  intro _ _ f j z c r pr tag o room
  have moved := carry j go
  rw [assignedMap] at moved
  exact put (d:=2^248+6200) (carryName db j) (pad room (by decide))
    (pad o (by decide)) (pad tag (by decide)) (pad (carryValid j vp) (by decide))
    (pad (carry j edge) (by decide)) (pad (carry j lt) (by decide))
    (pad (carryCheck j ck) (by decide)) pr (pad moved (by decide))

attribute [local irreducible] Q5Bounds.Choice.SetForcing.Atomic.translate

theorem Table.inspect (tab : Table Γ w S σ Y E F) (C : Short.Rules Γ w)
    (vq : Pf Γ (Force.valid w q) 512) (obs : Pf Γ (Atoms.EqLogic.active w q z F) 512)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ p a i b u, Mark Δ (w.map f) (f σ) (f E) p a i b u →
      Pf Δ (edge (w.map f) (f q) p) (2^239) →
      Pf Δ (pairAt (w.map f) (f q) i b (f z)) (2^240) → Pf Δ .bot d) :
    Pf Γ .bot (d+1200) := by
  obtain ⟨_,_,_,_,h⟩ := tab.witnesses
  refine pad (h.readActive (q:=.bot) (d:=d+600) obs (of_decide_eq_true rfl) ?_) (by omega)
  intro m Δ f l tag r o stamp _ row
  rw [paramsMap] at row
  refine read (d:=d) row ?_
  intro k Ξ g j z' c p a i b u hit
  unfold fields at hit
  have e := comp l j
  have sub := hit.right.right
  obtain ⟨eq,lo⟩ := unpackLabel (w:=w.map (g ∘ f)) (q:=g (f q)) (C.E.map e)
    sub.left.pf sub.right.left.pf
    (show Pf Ξ (op (g (f z)) (g tag) (g r)) 24 from carry j o) (carry j stamp)
  have pos := sub.right.right
  have M : Mark Ξ (w.map (g ∘ f)) (g (f σ)) (g (f E)) p a i b u :=
    ⟨pad pos.left.pf (by decide),pad pos.right.left.pf (by decide),
      pad pos.right.right.left.pf (by decide),pad pos.right.right.right.pf (by decide),
      pad hit.left.pf (by decide)⟩
  have low := pad lo (by decide : 4400 ≤ 2^239)
  have pa := pairBelow (C.O.map e) M.valid (carryValid e vq) low
    (PathName.replace (C.E.map e) eq hit.right.left.pf)
  exact go e p a i b u M low (pad pa (by decide))

open Search.Reflection
open Atoms.EqLogic (carryEq)

local notation "D₀" => (2^248+30000)
local notation "D₁" => (2^248+55000)

variable {a' i' b' u' p' : Fin n}

private theorem changeIndex (eq : Order.EqEnv Γ) (e : Pf Γ (.eq a a') 0)
    (h : Pf Γ (assigned w σ p a u) (2^245+512)) :
    Pf Γ (assigned w σ p a' u) (2^245+519) := by
  let P := assigned (w.map Fin.succ) σ.succ p.succ 0 u.succ
  let f : Fin (n+1) → Fin n := Fin.cases a id
  let g : Fin (n+1) → Fin n := Fin.cases a' id
  have c : ∀ j, Pf Γ (.eq (f j) (g j)) 512 :=
    Fin.cases (pad e (by decide)) fun j => pad (eq.refl j) (by decide)
  have sz : depth P ≤ 96 := assignedSize ..
  have v := eq.substitute P (sz.trans (by decide)) f g c
  unfold P at v
  rw [assignedMap,assignedMap] at v
  have r : Pf Γ ((assigned w σ p a u).imp (assigned w σ p a' u)) (2^215) :=
    pad v (by have := assignedSize (w.map Fin.succ) σ.succ p.succ 0 u.succ; omega)
  exact pad (ap r h) (by decide)

private theorem graphEqual (eq : Order.EqEnv Γ) (fn : Pf Γ (functional E) 0)
    (a : Pf Γ (entry E u b) 512) (a' : Pf Γ (entry E u' b') 512)
    (e : Pf Γ (.eq u u') (2^246+2^245+1200)) : Pf Γ (.eq b b') (2^246+2^245+3000) := by
  have eu : ∀ i, Pf Γ (.eq (three E u b i) (three E u' b i)) (2^246+2^245+1200) :=
    Fin.cases (pad (eq.refl _) (by decide)) (Fin.cases e
      (Fin.cases (pad (eq.refl _) (by decide)) fun i => i.elim0))
  have sm : depth (entry (0:Fin 3) 1 2) ≤ 32 := by decide +kernel
  have m := eq.substitute (entry (0:Fin 3) 1 2) (sm.trans (by decide)) _ _ eu
  have base : Hit Γ (functional E) 0 := ⟨fn,of_decide_eq_true rfl⟩
  have same : Hit Γ ((entry E u' b).imp ((entry E u' b').imp (.eq b b'))) 6 :=
    ((base.atSlot u').atSlot b).atSlot b'
  exact pad (ap (ap same.pf (ap m a)) a') (by omega)

theorem matching (C : Short.Rules Γ w) (agree : Agreement Γ w σ)
    (fn : Pf Γ (functional E) 0) (M : Mark Γ w σ E p a i b u) (N : Mark Γ w σ E p' a' i' b' u')
    (vr : Pf Γ (Force.valid w r) 512) (rp : Pf Γ (edge w r p) (2^244))
    (rp' : Pf Γ (edge w r p') (2^244)) (eq : Pf Γ (.eq a a') 0) :
    Pf Γ (eqAt w r b b') (2^247+15000) := by
  have L := downIndex C.O M.valid vr (pad rp (by decide)) M.row
  have R := downIndex C.O N.valid vr (pad rp' (by decide)) N.row
  let P := HF.Formula.mem a' σ
  have j := Force.addContext Γ P
  let T := assigned w σ r a' u
  have k := Force.addContext (P::Γ) T
  have g : Pf (T::P::Γ) (.eq u u') (2^246) :=
    agree (comp j k) (r:=r) (i:=a') (Order.extra T (Order.extra P vr))
      (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
      (Order.extra T (Order.extra P R))
  have common := (g.inlineProof (Order.extra P (changeIndex C.E eq L))).inlineProof N.lt
  have e := graphEqual C.E fn M.name N.name (pad common (by decide))
  let W := HF.Formula.eq b b'
  have l := Force.addContext Γ W
  have out := Decide.toForced (C.E.map l) (C.A.map l) (carryValid l vr)
    (x:=b) (y:=b') (get List.mem_cons_self)
  exact pad (out.inlineProof e) (by decide)

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion.PathName.Enumeration
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeInitialListingGraphRows

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeInitialListingGraphSingle
section


/-! # Functionality of the listing in the higher order -/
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

open Power.Recode.Common (Agreement)
open Search.Reflection
open Atoms.EqLogic (carryEq)
open Short.Inject (flipEq)

local notation "J₀" => (2^248+30000)
local notation "J₂" => (2^248+2^247+300000)

attribute [local irreducible] Q5Bounds.Choice.SetForcing.Atomic.translate

/-- A decoded row remembers the condition that originally registered
the assignment. It can therefore be compared with another row later. -/
structure Observed (Γ : List (HF.Formula n)) (w : Site n) (σ E r x y : Fin n)
    (d : Nat) : Prop where
  row : ∃ p a i b u, Mark Γ w σ E p a i b u ∧ Pf Γ (edge w r p) (2^243) ∧
    Pf Γ (eqAt w r i x) d ∧ Pf Γ (eqAt w r b y) d

theorem Table.observe (tab : Table Γ w S σ Y E F) (C : Short.Rules Γ w)
    (vp : Pf Γ (Force.valid w p) 512) (src : Pf Γ (Link w p F x y) (2^241))
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ r, Pf Δ (Force.valid (w.map f) r) 512 →
        Pf Δ (edge (w.map f) r (f p)) (2^239) →
        Observed Δ (w.map f) (f σ) (f E) r (f x) (f y) J₀ → Pf Δ .bot d) :
    Pf Γ .bot (max d (2^247)+2500) := by
  refine pad (Short.openLink (e:=max d (2^247)+2200) C vp src ?_) (by omega)
  intro m Δ f k v z vv vp' act pair
  refine pad ((tab.map k).inspect (d:=max d (2^247)+750) (C.map k) vv act ?_) (by omega)
  intro l Ξ g j s a i b u h vs o
  have kj := comp k j
  have obs := carry j pair
  rw [Short.Inject.pairRename] at obs
  have vv₁ := carryValid j vv
  refine pad (Short.Inject.inject (e:=d) (C.A.map kj) (C.O.map kj) vv₁ o obs ?_) (by omega)
  intro m' Θ v' e r vr rv eqI eqB
  have all := comp kj e
  have M := h.map e
  have O := C.O.map all
  have vv₂ := carryValid e vv₁
  have rs := chainJoin O M.valid vv₂ vr rv (carryEdge e vs)
  have rp := chainJoin O (carryValid all vp) vv₂ vr rv (carryEdge (comp j e) vp')
  exact go all r vr (pad rp (by decide)) ⟨_,_,_,_,_,M,pad rs (by decide),eqI,eqB⟩

private theorem paired (C : Short.Rules Γ w) (agree : Agreement Γ w σ)
    (same : Pf Γ (Same.allChecks w) (2^246+31)) (fn : Pf Γ (functional E) 0)
    (vq : Pf Γ (Force.valid w q) 512) (vr : Pf Γ (Force.valid w r) 512)
    (rq : Pf Γ (edge w r q) (2^239))
    (one : Observed Γ w σ E q x y J₀) (two : Observed Γ w σ E r x z J₀) :
    Pf Γ (eqAt w r y z) J₂ := by
  obtain ⟨p,a,i,b,u,M,qp,ix,by'⟩ := one.row
  obtain ⟨p',a',i',b',u',N,rp,jx,bz⟩ := two.row
  have ra := chainJoin C.O M.valid vq vr rq qp
  have ix' := C.A.lowerEq vq vr rq ix
  have by₁ := C.A.lowerEq vq vr rq by'
  have mid := ap (ap (ap (C.A.here.trans r i x i') vr) ix') (flipEq C.A vr jx)
  have eql := Same.toGround same (pad vr (by decide))
    (pad M.check (by decide)) (pad N.check (by decide))
  have aa := ap eql mid
  have k := Force.addContext Γ (.eq a a')
  have one' := M.map k
  have two' := N.map k
  have agree' : Agreement (.eq a a' :: Γ) w σ := Agreement.map agree k
  have close := matching (C.map k) agree' (Order.extra _ fn) one' two' (carryValid k vr)
    (pad (carryEdge k ra) (by decide)) (pad (carryEdge k rp) (by decide)) (get List.mem_cons_self)
  have join := close.inlineProof aa
  have yb := flipEq C.A vr by₁
  have yb' := ap (ap (ap (C.A.here.trans r y b b') vr) yb) join
  exact pad (ap (ap (ap (C.A.here.trans r y b' z) vr) yb') bz) (by decide)

theorem Observed.map (h : Observed Γ w σ E q x y d) (k : Force.extend f Γ Δ) :
    Observed Δ (w.map f) (f σ) (f E) (f q) (f x) (f y) d := by
  obtain ⟨p,a,i,b,u,M,pr,v,t⟩ := h.row
  exact ⟨f p,f a,f i,f b,f u,M.map k,carryEdge k pr,carryEq k v,carryEq k t⟩

def sameRule : Rule :=
  Rule.induct Same.predicate (by decide) (Same.predDepth.trans (by decide))

private theorem moveFn (i : Force.extend f Γ Δ) (h : Pf Γ (functional E) 0) :
    Pf Δ (functional (f E)) 0 := carry i h

private theorem singleAt (tab : Table Γ w S σ Y E F) (C : Short.Rules Γ w)
    (same : Pf Γ (Same.allChecks w) (2^246+31)) (agree : Agreement Γ w σ)
    (fn : Pf Γ (functional E) 0) (q : Fin n) : Single Γ w q F (2^249-1000) := by
  intro m Δ f k p i x y vp _ left right
  refine pad (Decide.regular (σ:=two x y) (d:=J₂+8100) (C.A.map k) vp (.eq 0 1)
    (by decide) ?_) (by decide)
  intro n₁ Γ₁ f₁ j₁ v vv low deny
  rw [SetArithmetic.two_map] at deny
  have k₁ := comp k j₁
  have L := C.map k₁
  have vp₁ := carryValid j₁ vp
  have l := Short.belowLink L.O vp₁ vv (pad low (by decide)) (Short.carryLink j₁ left)
  have r := Short.belowLink L.O vp₁ vv (pad low (by decide)) (Short.carryLink j₁ right)
  refine pad ((tab.map k₁).observe (d:=J₂+4500) L vv (pad l (by decide)) ?_) (by decide)
  intro n₂ Γ₂ f₂ j₂ s vs sv o₁
  have k₂ := comp k₁ j₂
  have M := C.map k₂
  have vv₂ := carryValid j₂ vv
  have r₂ := Short.belowLink M.O vv₂ vs sv (Short.carryLink j₂ r)
  refine pad ((tab.map k₂).observe (d:=J₂+200) M vs (pad r₂ (by decide)) ?_) (by decide)
  intro n₃ Γ₃ f₃ j₃ t vt ts o₂
  have all := comp k₂ j₃
  have back := comp j₂ j₃
  have vs' := carryValid j₃ vs
  have vv₃ := carryValid j₃ vv₂
  have tv := chainJoin (C.O.map all) vv₃ vs' vt ts (carryEdge j₃ sv)
  have fn' := moveFn all fn
  have e := paired (C.map all) (Agreement.map agree all) (Short.sameMap all same)
    fn' vs' vt ts (o₁.map j₃) o₂
  have no := Decide.carryNotEq (w:=((w.map f).map f₁)) (p:=v) (x:=f₁ x) (y:=f₁ y) back deny
  exact pad (Decide.denyEq vt tv no e) (by decide)

theorem Table.single (tab : Table Γ w S σ Y E F) (C : Short.Rules Γ w)
    (h : Ready Γ PathName.rules) (paid : Ready Γ [sameRule]) (agree : Agreement Γ w σ)
    (fn : Pf Γ (functional E) 0) (vq : Pf Γ (Force.valid w q) 512) :
    Pf Γ (tr q w.carrier w.order (three F S Y) (functional 0)) (2^249) := by
  have same := Same.runOf (w:=w) ⟨C.E,C.A,Decide.realise _ C.E C.pair C.zero C.uniq⟩
    (h extRule (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (paid sameRule (.head _))
  exact pad (Single.force (singleAt tab C same agree fn q) C.O vq S Y) (by decide)

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion.PathName.Enumeration
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeInitialListingGraphSingle

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeInitialHistoryEnumerate
section



/-! # Using the ordinal listing after passing to the image

Choose the coordinate only after the image of the range has been
supplied. The selected coordinate bounds all original children, so the
graph can cover their images without bounding any image ranks. -/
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
open Order.Compose (renCoord renOrd)

open Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Power.Recode.Common (Agreement)
attribute [local irreducible] Q5Bounds.Choice.SetForcing.Atomic.translate

/-- This is the sole use of the origin of the active children. -/
def IndexLaw : Prop :=
  ∀ {n} {Γ : List (HF.Formula n)} {w : Site n} {S σ Y E F l M x v : Fin n},
    Table Γ w S σ Y E F → Short.Rules Γ w → Coverage.Region Γ w l M →
    Pf Γ (coordinateF σ) 0 → Pf Γ (.mem σ l) 0 → Pf Γ (checkAt S σ) 512 →
    Pf Γ (Force.valid w v) 512 → Pf Γ (ordinalFormula σ) 512 →
    Pf Γ (inLevelF x σ) (2^200) → Certifies Γ w Y E x → Coverage.Indexed Γ w v Y F σ

theorem listAt (law : IndexLaw) (C : Short.Rules Γ w)
    (h : Ready Γ PathName.rules) (one : Ready Γ [sameRule]) (paid : Ready Γ [test.rule])
    (Z : Coverage.Region Γ w l M)
    (co : Pf Γ (coordinateF σ) 0) (lt : Pf Γ (.mem σ l) 0)
    (ix : Pf Γ (inLevelF x σ) (2^200)) (ord : Pf Γ (ordinalFormula σ) 512)
    (fn : Pf Γ (functional E) 0)
    (vv : Pf Γ (Force.valid w v) 512) (vq : Pf Γ (edge w v q) (2^249))
    (sub : Pf Γ (contains w v Y X) (2^247))
    (ans : Coverage.Answers Γ w v η Y B) (src : Certifies Γ w Y E x)
    (go : Coverage.Accept Γ w q η B X) : Pf Γ .bot (2^250+3000) := by
  refine pad (reserve (d:=2^250+1404) C h paid σ Y E ?_) (by decide)
  intro m Δ f j S F ck tab
  have co' := carry j co
  have ord' := carry j ord
  rw [renCoord] at co'
  rw [renOrd] at ord'
  have A : Agreement Γ w σ := Z.agreement Z.change lt co
  have len := pad ck (show 0 ≤ 512 by decide)
  have valid := carryValid j vv
  have one' := tab.single (C.map j) (h.map j) (one.map j) (A.map j) (Enumeration.moveFn j fn) valid
  have idx : Coverage.Indexed Δ (w.map f) (f v) (f Y) F (f σ) :=
    law tab (C.map j) (Z.map j) co' (carry j lt) len valid ord'
      (Order.Compose.Rank.carryIn j ix) (src.map j)
  have a : Coverage.Answers Δ (w.map f) (f v) (f η) (f Y) (f B) := fun k => ans (comp j k)
  have b : Coverage.Accept Δ (w.map f) (f q) (f η) (f B) (f X) := fun k => go (comp j k)
  exact receiveAt b valid (carryEdge j vq) len ord' one' (carries j sub) a idx

theorem receiveImage (law : IndexLaw) (c : Initial.Context Γ E W R L Y κ l)
    (z : LocalFailure Γ W κ p t η r x C B T)
    (high : SiteAt Γ C' B' l) (h : Ready Γ PathName.rules)
    (aux : Ready Γ Coverage.auxiliary) (bound : Ready Γ Coverage.regionRules)
    (one : Ready Γ [sameRule]) (paid : Ready Γ [test.rule])
    (H : Short.Rules Γ ⟨C',B',q⟩) {r' x' : Fin n}
    (go : Coverage.Accept Γ ⟨C',B',q⟩ q η r' x') :
    Receive Γ ⟨C',B',q⟩ q η r' x' E x := by
  intro m Δ f j v U vv vq sub ans src
  refine pad (Coverage.withRegion (d:=2^250+3000) (c.map j) (z.map j)
    (high.map j) (f q) (h.map j) (aux.map j) (bound.map j) ?_) (by decide)
  intro k Ξ g i M σ Z co lt ix ord
  have all := comp j i
  have a : Coverage.Answers Ξ ((⟨C',B',q⟩ : Site n).map (g ∘ f)) (g v) (g (f η)) (g U)
      (g (f r')) := fun b => ans (comp i b)
  have b : Coverage.Accept Ξ ((⟨C',B',q⟩ : Site n).map (g ∘ f)) (g (f q)) (g (f η))
      (g (f r')) (g (f x')) := fun b => go (comp all b)
  have valid := carryValid i vv
  have e := carryEdge i vq
  have range := carries i sub
  exact listAt (v:=g v) (Y:=g U) law (H.map all) (h.map all) (one.map all) (paid.map all)
    Z co lt ix ord (c.map all).fn valid e range a (src.map i) b

theorem enumerateImage (law : IndexLaw) (a : Image Φ) :
    Coverage.Enumeration (provision sameRule Φ) := by
  intro n Γ f i h aux c ord p t η R x C B T C' B' R' x' q z im low high v qp parts A H valid go
  obtain ⟨k,bound,paid,one⟩ := supplies i
  exact a k h aux c ord p t η R x C B T C' B' R' x' q z im low high v qp parts A H valid
    (receiveImage law c z high h aux bound one paid H go)

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion.PathName.Enumeration
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeInitialHistoryEnumerate

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeInitialListingGraphOrigin
section


/-! # Every registered old child gets an index at a refinement -/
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

open GraphKit.Orders (inLevelF coordinateF)

/-- A child of Y was obtained from a low ground name, say u. The choice
of u may depend on the condition which activates that child. -/
def Origin (Γ : List (HF.Formula n)) (w : Site n) (Y E σ : Fin n) : Prop :=
  ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ p b, Pf Δ (Force.valid (w.map f) p) 512 →
    Pf Δ (Atoms.EqLogic.active (w.map f) p b (f Y)) 512 →
    ∀ {d : Nat}, (∀ {l} {Ξ : List (HF.Formula l)} {g : Fin m → Fin l}, Force.extend g Δ Ξ →
      ∀ u, Pf Ξ (entry (g (f E)) u (g b)) (2^246) →
      Pf Ξ (inLevelF u (g (f σ))) (2^200) → Pf Ξ .bot d) →
    Pf Δ .bot (max d (2^246)+2^244)

def indexF : HF.Formula 5 := andF (.mem 0 3) (entry 2 0 1)
def covered (w : Site n) (p F S Y x : Fin n) :=
  tr p w.carrier w.order (Fin.cases x (three F S Y)) (ex indexF)

private theorem pushMem {ρ : Fin 5 → Fin n} (h : Pf Γ (memAt w p (ρ 0) (ρ 3)) d) :
    Pf Γ (tr p w.carrier w.order ρ (.mem 0 3)) d := h

attribute [local irreducible] Q5Bounds.Choice.SetForcing.Atomic.translate

private theorem emit {ρ : Fin 5 → Fin n} (C : Short.Rules Γ w)
    (vp : Pf Γ (Force.valid w p) 512) (m : Pf Γ (memAt w p (ρ 0) (ρ 3)) (2^246))
    (row : Pf Γ (Link w p (ρ 2) (ρ 0) (ρ 1)) (2^248+2^245)) :
    Pf Γ (tr p w.carrier w.order ρ indexF) (2^248+2^245+1600) := by
  refine forceBoth (P:=.mem 0 3) (S:=entry 2 0 1) (σ:=ρ) (d:=2^246) (e:=2^248+2^245)
    C.A C.O vp (.inr ⟨0,3,rfl⟩) .arrow (by decide +kernel) (pushMem (ρ:=ρ) m) ?_
  rw [show entry (2:Fin 5) 0 1 = rename (three 2 0 1) (entry 0 1 2) by rfl,
    reindex,SetArithmetic.three_map]
  exact row

private theorem congrCovered (A : Foundation.Data Γ w) (vp : Pf Γ (Force.valid w p) 512)
    (eq : Pf Γ (eqAt w p x b) (2^245)) (ans : Pf Γ (covered w p F S Y b) d) :
    Pf Γ (covered w p F S Y x) (max d (2^247)+1) := by
  have self (a : Fin n) : Pf Γ (eqAt w p a a) (2^246) :=
    pad (ap (A.here.refl p a) vp) (by decide)
  have same : EqualAt Γ w p (Fin.cases b (three F S Y)) (Fin.cases x (three F S Y)) (2^246) :=
    ⟨Fin.cases (pad (Short.Inject.flipEq A vp eq) (by decide)) (fun j => self (three F S Y j)),
     Fin.cases (pad eq (by decide)) (fun j => self (three F S Y j))⟩
  have law := same.transfer (a:=ex indexF) A vp (by decide) (by decide +kernel)
  have pull := pad law (by decide +kernel : _ ≤ 2^247)
  exact pad (ap pull ans) (by omega)

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion.PathName.Enumeration
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeInitialListingGraphOrigin

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeInitialHistoryOrigin
section



/-! # Bounding the literal children at a chosen coordinate

Cut in both the level of the old name and the literal entry before
descending to the child. This keeps the cost of the entry outside the
rank computation. -/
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

  {E x l M : Fin n}

open GraphKit.Orders (inLevelF dep_in)
open Force (get)
open Order.Compose (renOrd)
open private Exclusion.cut from Hub.CodeInitialExclusionTablesScope

theorem Certifies.origin (a : Certifies Γ w Y E x) (Z : Coverage.Region Γ w l M)
    (ord : Pf Γ (ordinalFormula σ) 512) (ix : Pf Γ (inLevelF x σ) (2^200)) :
    Origin Γ w Y E σ := by
  intro m Δ f j p b vp active d go
  refine pad (a j p b vp active (d:=max d (2^246)+6) ?_) (by omega)
  intro r Ξ g i u t graph row
  have h := comp j i
  let P := inLevelF (g (f x)) (g (f σ))
  let Q := entry (g (f x)) u t
  have k := comp (Force.addContext Ξ P) (Force.addContext (P :: Ξ) Q)
  have o := carry (comp h k) ord
  rw [renOrd] at o
  have low := Decide.NameChild.entryRank (x:=g (f x)) (y:=u) (c:=t)
    (d:=512) (e:=0) (r:=0) (Z.map (comp h k)).lo.ground o
    (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
  have endStep := go (comp i k) u (Order.extra Q (Order.extra P graph))
    (pad low (by decide))
  have remove := Exclusion.cut (Order.extra P row) (of_decide_eq_true rfl) endStep
  have hi := Order.Compose.Rank.carryIn h ix
  exact pad (Exclusion.cut hi ((dep_in ..).trans (by decide)) remove) (by omega)

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion.PathName.Enumeration
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeInitialHistoryOrigin

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeInitialListingGraphEmit
section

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



attribute [local irreducible] Q5Bounds.Choice.SetForcing.Atomic.translate

private theorem writeAt (tab : Table Γ w S σ Y E F) (C : Short.Rules Γ w)
    (vp : Pf Γ (Force.valid w p) 512) (low : Pf Γ (entry E u b) (2^246))
    (parent : Pf Γ (checkAt S σ) 512) (lt : Pf Γ (.mem a σ) 512) (ck : Pf Γ (checkAt i a) 512)
    (act : Pf Γ (Atoms.EqLogic.active w p b Y) (2^240)) (row : Pf Γ (assigned w σ p a u) 512)
    : Pf Γ (Link w p F i b) (2^248+2^245) := by
  let P := Atoms.EqLogic.active w p b Y
  have l := Force.addContext Γ P
  have tab' : Table (P :: Γ) w S σ Y E F := tab.map l
  have out := tab'.insert (p:=p) (a:=a) (b:=b) (u:=u) (i:=i) (C.map l)
    (Order.extra P vp) (Order.extra P low) (Order.extra P parent) (Order.extra P lt)
    (Order.extra P ck) (get List.mem_cons_self) (pad (Order.extra P row) (by decide))
  exact pad (out.inlineProof act) (by decide)

private theorem publishIndex {ρ : Fin 4 → Fin n} (C : Short.Rules Γ w)
    (vp : Pf Γ (Force.valid w p) 512) (mem : Pf Γ (memAt w p i (ρ 2)) (2^246))
    (link : Pf Γ (Link w p (ρ 1) i (ρ 0)) (2^248+2^245)) :
    Pf Γ (tr p w.carrier w.order ρ (ex indexF)) (2^248+2^245+3100) := by
  refine forceEx (d:=2^248+2^245+1600) (φ:=indexF) (σ:=ρ) (i:=i) C.O vp .arrow (by decide +kernel) ?_
  refine emit (p:=p) (ρ:=Fin.cases i ρ) C vp ?_ ?_
  · rw [show Fin.cases i ρ (0:Fin 5) = i from rfl, show Fin.cases i ρ (3:Fin 5) = ρ 2 from rfl]
    exact mem
  · rw [show Fin.cases i ρ (2:Fin 5) = ρ 1 from rfl, show Fin.cases i ρ (0:Fin 5) = i from rfl,
        show Fin.cases i ρ (1:Fin 5) = ρ 0 from rfl]
    exact link

/-- Publish the actual entry at the condition which just assigned its
ground input. Reuse the *same* checked index to prove membership in S. -/
theorem Table.emitAt (tab : Table Γ w S σ Y E F) (C : Short.Rules Γ w)
    (vp : Pf Γ (Force.valid w p) 512) (low : Pf Γ (entry E u b) (2^246))
    (parent : Pf Γ (checkAt S σ) 512) (lt : Pf Γ (.mem a σ) 512) (ck : Pf Γ (checkAt i a) 512)
    (act : Pf Γ (Atoms.EqLogic.active w p b Y) (2^240)) (row : Pf Γ (assigned w σ p a u) 512)
    (eq : Pf Γ (eqAt w p x b) (2^245)) :
    Pf Γ (covered w p F S Y x) (2^248+2^246) := by
  have link := writeAt tab C vp low parent lt ck act row
  have child := Decide.Graph.realiseAt w p C.E C.pair C.zero C.uniq parent lt ck
  have mem := Decide.childMember (x:=i) (y:=S) C.A vp child
  let τ : Fin 4 → Fin n := Fin.cases b (three F S Y)
  have h := publishIndex (p:=p) (ρ:=τ) (i:=i) C vp (pad mem (by decide)) link
  exact pad (congrCovered (F:=F) (S:=S) (Y:=Y) C.A vp eq h) (by decide)

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion.PathName.Enumeration
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeInitialListingGraphEmit

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeInitialListingGraphOnto
section



/-! # The listing covers the upper name

Read an active representative, expose its ground origin, and add a row
for that origin. The new coordinate and its check are chosen only at
the refined condition. Equality of names then gives the required row
for the member originally requested. -/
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

open GraphKit.Orders (inLevelF coordinateF)
open Atoms.EqLogic (carryActive carryEq)
open private lower from Hub.CodeSiteBuildRows
variable {M L : Fin n}

local notation "B₁" => (2^248+2^246)
local notation "B₂" => (2^248+2^247)

private theorem bringCoord (j : Force.extend f Γ Δ) (c : Pf Γ (coordinateF σ) 0) :
    Pf Δ (coordinateF (f σ)) 0 := by
  have a := carry j c
  rw [Order.Compose.renCoord] at a
  exact a

private theorem bringEntry (j : Force.extend f Γ Δ) (c : Pf Γ (entry E u b) d) :
    Pf Δ (entry (f E) (f u) (f b)) d := carry j c

private theorem extract {ρ : Fin 4 → Fin n}
    (h : Pf Γ (tr p w.carrier w.order ρ (.mem 0 3)) 0) :
    Pf Γ (memAt w p (ρ 0) (ρ 3)) 0 := h

attribute [local irreducible] Q5Bounds.Choice.SetForcing.Atomic.translate

private theorem insertAt (tab : Table Γ w S σ Y E F) (C : Short.Rules Γ w)
    (Z : Coverage.Region Γ w L M) (co : Pf Γ (coordinateF σ) 0)
    (lt : Pf Γ (.mem σ L) 0) (ck : Pf Γ (checkAt S σ) 512)
    (vp : Pf Γ (Force.valid w p) 512)
    (act : Pf Γ (Atoms.EqLogic.active w p b Y) 512) (eq : Pf Γ (eqAt w p x b) 512)
    (row : Pf Γ (entry E u b) (2^246)) (level : Pf Γ (inLevelF u σ) (2^200))
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ r, Pf Δ (Force.valid (w.map f) r) 512 → Pf Δ (edge (w.map f) r (f p)) 512 →
        Pf Δ (covered (w.map f) r (f F) (f S) (f Y) (f x)) B₁ → Pf Δ .bot (B₁+50)) :
    Pf Γ .bot (B₁+2^242) := by
  refine pad (Z.insert (d:=B₁+200) vp co lt level C.zero ?_) (by decide)
  intro m Δ f k r a aσ _ vr rp assigned
  refine pad (HeadForcing.withCheck (Q:=.bot) (d:=B₁+50) (C.checks.map k) a
    (of_decide_eq_true rfl) ?_) (by decide)
  intro l Ξ g j i check
  have all := comp k j
  have D := C.map all
  have prev := carryValid all vp
  have live := carryValid j vr
  have le := carryEdge j rp
  have act' := Force.active_down (x:=g (f b)) (y:=g (f Y)) D.O prev live (pad le (by decide)) (carryActive all act)
  have eq' := D.A.lowerEq prev live le (carryEq all eq)
  have row' := carry j assigned
  rw [assignedMap] at row'
  exact go all _ live le ((tab.map all).emitAt D live (bringEntry all row)
    (carryCheck all ck) (pad (carry j aσ) (by decide)) (pad check (by decide)) act'
    row' (pad eq' (by decide)))

private theorem atMember (tab : Table Γ w S σ Y E F) (C : Short.Rules Γ w)
    (Z : Coverage.Region Γ w L M) (co : Pf Γ (coordinateF σ) 0)
    (lt : Pf Γ (.mem σ L) 0) (ck : Pf Γ (checkAt S σ) 512)
    (vp : Pf Γ (Force.valid w p) 512) (mem : Pf Γ (memAt w p x Y) 0)
    (src : Origin Γ w Y E σ) : Pf Γ (covered w p F S Y x) (B₂+1000) := by
  let ρ : Fin 4 → Fin n := Fin.cases x (three F S Y)
  refine pad (regularEx (p:=p) (P:=indexF) (σ:=ρ) (d:=B₁) (e:=B₂)
    C.O (by decide +kernel) ?_) (by decide)
  intro m Δ f j v vv vp' take
  have low := lower (C.A.map j) (carryValid j vp) vv vp' (Foundation.carryMem j mem)
  have refl := ap ((C.O.map j).refl v) vv
  refine pad (Foundation.witness (k:=B₁+2^245) low (pad vv (by decide : _ ≤ 2^239))
    (pad refl (by decide)) ?_) (by decide)
  intro l Ξ g k r b vr rv act eq
  have jk := comp j k
  refine pad (src jk r b vr act (d:=B₁+2^242) ?_) (by decide)
  intro t Θ h u a row level
  have all := comp jk u
  have vr' := carryValid u vr
  have act' := carryActive u act
  have eq' := carryEq u eq
  refine insertAt (tab.map all) (C.map all) (Z.map all) (bringCoord all co)
    (carry all lt) (carryCheck all ck) vr' act' eq' row level ?_
  intro l₁ Ω h₁ e s vs sr yes
  have back := comp (comp k u) e
  have vv₁ := carryValid back vv
  have vr₁ := carryValid e vr'
  have sv := chainJoin (C.O.map (comp all e)) vv₁
    vr₁ vs sr (carryEdge (comp u e) rv)
  refine pad (take back s vs (pad sv (by decide)) ?_) (by decide)
  unfold ρ
  rw [vectorMap]
  exact yes

theorem Table.onto (tab : Table Γ w S σ Y E F) (C : Short.Rules Γ w)
    (Z : Coverage.Region Γ w L M) (co : Pf Γ (coordinateF σ) 0)
    (lt : Pf Γ (.mem σ L) 0) (ck : Pf Γ (checkAt S σ) 512)
    (_vq : Pf Γ (Force.valid w q) 512) (src : Origin Γ w Y E σ) :
    Pf Γ (tr q w.carrier w.order (three F S Y) Coverage.onto) (2^249) := by
  refine pad (introEvery (p:=q) (σ:=three F S Y) (C:=w.carrier) (D:=w.order) (φ:=.imp (.mem 0 3) (ex indexF)) (d:=B₂+1010) (by decide +kernel) ?_)
    (by decide)
  intro m Δ f j x
  rw [SetArithmetic.three_map]
  let ρ : Fin 4 → Fin m := Fin.cases x (three (f F) (f S) (f Y))
  refine introAt (σ:=ρ) (a:=.mem 0 3) (b:=ex indexF) (d:=B₂+1000) (f q)
    (by decide +kernel) ?_
  intro b Θ g k v vv _ h
  have a := comp j k
  have mem := extract (w:=w.map (g ∘ f)) (ρ:=g ∘ ρ) h
  unfold ρ
  rw [vectorMap]
  exact atMember (x:=g x) (tab.map a) (C.map a) (Z.map a) (bringCoord a co)
    (carry a lt) (carryCheck a ck) (pad vv (by decide)) mem (fun l => src (comp a l))

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion.PathName.Enumeration
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeInitialListingGraphOnto

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeInitialHistoryFinal
section



/-! # Path reflection from the image of the old range

The enumeration is constructed at a coordinate above the old range.
The input graph supplies only the image, its containment in the new
range and the answer to shorter histories. All costs for the listing
and its ordinal are paid here. -/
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

theorem indexLaw : IndexLaw := by
  intro n Γ w S σ Y E F l M x v tab C Z co lt ck vv ord ix src
  exact Coverage.indexed C ck (tab.onto C Z co lt ck vv (src.origin Z ord ix))

theorem ofImage (s : Shared Φ) (cost : ∀ p ∈ Φ, price p ≤ K)
    (len : Φ.length ≤ 2^232) (stable : Stable Φ) (a : Image Φ) : DC.Exclusion :=
  provided s cost len stable (enumerateImage indexLaw a)

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion.PathName.Enumeration
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeInitialHistoryFinal

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeInitialHistoryPushTests
section



/-! # The five tests for moving a partial history

Register the two binary atomic tests, the negative equality test used
for reflection, and both ternary tests. The sixth test, denial of a
solution, was already paid for by the outer exclusion argument. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion.PathName.Enumeration
open Q5Bounds.Q5 Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open GraphKit (depth depth_rename)
open Force (Site Pf K get pad comp carry checkAt edge)
open HeadForcing.Dependent (History Link)
open Q5Bounds.Choice.SetForcing
open Q5Bounds.Choice (seqFormula)
open Measure.Pinned (registered)
open Source.Forcing.Realize.Critical
variable {n m k d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {w v : Site n} {α : Fin 7 → Fin n}
    {E κ p t η r x C B T C' B' r' x' q y y' a i : Fin n}

open CutoffCompactness ScopeCalculus MoveLive
open CodeInduction.Quot
open GraphKit
open Hierarchy.FirstHead
open private Stored.grow from Hub.ForcingGraphEntrySet
open private DC.activate from Q5Bounds.Q5.Lower.Frontend.ForcingGraphIndexClosedInput
open private costOf from Hub.CodeInitialExclusionTablesScope

def testAt (E : Fin n) (P : HF.Formula k) :=
  registered E (.move (atomic.translate P 0 1 2 Atomic.slots))

def licences : List (HF.Formula 7) :=
  [testAt 0 (.eq 0 1 : HF.Formula 2), testAt 0 (.imp (.eq 0 1) .bot : HF.Formula 2),
   testAt 0 (.mem 0 1 : HF.Formula 2), testAt 0 (entry 0 1 2 : HF.Formula 3),
   testAt 0 (seqFormula 0 1 2 : HF.Formula 3)]

def transportTests := licences ++ fixedTheory

theorem transportLength : transportTests.length ≤ 32 := by
  rw [transportTests,List.length_append,fixedLength]
  decide

theorem clauseSize (P : HF.Formula k) (small : depth P ≤ 120) :
    depth (atomic.translate P 0 1 2 Atomic.slots) ≤ 580 :=
  (forceDepth P _ _ _ _).trans (by omega)

private theorem costs (P : HF.Formula k) (arity : k ≤ 3) (sz : depth P ≤ 120) :
    price (testAt E P) ≤ K :=
  costOf _ (by omega) (clauseSize P sz)

theorem transportCost (p : HF.Formula 7) (hp : p ∈ transportTests) : price p ≤ K := by
  rcases List.mem_append.mp hp with h|h
  · simp only [licences,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl <;> exact costs _ (by decide) (by decide +kernel)
  · exact fixedCost _ h

private theorem activateTests : Shared licences := by
  refine ⟨liveSeven,?_⟩
  intro p hp
  rw [Line.read_ambient]
  simp only [licences,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl
  all_goals rw [testAt,registered,Local.ambientRename]
  · exact Stored.grow (DC.activate (moveAtSix _ (by decide)
      (clauseSize _ (by decide)) (inForcing (.head _))))
  · exact Stored.grow (DC.activate (moveAtSix _ (by decide)
      (clauseSize _ (by decide)) (inForcing (.tail _ (.head _)))))
  · exact Stored.grow (DC.activate (moveAtSix _ (by decide)
      (clauseSize _ (by decide)) (inForcing (.tail _ (.tail _ (.head _))))))
  · exact Stored.grow (DC.activate (moveAtSix _ (by decide)
      (clauseSize _ (by decide)) (inForcing (.tail _ (.tail _ (.tail _ (.head _)))))))
  · exact Stored.grow (DC.activate (moveAtSix _ (by decide)
      (clauseSize _ (by decide +kernel)) (inForcing (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))

theorem transportPaid : Shared transportTests := Shared.append activateTests fixedPaid

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion.PathName.Enumeration
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeInitialHistoryPushTests

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeInitialHistoryCombine
section




/-! # Exclusion from the two transfers -/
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

theorem ofTransfers (u : Shared Φ) (cost : ∀ p ∈ Φ, price p ≤ K)
    (len : Φ.length ≤ 2^231) (inc : Inclusion Φ)
    (v : Shared Ψ) (price' : ∀ p ∈ Ψ, price p ≤ K)
    (len' : Ψ.length ≤ 2^230) (a : Stable Φ) (b : Stable Ψ) (moves : Moves Ψ) : DC.Exclusion :=
  ofImage (allocationPaid u v) (allocationCost cost price') (allocationLength len len')
    (Stable.append (Stable.closedMap [Old.test.rule] _) (a.append b)) (construct inc moves)

open private Stored.grow from Hub.ForcingGraphEntrySet
open private depthClose from Hub.CodeSitePowerShortEarlier

def Mixed (rs : List Rule) : Prop :=
  ∀ {n} {Γ : List (HF.Formula n)} {α : Fin 7 → Fin n}, Force.extend α transportTests Γ →
    Ready Γ rs →
    ∀ {p t η r x C B T C' B' r' x' q Y}, Scope Γ α p t η r x C B T C' B' r' x' q →
      Old.Name Γ ⟨C,B,q⟩ x (α 0) Y → Replies Γ ⟨C',B',q⟩ q η Y r'

open private Line.rename_comp from Hub.ClassCost

private theorem transportStable : Stable transportTests := by
  have a : Stable licences := by
    intro m f g h
    simp only [licences,testAt,List.map_cons,List.map_nil,Measure.Pinned.registered,Line.rename_comp,
      Function.comp_def,h]
  have b : Stable fixedTheory := Stable.closedMap Hierarchy.FirstHead.CheckLow.rules _
  exact fun {_} f g e => Stable.append a b f g e

theorem ofMixed {rs : List Rule} (len : rs.length ≤ 2^229)
    (inc : Inclusion transportTests) (m : Mixed rs) : DC.Exclusion := by
  refine ofTransfers (Ψ:=GroundRules.extendBy rs transportTests) transportPaid transportCost
    (transportLength.trans (by decide)) inc ?_ ?_ ?_ transportStable
      (Stable.append (Stable.closedMap rs _) transportStable) ?_
  · refine Shared.append ⟨liveSeven,?_⟩ transportPaid
    intro a ha
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp ha
    rw [Line.read_ambient,Order.closed,Local.ambientRename,
      show (nm ∘ seven) ∘ (Fin.elim0 : Fin 0 → Fin 7) = Fin.elim0 from funext fun i => i.elim0]
    exact Stored.grow (atRanks (GroundRules.atInput rs z hz))
  · intro p hp
    rcases List.mem_append.mp hp with v | v
    · obtain ⟨z,_,rfl⟩ := List.mem_map.mp v
      have h := z.safe
      rw [price,Order.closed,depth_rename,GroundRules.Rule.sentence,depthClose]
      unfold K
      omega
    · exact transportCost p v
  · rw [GroundRules.extendBy,List.length_append,List.length_map]
    have := transportLength
    omega
  · intro n Γ α j
    have i : Force.extend α transportTests Γ := fun _ h => j _ (List.mem_append_right _ h)
    intro p t η r x C B T C' B' r' x' q Y scope name
    exact m i ((GroundRules.ready rs transportTests).map j) scope name

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion.PathName.Enumeration
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeInitialHistoryCombine

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeInitialHistoryMixRegion
section



/-! # Projection and amalgamation at two given regular stages

Carrier and edge tables are taken from the actual upper site. No
assumption that this site is the last distinguished stage is needed. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Power.Recode.Common.GeneralMix
open GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion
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
  table : SiteAt Γ w.carrier w.order b
  lt : Pf Γ (.mem θ b) 24

theorem Region.map (Z : Region Γ w θ H b M) (i : Force.extend f Γ Δ) :
    Region Δ (w.map f) (f θ) (f H) (f b) (f M) :=
  ⟨Z.lo.map i,Z.hi.map i,Z.env.map i,Graph.carryPair i Z.pair,Z.un.map i,
    Z.table.map i,carry i Z.lt⟩

/-- Reuse the single-site read, write and change-history lemmas. -/
theorem Region.upper (Z : Region Γ w θ H b M) : PathName.Coverage.Region Γ w b M :=
  ⟨Z.hi,Z.env,Z.pair,Z.un,Z.table⟩

theorem Region.change (Z : Region Γ w θ H b M) :
    Order.closed n Order.Change.law ∈ Γ := Z.upper.change

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Power.Recode.Common.GeneralMix
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeInitialHistoryMixRegion

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeInitialHistoryMixArea
section




/-! # Ground rank witnesses for the two stages of the history transfer -/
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

open private Coverage.stageRegular from Hub.CodeInitialHistoryStage
open Power.Recode.Common.GeneralMix (Region)
open Order.Compose (level renReg)
variable {α : Fin 7 → Fin n}
  {η C B T C' B' r' x' : Fin n}

/-- Restore level sets for both ordinals and retain the description of
the actual forcing used at the upper site. -/
theorem Scope.withArea (s : Scope Γ α p t η r x C B T C' B' r' x' q)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ H M, Region Δ ((⟨C',B',q⟩:Site n).map f) (f (α 5)) H (f (α 6)) M →
        Pf Δ .bot d) : Pf Γ .bot (max d (2^230)+2^221) := by
  have a := s.graph.upper.total (α 5)
  have i := Order.added (level (α 5).succ 0) Γ
  have b := (s.map i).graph.upper.total (α 6).succ
  let Ξ := level (α 5).succ 0 :: Γ.map (rename Fin.succ)
  let Θ := level (α 6).succ.succ 0 :: Ξ.map (rename Fin.succ)
  have j := Order.added (level (α 6).succ.succ 0) Ξ
  have ij := comp i j
  have k := Force.addContext Θ (.mem (α 5).succ.succ (α 6).succ.succ)
  have l := comp ij k
  have low := carry l (Coverage.stageRegular s.low)
  have high := carry l (Coverage.stageRegular s.high)
  rw [renReg] at low high
  have aa := carry (comp j k) a.opened.pf
  have bb := carry k b.opened.pf
  rw [Order.Compose.renLevel] at aa bb
  have base := (Short.Projected.siteGround s.high).map l
  have env := comparisonInputs s.high s.laws (Coverage.resources s.aux).2.2.2
  have z : Region _ ((⟨C',B',q⟩:Site n).map (Fin.succ ∘ Fin.succ))
      (α 5).succ.succ 1 (α 6).succ.succ 0 :=
    ⟨⟨base,low,pad aa (by decide)⟩,⟨base,high,pad bb (by decide)⟩,env.map l,
      (s.map l).graph.upper.pairs,(unions s.laws).map l,s.high.map l,get List.mem_cons_self⟩
  have rr := go l 1 0 z
  have o := rr.inlineProof (carry ij s.graph.toCore.critical)
  refine pad (a.elim (p:=.bot) (e:=max d (2^227)+4000) ?_ (of_decide_eq_true rfl)) (by omega)
  exact done (pad (b.elim (p:=.bot) (done o) (of_decide_eq_true rfl)) (by omega))

def lowRule : Rule :=
  Rule.induct (LowTag.claim (0:Fin 1)) (by decide) ((LowTag.size _).trans (by decide))

theorem Scope.withMixRegion (s : Scope Γ α p t η r x C B T C' B' r' x' q)
    (paid : Ready Γ [lowRule])
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
       ∀ H M, Region Δ ((⟨C',B',q⟩:Site n).map f) (f (α 5)) H (f (α 6)) M →
       Pf Δ (.all (LowTag.claim 0)) (2^101) → Pf Δ .bot d) :
    Pf Γ .bot (max d (2^245)+2^241) := by
  refine pad (s.withArea (d:=d) ?_) (by omega)
  intro m Δ f k H M Z
  exact go k H M Z (LowTag.proveAll Z.env.ground ((paid.map k) _ (.head _)))

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion.PathName.Enumeration
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeInitialHistoryMixArea

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeInitialHistoryMarkName
section



/-! # Earlier history name from later decisions

For each earlier tag p retain an active child b of X whose image u is
forced at the marked coordinate by every common extension of p and Z.
The support comes from the literal children of the checked length and
of the earlier range. -/
set_option pp.maxSteps 1800
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion.PathName.Enumeration.Readback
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
open Decide (carryCheck)
open Decide.Graph (carryPair)
open Atoms.EqLogic (active memAt eqAt)
open GroundRules (Ready Rule)
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {w V : Site n} {X T Z : Fin n} {f : Fin n → Fin m}
  {S Y F E σ p q r z c a i b u x y j H t v : Fin n}
local notation "op" => VonNeumannArithmetic.ordered

open private Line.rename_and Line.rename_ex Line.rename_comp
  from Hub.ClassCost
open Atoms.Equation (bounded allBounded domainDepth boundsDepth openOne)
open Hierarchy.FirstHead (renameAtomic)

def promised (V : Site n) (Z T p i u : Fin n) : HF.Formula n :=
  let v := V.map Fin.succ
  .all ((Force.valid v 0).imp ((edge v 0 Z.succ).imp ((edge v 0 p.succ).imp
    (Link v 0 T.succ i.succ u.succ))))

theorem promisedMap (f : Fin n → Fin m) :
    rename f (promised V Z T p i u) =
      promised (V.map f) (f Z) (f T) (f p) (f i) (f u) := by
  simp only [promised,rename,Link,tr,renameAtomic,SetArithmetic.three_map]
  rfl

def point (w V : Site n) (Z T X p i b u : Fin n) :=
  andF (Atoms.EqLogic.active w p b X) (promised V Z T p i u)

theorem pointMap (f : Fin n → Fin m) :
    rename f (point w V Z T X p i b u) =
      point (w.map f) (V.map f) (f Z) (f T) (f X) (f p) (f i) (f b) (f u) := by
  simp only [point,Line.rename_and,promisedMap]
  rfl

def fields (w V : Site n) (Z T X σ E r z c p a i b u : Fin n) :=
  andF (point w V Z T X p i b u) (andF (pairAt w p i b z)
    (andF (op z c r) (andF (doubleton p p c) (andF (Force.valid w p)
      (andF (.mem a σ) (andF (checkAt i a) (entry E b u)))))))

theorem fieldsMap (f : Fin n → Fin m) :
    rename f (fields w V Z T X σ E r z c p a i b u) =
      fields (w.map f) (V.map f) (f Z) (f T) (f X) (f σ) (f E) (f r) (f z) (f c) (f p) (f a) (f i) (f b) (f u) := by
  simp only [fields,Line.rename_and,pointMap,pairAt,tr,renameAtomic,
    SetArithmetic.three_map,Decide.renCheck]
  rfl

def clause (w V : Site n) (Z T X σ E r : Fin n) :=
  let j : Fin n → Fin (n+7) := Fin.succ ∘ Fin.succ ∘ Fin.succ ∘ Fin.succ ∘ Fin.succ ∘ Fin.succ ∘ Fin.succ
  ex (ex (ex (ex (ex (ex (ex (fields (w.map j) (V.map j) (j Z) (j T) (j X) (j σ) (j E) (j r) 6 5 4 3 2 1 0)))))))

theorem clauseMap (f : Fin n → Fin m) :
    rename f (clause w V Z T X σ E r) = clause (w.map f) (V.map f) (f Z) (f T) (f X) (f σ) (f E) (f r) := by
  simp only [clause,Line.rename_ex,fieldsMap]
  rfl

def filter := clause (n:=10) ⟨1,2,1⟩ ⟨3,4,1⟩ 5 6 7 8 9 0

theorem filterSize : depth filter ≤ 400 := by decide +kernel

def test : BoundedName.Test 9 := ⟨filter,by decide,filterSize.trans (by decide)⟩

def params (w V : Site n) (Z T X σ E : Fin n) : Fin 9 → Fin n :=
  Fin.cases w.carrier (Fin.cases w.order (Fin.cases V.carrier (Fin.cases V.order
    (Fin.cases Z (Fin.cases T (three X σ E))))))

theorem paramsMap (f : Fin n → Fin m) :
    f ∘ params w V Z T X σ E = params (w.map f) (V.map f) (f Z) (f T) (f X) (f σ) (f E) :=
  funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl fun j => j.elim0)))))))))

theorem evalRow (w V : Site n) (Z T X σ E r : Fin n) :
    test.atRow (params w V Z T X σ E) r = clause w V Z T X σ E r := by
  change rename _ (clause (n:=10) ⟨1,2,1⟩ ⟨3,4,1⟩ 5 6 7 8 9 0) = _
  rw [clauseMap]
  rfl

abbrev Name (Γ : List (HF.Formula n)) (w V : Site n) (Z T X σ E H F : Fin n) :=
  BoundedName.Table Γ test (params w V Z T X σ E) H F

theorem carryName (h : Name Γ w V Z T X σ E H F) (l : Force.extend f Γ Δ) :
    Name Δ (w.map f) (V.map f) (f Z) (f T) (f X) (f σ) (f E) (f H) (f F) := by
  unfold Name
  rw [← paramsMap]
  exact h.map l

structure Table (Γ : List (HF.Formula n)) (w V : Site n) (Z T S σ X E F : Fin n) : Prop where
  witnesses : ∃ I H, Pf Γ (Atoms.Equation.bounded w I S) 24 ∧
    HeadForcing.Dependent.Transition.Ground Γ w I X H ∧ Name Γ w V Z T X σ E H F

theorem Table.map (tab : Table Γ w V Z T S σ X E F) (l : Force.extend f Γ Δ) :
    Table Δ (w.map f) (V.map f) (f Z) (f T) (f S) (f σ) (f X) (f E) (f F) := by
  obtain ⟨I,H,h,g,u⟩ := tab.witnesses
  exact ⟨f I,f H,carry l h,g.map l,carryName u l⟩

theorem withTable (C : Short.Rules Γ w) (h : Ready Γ PathName.rules)
    (paid : Ready Γ [test.rule]) (V : Site n) (Z T S σ X E : Fin n)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ F, Table Δ (w.map f) (V.map f) (f Z) (f T) (f S) (f σ) (f X) (f E) F → Pf Δ .bot d) :
    Pf Γ .bot (max 626 d + 1200) := by
  refine pad (openOne (q:=.bot) (e:=max 626 d+1056)
    (allBounded C.E C.pair (unions h) w S S)
    ((domainDepth ..).trans (by decide)) (of_decide_eq_true rfl) ?_) (by omega)
  intro Θ j both
  have bound := both.left (Atoms.Mem.cap (boundsDepth ..) (by decide))
  have C' := C.map j
  have h' := h.map j
  refine pad (HeadForcing.Dependent.Transition.withGround (d:=d+96) (w.map Fin.succ)
    0 X.succ C'.E C'.pair (unions h') (pwr h') C'.zero ?_) (by omega)
  intro m Δ f k H g
  have c := comp j k
  let a := f ∘ Fin.succ
  refine BoundedName.withTable (P:=test) (paid.map c) List.mem_cons_self
    (params (w.map a) (V.map a) (a Z) (a T) (a X) (a σ) (a E)) H ?_
  intro l Ξ u r F tab
  rw [paramsMap] at tab
  exact go (comp c r) F ⟨u (f 0),u H,carry (comp k r) bound,g.map r,tab⟩

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion.PathName.Enumeration.Readback
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeInitialHistoryMarkName

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeHeadShortCone
section


/-! # The principal cone of the actual upper condition

Separate from the upper carrier using the edge graph. This single
selection supplies both the initial element of a short history and
the carrier bound used when cutting an arbitrary later refinement. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.HeadForcing.Dependent.Transition.Short
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename two)
open GraphKit (depth)
open Force (Pf K Site get pad ap carry comp edge carryValid)
open GraphCollect.Assemble.Gap.Early.Index.DC.First (chainJoin)
open GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion (SiteAt)
open Order.Compose (sub iffF Hit done)
open GroundRules (Ready Rule)
open private Line.rename_and Line.rename_ex from Hub.ClassCost

variable {n m d h : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {w W : Site n} {κ δ F z v y : Fin n} {rules : List Rule}

def coneLaw (W : Site n) (v F : Fin n) :=
  HF.Formula.all (iffF (.mem 0 F.succ)
    (andF (Force.valid (W.map Fin.succ) 0) (edge (W.map Fin.succ) 0 v.succ)))

structure Cone (Γ : List (HF.Formula n)) (W : Site n) (v F : Fin n) : Prop where
  law : Pf Γ (coneLaw W v F) 0

namespace Cone

def test : HF.Formula 3 := entry 1 0 2

def rule : Rule := Rule.separate (n:=2) test (by decide) (by decide)

theorem map (L : Cone Γ W v F) (i : Force.extend f Γ Δ) :
    Cone Δ (W.map f) (f v) (f F) := ⟨carry i L.law⟩

theorem read (L : Cone Γ W v F) (z : Fin n) :
    Hit Γ (iffF (.mem z F) (andF (Force.valid W z) (edge W z v))) 2 := by
  have b : Hit Γ (coneLaw W v F) 0 := ⟨L.law, of_decide_eq_true rfl⟩
  unfold coneLaw at b
  exact b.atSlot z

theorem valid (L : Cone Γ W v F) (hz : Pf Γ (.mem z F) d) :
    Pf Γ (Force.valid W z) (d+64) :=
  pad (((L.read z).left.ap hz).left.pf) (by omega)

theorem below (L : Cone Γ W v F) (hz : Pf Γ (.mem z F) d) :
    Pf Γ (edge W z v) (d+64) :=
  pad (((L.read z).left.ap hz).right.pf) (by omega)

theorem subset (L : Cone Γ W v F) : Pf Γ (sub F W.carrier) 512 := by
  have j := Order.added (.mem 0 F.succ) Γ
  have vz := (L.map j).valid (z:=0) (d:=0) (get List.mem_cons_self)
  exact pad ((done vz).imp.all (of_decide_eq_true rfl)) (by decide)

theorem put (L : Cone Γ W v F) (vz : Pf Γ (Force.valid W z) d)
    (zv : Pf Γ (edge W z v) h) : Pf Γ (.mem z F) (max d h+64) := by
  have t := (L.read z).right
  exact pad (ap t.pf (((done vz).leftRight (done zv)) t.assume.size)) (by omega)

theorem start (L : Cone Γ W v F) (O : Force.Preorder Γ W)
    (vv : Pf Γ (Force.valid W v) 512) : Pf Γ (.mem v F) (2^239) :=
  pad (L.put vv (ap (O.refl v) vv)) (by decide)

theorem extend (L : Cone Γ W v F) (O : Force.Preorder Γ W)
    (vv : Pf Γ (Force.valid W v) 512) (hz : Pf Γ (.mem z F) 512)
    (vy : Pf Γ (Force.valid W y) 512) (yz : Pf Γ (edge W y z) d) :
    Pf Γ (.mem y F) (max d (2^239)+1000) := by
  let P := Force.valid W z
  have i := Force.addContext Γ P
  have l := chainJoin (O.map i) (carryValid i vv) (get List.mem_cons_self)
    (carryValid i vy) (Order.extra P yz) (Order.extra P (L.below hz))
  exact pad (L.put vy (l.inlineProof (L.valid hz))) (by omega)

theorem projects (L : Cone Γ W v F) (a : SiteAt Γ w.carrier w.order κ)
    (b : SiteAt Γ W.carrier W.order δ) (lt : Pf Γ (.mem κ δ) (2^249)) :
    Projected.Projects Γ w W F κ :=
  Projected.projects a b lt (pad L.subset (by decide))

private theorem separate (ready : Ready Γ rules) (paid : rule ∈ rules) (W : Site n) (v : Fin n) :
    Pf Γ (ex (coneLaw (W.map Fin.succ) v.succ 0)) 6 := by
  have i : Rule.separate (n:=2) test (by decide) (by decide) ∈ rules := paid
  have h := ready.separate i W.carrier (two W.order v)
  simp only [PathSeparate.schema,Line.rename_ex,Line.rename_and,rename,test] at h
  exact h

theorem withCone (ready : Ready Γ rules) (paid : rule ∈ rules)
    (a : SiteAt Γ w.carrier w.order κ) (b : SiteAt Γ W.carrier W.order δ)
    (lt : Pf Γ (.mem κ δ) (2^249)) (vv : Pf Γ (Force.valid W v) 512)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ F, Cone Δ (W.map f) (f v) F → Pf Δ (.mem (f v) F) 0 →
        Projected.Projects Δ (w.map f) (W.map f) F (f κ) → Pf Δ .bot d) :
    Pf Γ .bot (max (2^239) d+128) := by
  let P := coneLaw (W.map Fin.succ) v.succ 0
  have i := Order.added P Γ
  have c : Cone (P :: Γ.map (rename Fin.succ)) (W.map Fin.succ) v.succ 0 :=
    ⟨get List.mem_cons_self⟩
  have init := c.start ((b.pre W.names).map i) (carryValid i vv)
  have j := Force.addContext (P :: Γ.map (rename Fin.succ)) (.mem v.succ 0)
  have e := comp i j
  have u := go e 0 (c.map j) (get List.mem_cons_self)
    ((c.map j).projects (w:=w.map Fin.succ) (a.map e) (b.map e) (carry e lt))
  have p : Pf (P :: Γ.map (rename Fin.succ)) .bot (max (2^239) d+3) :=
    (init.cut u).enlarge (of_decide_eq_true rfl) (by omega)
  exact pad ((separate ready paid W v).exE (q:=.bot) p
    (of_decide_eq_true rfl) (of_decide_eq_true rfl)) (by omega)

end Cone
end Q5Bounds.Frontend.SetProof.HeadForcing.Dependent.Transition.Short
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeHeadShortCone

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeHeadShortLookup
section


/-! # Reading a tagged row recovers the original ground fact

The projection is picked at insertion. A later activation may be
strictly below it, but must still lie below that very projection. -/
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

namespace Projected
open Search.Reflection.Operation.Forward.Joint
open Search.Reflection.Operation.Forward.Joint.Lookup.Listing
open GraphKit (depth_and depth_ex)
open Order.Compose (Hit Goal done)
open private Line.rename_and Line.rename_ex from Hub.ClassCost
variable {j k u' v' g a' b' : Fin n}
local notation "op" => VonNeumannArithmetic.ordered

def Lookup (Γ : List (HF.Formula n)) (w : Site n) (I F R κ T : Fin n) : Prop :=
  ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ q c, Pf Δ (Atoms.EqLogic.active (w.map f) q c (f T)) 512 →
    ∀ {e : Nat}, (∀ {l} {Ξ : List (HF.Formula l)} {g : Fin m → Fin l}, Force.extend g Δ Ξ →
      ∀ p x y r, Pf Ξ (op x y r) 24 → Pf Ξ (checkAt (g c) r) 512 →
        Pf Ξ (edge (w.map (g ∘ f)) (g q) p) 20000 →
        Fact Ξ (w.map (g ∘ f)) (g (f I)) (g (f F)) (g (f R)) (g (f κ)) p x y →
        Pf Ξ .bot e) → Pf Δ .bot (e+16000)

open private Union.single from Hub.CodeSiteRankPowerEntry

private theorem unpack (a : Hit Γ (clause w I F R κ r) 51)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ c l p s x y, Hit Δ (fields (w.map f) (f I) (f F) (f R) (f κ) (f r) c l p s x y) 0 →
      Pf Δ .bot e) : Pf Γ .bot (e+400) := by
  unfold clause at a
  refine pad (Union.single (d:=e+240) (Q:=.bot) a (of_decide_eq_true rfl) ?_) (by omega)
  intro _ k h₂ s₂
  refine pad (Union.single (d:=e+192) h₂ s₂ ?_) (by omega)
  intro _ l h₃ s₃
  refine pad (Union.single (d:=e+144) h₃ s₃ ?_) (by omega)
  intro _ m h₄ s₄
  refine pad (Union.single (d:=e+96) h₄ s₄ ?_) (by omega)
  intro _ o h₅ s₅
  refine pad (Union.single (d:=e+48) h₅ s₅ ?_) (by omega)
  intro _ p h₆ s₆
  refine pad (Union.single (d:=e) h₆ s₆ ?_) (by omega)
  intro Ξ z d _
  exact go (comp k (comp l (comp m (comp o (comp p z))))) 5 4 3 2 1 0 d

theorem read (C : Rules Γ w)
    (tbl : Table Γ test (args w I F R κ) H T) : Lookup Γ w I F R κ T := by
  intro m Δ f j p b obs e go
  refine pad ((tbl.map j).readAt (d:=e+15000) (q:=.bot) obs (of_decide_eq_true rfl) ?_) (by omega)
  intro l Ξ g k t r pair mark _ h
  have jk := comp j k
  rw [←Function.comp_assoc,params,atRow] at h
  refine pad (unpack (e:=e+14000) h ?_) (by omega)
  intro o Θ α z c d q s x y row
  have all := comp jk z
  have kz := comp k z
  have pair' : Pf Θ (op (α (g b)) (α t) (α r)) 24 := carry z pair
  have mark' : Pf Θ (Filter.mark (w.map (α ∘ g ∘ f)) (α (g p)) (α t)) 24 := carry z mark
  unfold fields at row
  obtain ⟨link,ck⟩ := Comparison.identify (C.E.map all)
    row.right.left.left.pf row.right.left.right.pf row.right.right.left.right.pf pair' mark'
  have h := row.right.right.right
  have fact : Fact Θ (w.map (α ∘ g ∘ f)) (α (g (f I))) (α (g (f F))) (α (g (f R)))
      (α (g (f κ))) q x y :=
    ⟨pad row.right.right.left.left.pf (by decide),pad h.left.left.pf (by decide),
      pad h.left.right.pf (by decide),pad h.right.left.pf (by decide),pad h.right.right.pf (by decide)⟩
  let P := checkAt (α (g b)) s
  have ext := Force.addContext Θ P
  have yes := go (comp kz ext) q x y s (Order.extra P row.left.pf) (get List.mem_cons_self)
    (Order.extra P link) (fact.map ext)
  exact pad (yes.inlineProof ck) (by omega)

theorem withName {rules : List GroundRules.Rule} (ready : GroundRules.Ready Γ rules)
    (paid : test.rule ∈ rules) (C : Rules Γ w)
    (un : Atoms.Equation.Unions Γ) (pwr : Order.closed n Hierarchy.FirstHead.powerLaw ∈ Γ)
    (rows : Dense Γ W I F R) (proj : Projects Γ w W F κ)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ → ∀ T,
      Lookup Δ (w.map f) (f I) (f F) (f R) (f κ) T →
      Density Δ (w.map f) (W.map f) (f I) (f F) T (f κ) → Pf Δ .bot d) :
    Pf Γ .bot (max 626 d + 672) := by
  refine pad (Normal.withBounds (d:=d+96) w I F C.E C.pair un pwr C.checks ?_) (by omega)
  intro m Δ f j J V H L b
  refine BoundedName.withTable (P:=test) (ready.map j) paid (args (w.map f) (f I) (f F) (f R) (f κ)) H ?_
  intro l Ξ g k T tbl
  rw [params] at tbl
  have jk := comp j k
  exact go jk T (read (C.map jk) tbl)
    (density (W:=W.map (g ∘ f)) (b.map k) (C.map jk) tbl (fun i => rows (comp jk i)) (fun i => proj (comp jk i)))
end Projected
end Short
end Dependent.Transition
end Q5Bounds.Frontend.SetProof.HeadForcing
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeHeadShortLookup

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeHeadShortSelect
section



/-! # The ground relation of decisions below an upper condition

An index x and a condition y qualify when y forces an entry of S
at a check of x, with output a child active in Y at y itself.
For a singleton-tagged Y, its own lookup therefore supplies the
origin of the output. The registration has four free parameters.
Its bounding set only needs to contain the product of I and F. -/
set_option pp.maxSteps 1800
noncomputable section
namespace Q5Bounds.Frontend.SetProof.HeadForcing.Dependent.Transition.Short.Origin
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename two three)
open GraphKit (depth depth_rename depth_and depth_ex)
open Force (Pf K Site get pad ap carry comp checkAt edge carryEdge carryValid)
open Atoms.EqLogic (eqAt memAt carryEq carryActive)
open Foundation (carryMem)
open GraphCollect.Assemble.Gap.Early.Index.DC.First
open Q5Bounds.Choice (seqFormula)
open Decide (carryCheck)
open Decide.Graph (carryPair)
open Order.Compose (Hit Goal done iffF)
open GroundRules (Ready Rule)
open private Line.rename_and Line.rename_ex Line.rename_comp
  from Hub.ClassCost
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {W : Site n} {f : Fin n → Fin m} {rules : List Rule}
  {v z y j b x r c u I J F R B Y S : Fin n}
local notation "op" => VonNeumannArithmetic.ordered

open Source.Forcing.Realize.Critical (forceDepth)
open Hierarchy.FirstHead (renameAtomic)

def fields (W : Site n) (Y S x y j b : Fin n) :=
  andF (checkAt j x) (andF (Atoms.EqLogic.active W y b Y) (Link W y S j b))

def decision (W : Site n) (Y S x y : Fin n) :=
  let f : Fin n → Fin (n+2) := Fin.succ ∘ Fin.succ
  ex (ex (fields (W.map f) (f Y) (f S) (f x) (f y) 1 0))

def selects (W : Site n) (Y S r : Fin n) :=
  let f : Fin n → Fin (n+2) := Fin.succ ∘ Fin.succ
  ex (ex (andF (op 1 0 (f r)) (decision (W.map f) (f Y) (f S) 1 0)))

def describes (W : Site n) (Y S B R : Fin n) :=
  HF.Formula.all (iffF (.mem 0 R.succ)
    (andF (.mem 0 B.succ) (selects (W.map Fin.succ) Y.succ S.succ 0)))

theorem fieldsMap (f : Fin n → Fin m) : rename f (fields W Y S x y j b) =
    fields (W.map f) (f Y) (f S) (f x) (f y) (f j) (f b) := by
  simp only [fields,Line.rename_and,Decide.renCheck,Link,tr,renameAtomic,SetArithmetic.three_map]
  rfl

theorem decisionMap (f : Fin n → Fin m) : rename f (decision W Y S x y) =
    decision (W.map f) (f Y) (f S) (f x) (f y) := by
  simp only [decision,Line.rename_ex,fieldsMap]
  rfl

theorem selectsMap (f : Fin n → Fin m) : rename f (selects W Y S r) =
    selects (W.map f) (f Y) (f S) (f r) := by
  simp only [selects,Line.rename_ex,Line.rename_and,decisionMap]
  rfl

theorem describesMap (f : Fin n → Fin m) : rename f (describes W Y S B R) =
    describes (W.map f) (f Y) (f S) (f B) (f R) := by
  simp only [describes,iffF,rename,Line.rename_and,selectsMap]
  rfl

theorem fieldsSize (W : Site n) (Y S x y j b : Fin n) :
    depth (fields W Y S x y j b) ≤ 210 := by
  have l : depth (Link W y S j b) ≤ 182 :=
    (forceDepth (entry 0 1 2) y W.carrier W.order (three S j b)).trans (by decide +kernel)
  have a := Atoms.EqLogic.activeDepth W y b Y
  have c := Decide.CheckSeparation.checkHeight j x
  rw [fields,depth_and,depth_and]
  omega

theorem decisionSize (W : Site n) (Y S x y : Fin n) :
    depth (decision W Y S x y) ≤ 216 := by
  unfold decision
  rw [depth_ex,depth_ex]
  exact Nat.add_le_add_right (Nat.add_le_add_right (fieldsSize ..) 3) 3

theorem selectsSize (W : Site n) (Y S r : Fin n) :
    depth (selects W Y S r) ≤ 230 := by
  have h := decisionSize ((W.map Fin.succ).map Fin.succ) Y.succ.succ S.succ.succ 1 0
  have a := Decide.Graph.ordDepth (1 : Fin (n+2)) 0 r.succ.succ
  change depth (ex (ex (andF (op 1 0 r.succ.succ)
    (decision ((W.map Fin.succ).map Fin.succ) Y.succ.succ S.succ.succ 1 0)))) ≤ 230
  rw [depth_ex,depth_ex,depth_and]
  omega

theorem describesSize (W : Site n) (Y S B R : Fin n) :
    depth (describes W Y S B R) ≤ 250 := by
  have z := selectsSize (W.map Fin.succ) Y.succ S.succ 0
  simp only [describes,depth,iffF,depth_and]
  omega

def filter : HF.Formula 5 := selects ⟨1,2,1⟩ 3 4 0

def rule : Rule := Rule.separate (n:=4) filter (by decide)
  ((selectsSize ..).trans (by decide))

structure Table (Γ : List (HF.Formula n)) (W : Site n) (Y S I F B R : Fin n) : Prop where
  pairs : Normal.ProductBound Γ I F B
  law : Pf Γ (describes W Y S B R) 0

theorem Table.map (t : Table Γ W Y S I F B R) (i : Force.extend f Γ Δ) :
    Table Δ (W.map f) (f Y) (f S) (f I) (f F) (f B) (f R) :=
  ⟨Normal.ProductBound.map t.pairs i, by rw [← describesMap]; exact carry i t.law⟩

theorem Table.row (t : Table Γ W Y S I F B R) (r : Fin n) :
    Hit Γ (iffF (.mem r R) (andF (.mem r B) (selects W Y S r))) 2 := by
  have p := Hit.mk t.law ((describesSize ..).trans (by decide))
  unfold describes at p
  have u := p.atSlot r
  simp only [iffF,rename,Line.rename_and,selectsMap] at u
  exact u

private theorem separate (ready : Ready Γ rules) (paid : rule ∈ rules)
    (W : Site n) (Y S B : Fin n) :
    Pf Γ (ex (describes (W.map Fin.succ) Y.succ S.succ B.succ 0)) 10 := by
  have i : Rule.separate (n:=4) filter (by decide)
      ((selectsSize ..).trans (by decide)) ∈ rules := paid
  have h := ready.separate i B (Fin.cases W.carrier (three W.order Y S))
  simp only [PathSeparate.schema,Line.rename_ex,Line.rename_and,rename,filter,selectsMap] at h
  exact h

theorem withTable (ready : Ready Γ rules) (paid : rule ∈ rules) (C : Rules Γ W)
    (un : Atoms.Equation.Unions Γ) (pwr : Order.closed n Hierarchy.FirstHead.powerLaw ∈ Γ)
    (Y S I F : Fin n)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ B R, Table Δ (W.map f) (f Y) (f S) (f I) (f F) B R → Pf Δ .bot d) :
    Pf Γ .bot (max 10 d+240) := by
  refine pad (Normal.withProduct (d:=max 10 d+48) I F C.E C.pair un pwr ?_) (by omega)
  intro m Δ f j H g
  let A := describes ((W.map f).map Fin.succ) (f Y).succ (f S).succ H.succ 0
  have k := Order.added A Δ
  have h := go (comp j k) H.succ 0 ⟨g.map k,get List.mem_cons_self⟩
  have sz : depth (ex A) ≤ 430 := by
    have a : depth A ≤ 250 := describesSize ..
    rw [depth_ex]; omega
  exact (separate (ready.map j) paid (W.map f) (f Y) (f S) H).exE (q:=.bot) h
    (Order.room sz) (of_decide_eq_true rfl)

private theorem addDecision (ck : Pf Γ (checkAt j x) 512)
    (act : Pf Γ (Atoms.EqLogic.active W y b Y) 512) (link : Pf Γ (Link W y S j b) d) :
    Pf Γ (decision W Y S x y) (max 512 d+72) := by
  have h : Goal Γ (decision W Y S x y) (max 512 d+72) := by
    unfold decision
    refine Goal.witness (d:=max 512 d+60) j ?_
    rw [Line.rename_ex]
    refine Goal.witness (d:=max 512 d+48) b ?_
    rw [fieldsMap,fieldsMap]
    exact ((done ck).leftRight ((done act).leftRight (done link))).raise (by omega)
  exact h ((decisionSize ..).trans (by decide))

private theorem present (xy : Pf Γ (op x y r) 0)
    (h : Pf Γ (decision W Y S x y) d) : Pf Γ (selects W Y S r) (d+48) := by
  have t : Goal Γ (selects W Y S r) (d+48) := by
    unfold selects
    refine Goal.witness (d:=d+36) x ?_
    rw [Line.rename_ex]
    refine Goal.witness (d:=d+24) y ?_
    simp only [Line.rename_and,decisionMap]
    exact ((done xy).leftRight (done h)).raise (by omega)
  exact t ((selectsSize ..).trans (by decide))

theorem Table.put (t : Table Γ W Y S I F B R) (pair : Order.pairLaw n ∈ Γ)
    (ix : Pf Γ (.mem x I) 24) (fy : Pf Γ (.mem y F) 24)
    (ck : Pf Γ (checkAt j x) 512) (act : Pf Γ (Atoms.EqLogic.active W y b Y) 512)
    (link : Pf Γ (Link W y S j b) d) : Pf Γ (entry R x y) (max 512 d+400) := by
  refine pad (Atoms.Equation.openOne (q:=entry R x y) (e:=max 512 d+300)
    (Order.makePairs pair x y) (of_decide_eq_true rfl) (of_decide_eq_true rfl) ?_) (by omega)
  intro Δ k xy
  have bound := t.pairs k x.succ y.succ 0 (carry k ix) (carry k fy) (pad xy (by decide))
  have h := (t.map k).row 0
  have w := carry k (addDecision ck act link)
  rw [decisionMap] at w
  have r := present xy w
  have m := ap h.right.pf (((done bound).leftRight (done r)) h.right.assume.size)
  exact pad (Decide.Graph.entryIntro xy m) (by omega)
end Q5Bounds.Frontend.SetProof.HeadForcing.Dependent.Transition.Short.Origin
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeHeadShortSelect
