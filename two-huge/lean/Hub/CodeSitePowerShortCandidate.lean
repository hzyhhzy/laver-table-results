import Hub.CodeSitePowerShortRecords
import Hub.CodeSiteChooseRows
import Hub.ForcingCrossStep
import Hub.CodeJointProjectedRank
import Hub.CodeSiteChooseEmpty
import Hub.CodeSiteChooseCollectVacant
import Hub.ForcingHierarchyGuard
import Hub.CodeUnionQuotient
import Hub.CodeNumericCheck
import Hub.CodeGroundReflection
import Hub.CodeChainActive
import Two.Theory
import Hub.ForcingMeasureMonotone
import Hub.CodeDecoderExchange
import Hub.CodeSiteBuildRows

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSitePowerShortCandidate
section




/-! Project the selector graph, including the starting pair, and build the mixed condition with the prescribed cut. -/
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

open GroundRules (Ready Rule)
open Order.Compose (iffF ordOfReg)
open HeadForcing.Normal (ProductBound withProduct)
open HeadForcing.Dependent.Transition (carryHistory carryPrefix)
open HeadForcing.Dependent.Transition.Short (Rules)
open Hierarchy.FirstHead (powerLaw)
open Prepared.Bearing.HeadSite.Five.Mixing (spec specMap specSize headCut mixRule)
open private Prepared.Bearing.HeadSite.Five.inRank
  from Hub.CodeSiteChooseFire
open GraphKit.Orders (inLevelF)
namespace MixedHistory.Projected
variable {K₀ G E L k : Fin n} {laws : List Rule}

/-- Forget the index for purposes of inserting rows, retaining the
whole graph G for the later support and consistency proofs. -/
def body (G r j q k x h : Fin n) :=
  andF (op j q k) (andF (op k x h) (andF (.mem h G) (op q x r)))

def traced (G r : Fin n) :=
  let f : Fin n → Fin (n+5) := Fin.succ ∘ Fin.succ ∘ Fin.succ ∘ Fin.succ ∘ Fin.succ
  ex (ex (ex (ex (ex (body (f G) (f r) 4 3 2 1 0)))))

def pick (G v t r : Fin n) := orF (op v t r) (traced G r)

def describes (G v t B E : Fin n) :=
  HF.Formula.all (iffF (.mem 0 E.succ)
    (andF (.mem 0 B.succ) (pick G.succ v.succ t.succ 0)))

theorem bodyMap (f : Fin n → Fin m) :
    rename f (body G r j q k x h) = body (f G) (f r) (f j) (f q) (f k) (f x) (f h) := by
  simp only [body,Line.rename_and]
  rfl

theorem traceMap (f : Fin n → Fin m) :
    rename f (traced G r) = traced (f G) (f r) := by
  simp only [traced,Line.rename_ex,bodyMap]
  rfl

theorem pickMap (f : Fin n → Fin m) :
    rename f (pick G v t r) = pick (f G) (f v) (f t) (f r) := by
  simp only [pick,orF,rename,traceMap]
  rfl

theorem describesMap (f : Fin n → Fin m) :
    rename f (describes G v t B E) = describes (f G) (f v) (f t) (f B) (f E) := by
  simp only [describes,iffF,rename,Line.rename_and,pickMap]
  rfl

def filter : HF.Formula 4 := pick 1 2 3 0

theorem filterSize : depth filter ≤ 80 := by decide +kernel

theorem pickSize (G v t r : Fin n) : depth (pick G v t r) ≤ 80 := by
  have h := (depth_rename (Fin.cases r (three G v t)) filter).le.trans filterSize
  unfold filter at h
  rw [pickMap] at h
  exact h

theorem describesSize (G v t B E : Fin n) : depth (describes G v t B E) ≤ 128 := by
  have h := pickSize G.succ v.succ t.succ 0
  simp only [describes,iffF,depth_and,depth]
  omega

def rule : Rule := Rule.separate (n:=3) filter (by decide) (filterSize.trans (by decide))

structure Image (Γ : List (HF.Formula n)) (w : Site n) (C G v t B E : Fin n) : Prop where
  pairs : ProductBound Γ C w.carrier B
  law : Pf Γ (describes G v t B E) 0

theorem Image.map (t' : Image Γ w C G v t B E) (k : Force.extend f Γ Δ) :
    Image Δ (w.map f) (f C) (f G) (f v) (f t) (f B) (f E) :=
  ⟨ProductBound.map t'.pairs k,by rw [← describesMap]; exact carry k t'.law⟩

theorem Image.row (t' : Image Γ w C G v t B E) (r : Fin n) :
    Hit Γ (iffF (.mem r E) (andF (.mem r B) (pick G v t r))) 2 := by
  have p := Hit.mk t'.law ((describesSize ..).trans (by decide))
  unfold describes at p
  have b := p.atSlot r
  simp only [iffF,rename,Line.rename_and,pickMap] at b
  exact b

private theorem separate (h : Ready Γ laws) (paid : rule ∈ laws) (G v t B : Fin n) :
    Pf Γ (ex (describes G.succ v.succ t.succ B.succ 0)) 8 := by
  have j : Rule.separate (n:=3) filter (by decide) (filterSize.trans (by decide)) ∈ laws := paid
  have k := h.separate j B (three G v t)
  simp only [PathSeparate.schema,Line.rename_ex,Line.rename_and,rename,filter,pickMap] at k
  exact k

theorem withImage (h : Ready Γ laws) (paid : rule ∈ laws) (Z : Region Γ w θ H b M)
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
  exact (separate (h.map k) paid (f G) (f v) (f t) D).exE
    (q:=.bot) ans (Order.room sz) (of_decide_eq_true rfl)

private theorem tracedRow (key : Pf Γ (op j q k) 0) (row : Pf Γ (op k x h) 0)
    (mem : Pf Γ (.mem h G) (2^240+500)) (tag : Pf Γ (op q x r) 0) :
    Goal Γ (traced G r) (2^240+632) := by
  unfold traced
  refine Goal.witness (d:=2^240+620) j ?_
  simp only [Line.rename_ex,bodyMap]
  refine Goal.witness (d:=2^240+608) q ?_
  simp only [Line.rename_ex,bodyMap]
  refine Goal.witness (d:=2^240+596) k ?_
  simp only [Line.rename_ex,bodyMap]
  refine Goal.witness (d:=2^240+584) x ?_
  rw [Line.rename_ex,bodyMap]
  refine Goal.witness (d:=2^240+572) h ?_
  rw [bodyMap]
  exact (done key).leftRight ((done row).leftRight ((done mem).leftRight (done tag)))

private theorem Image.within (t' : Image Γ w C G v t B E)
    (vq : Pf Γ (.mem q C) 512) (vx : Pf Γ (Force.valid w x) 512)
    (tag : Pf Γ (op q x r) 0) : Pf Γ (.mem r B) 2400 := by
  let A := HF.Formula.mem q C
  let X := Force.valid w x
  have k := comp (Force.addContext Γ A) (Force.addContext _ X)
  have val := t'.pairs k q x r (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
    (pad (Order.extra X (Order.extra A tag)) (by decide))
  exact pad ((val.inlineProof (Order.extra A vx)).inlineProof vq) (by decide)

private theorem Image.write (t' : Image Γ w C G v t B E)
    (pair : Order.pairLaw n ∈ Γ) (vq : Pf Γ (.mem q C) 512) (vx : Pf Γ (Force.valid w x) 512)
    (insert : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ r, Pf Δ (op (f q) (f x) r) 0 → Pf Δ (pick (f G) (f v) (f t) r) (2^240+650)) :
    Pf Γ (entry E q x) (2^240+900) := by
  refine pad (Atoms.Equation.openOne (q:=entry E q x) (e:=2^240+810) (Order.makePairs pair q x)
    (of_decide_eq_true rfl) (of_decide_eq_true rfl) ?_) (by decide)
  intro Δ i pr
  have row := (t'.map i).row 0
  have a := (t'.map i).within (carry i vq) (carryValid i vx) pr
  have b := insert i 0 pr
  have yes := ap row.right.pf (((done a).leftRight (done b)) row.right.assume.size)
  exact pad (Decide.Graph.entryIntro pr yes) (by decide)

theorem Image.initial (t' : Image Γ w C G v t B E)
    (pair : Order.pairLaw n ∈ Γ) (vv : Pf Γ (.mem v C) 512) (vt : Pf Γ (Force.valid w t) 512) :
    Pf Γ (entry E v t) (2^240+900) := by
  refine t'.write pair vv vt ?_
  intro m Δ f i r tag
  have sz := (pickSize (f G) (f v) (f t) r).trans (by decide : 80 ≤ 430)
  unfold pick at sz
  exact pad (Greatest.Permutation.Switch.left tag sz) (by decide)

theorem Image.fromTable (t' : Image Γ w C G v t B E)
    (pair : Order.pairLaw n ∈ Γ) (vq : Pf Γ (.mem q C) 512) (vx : Pf Γ (Force.valid w x) 512)
    (key : Pf Γ (op j q k) 0) (row : Pf Γ (op k x h) 0)
    (mem : Pf Γ (.mem h G) (2^240+500)) : Pf Γ (entry E q x) (2^240+900) := by
  refine t'.write pair vq vx ?_
  intro m Δ f i r tag
  have sz := (pickSize (f G) (f v) (f t) r).trans (by decide : 80 ≤ 430)
  have tr := tracedRow (j:=f j) (q:=f q) (k:=f k) (x:=f x) (h:=f h) (G:=f G)
    (carry i key) (carry i row) (carry i mem) tag
  unfold pick at sz
  have z : depth (traced (f G) r) ≤ 430 := by
    unfold orF at sz
    simp only [depth] at sz
    omega
  exact pad (Greatest.Permutation.Switch.right (tr z) sz) (by decide)

private theorem cut (Z : Region Γ w θ H b M) (S : Slice Γ θ β σ C R κ)
    (vv : Pf Γ (.mem v C) 512) (h : Pf Γ (spec z M v C w.carrier θ E) 0) :
    Pf Γ (cutF z θ v) (2^158) := by
  let P := HF.Formula.mem v C
  let V := Order.Compose.level b M
  have i := comp (Force.addContext Γ P) (Force.addContext _ V)
  have a := Z.map i
  have lo := Prepared.Bearing.HeadSite.Five.inRank (D:=C) (s:=θ) (y:=v)
    (pad (S.map i).choice.carrier (by decide)) (get (.tail _ List.mem_cons_self))
  have c := headCut a.env (ordOfReg a.lo.reg) (ordOfReg a.hi.reg)
    (pad a.lt (by decide)) (get List.mem_cons_self) (Order.extra V (Order.extra P h)) lo
  exact pad ((c.inlineProof (Order.extra P Z.hi.lev)).inlineProof vv) (by decide)

theorem withCandidate (ready : Ready Γ laws) (paid : mixRule ∈ laws)
    (Z : Region Γ w θ H b M) (S : Slice Γ θ β σ C R κ)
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

/-- All registered tails are covered wherever their selector is active.
For the initial pair the selector is exactly the retained head v. -/
def Secures (Γ : List (HF.Formula n)) (w : Site n) (C E z : Fin n) : Prop :=
  ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ q x, Pf Δ (.mem q (f C)) 512 → Pf Δ (Force.valid (w.map f) x) 512 →
      Pf Δ (entry (f E) q x) (2^240+900) →
      Pf Δ (covers (w.map f) (f z) q x) (2^242)

theorem Secures.map (h : Secures Γ w C E z) (i : Force.extend f Γ Δ) :
    Secures Δ (w.map f) (f C) (f E) (f z) := fun j => h (comp i j)

theorem Image.covered (t' : Image Γ w C G v t B E)
    (pair : Order.pairLaw n ∈ Γ) (ok : Secures Γ w C E z) :
    Records.Covered Γ w C G z := by
  intro m Δ f i j q k x r vq vx key row mem
  have hit := (t'.map i).fromTable (Decide.Graph.carryPair i pair) vq vx key row mem
  exact pad (ok i q x vq vx hit) (by decide)

theorem Image.first (t' : Image Γ w C G v t B E)
    (Z : Region Γ w θ H b M) (low : LowTag.Cut Γ t θ H p)
    (high : Force.Preorder Γ w) (vv : Pf Γ (.mem v C) 512)
    (vt : Pf Γ (Force.valid w t) 512) (vz : Pf Γ (Force.valid w z) 512)
    (cz : Pf Γ (cutF z θ v) 0) (ok : Secures Γ w C E z) :
    Pf Γ (edge w z t) (2^244) := by
  have l : LowTag.Cut Γ z θ H v :=
    ⟨Z.lo,⟨pad cz (by decide),small (GraphKit.Orders.dep_cut ..)⟩,low.incl⟩
  have zv := (l.projects (w:=w) Z.hi Z.lt Z.table Z.pair vz).2.2
  have zz := ap (high.refl z) vz
  have cv : Pf Γ (covers w z v t) (2^242) :=
    ok (Atoms.EqLogic.keep (fun _ h => h)) v t vv vt (t'.initial Z.pair vv vt)
  let P := covers w z v t
  have e := useCover (w:=w) (q:=z) (a:=v) (s:=t) (get (Γ:=P :: Γ) List.mem_cons_self)
    (Order.extra P vz) (Order.extra P zz) (Order.extra P zv)
  exact pad (e.inlineProof cv) (by decide)

structure Verified (Γ : List (HF.Formula n)) (w : Site n) (C E z : Fin n) : Prop where
  valid : Pf Γ (Force.valid w z) moveBudget
  secure : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    Pf Δ (Force.valid (w.map f) (f z)) 512 → Secures Δ (w.map f) (f C) (f E) (f z)

/-- The only remaining obligations for the explicit mixed set. -/
def Safe (Ω : List (HF.Formula 1)) : Prop :=
  ∀ {n} {Γ : List (HF.Formula n)} {α : Fin 19 → Fin n}
    {θ H u β M t y σ C R κ p X D U B T K₀ L G F E z},
    Query Ω Γ α θ H u β M t y σ C R κ p X D →
    Names Γ ⟨C,R,θ,targetSite α,u,σ,y⟩ X U B T →
    ∀ i a s v, (Pf Γ (.mem i σ) 24 ∨ i = σ) → Pf Γ (checkAt a i) 24 →
      Pf Γ (.mem v C) 512 → Pf Γ (entry R v p) (2^239+18) →
      Pf Γ (History ⟨C,R,α 16⟩ v a X s) (2^247) →
      Pf Γ (GoodAt ⟨C,R,α 16⟩ v a s U B T D) (2^247) →
    Records.Table Γ ⟨C,R,θ,targetSite α,u,σ,y⟩ i v s K₀ L G →
    Image Γ (targetSite α) C G v t F E →
    Pf Γ (spec z M v C (α 14) θ E) 0 → Pf Γ (cutF z θ v) 0 →
    Verified Γ (targetSite α) C E z

def fees : List Rule := [rule,mixRule]

theorem Safe.bound (paid : ∀ r ∈ fees, closedAtInput r.sentence ∈ Ω)
    (safe : Safe Ω) : Records.Bound Ω := by
  intro n Γ α θ H u β M t y σ C R κ p X D U B T K₀ L G a names i b s v hi cb vv vp hist ok tab e go
  have h : Ready Γ fees := fun r hr => BoundedName.receipt a.scope (paid r hr) _ List.mem_cons_self
  refine pad (withImage (d:=max moveBudget e + 2^242) h List.mem_cons_self
    a.zone a.paid.basis.power C G v t ?_) (by omega)
  intro m Δ f j F E image
  have r := a.map j
  refine pad (withCandidate (d:=max moveBudget e+2^240) (h.map j)
    (.tail _ List.mem_cons_self) r.zone r.slice (carry j vv) E ?_) (by omega)
  intro o Ξ g l z desc cz
  have jl := comp j l
  have r' := a.map jl
  have hi' : Pf Ξ (.mem (g (f i)) (g (f σ))) 24 ∨ g (f i) = g (f σ) := by
    rcases hi with lt | eq
    · have lt' := carry jl lt
      exact .inl lt'
    · exact .inr (congrArg (g ∘ f) eq)
  have vv' := carry jl vv
  have vp' := carry jl vp
  have image' := image.map l
  have cb' := carryCheck jl cb
  have hist' := carryHistory jl hist
  have ok' := carryPrefix jl ok
  have valid := safe r' (names.map jl) (g (f i)) (g (f b)) (g (f s)) (g (f v)) hi'
    cb' vv' vp' hist' ok'
    (tab.map jl) image' desc cz
  let P := Force.valid (targetSite ((g ∘ f) ∘ α)) z
  have k := Force.addContext Ξ P
  have vz : Pf (P :: Ξ) P 512 := get List.mem_cons_self
  have r'' := r'.map k
  have image'' := image'.map k
  have guard : Secures (P :: Ξ) (targetSite ((g ∘ f) ∘ α)) (g (f C)) (g E) z :=
    valid.secure k vz
  have first := image''.first r''.zone r''.start.cut (Union.preorderAt r''.scope)
    (Order.extra P vv') r''.live vz (Order.extra P cz) guard
  have reply := go (comp jl k) z vz (pad (Order.extra P cz) (by decide)) first
    (image''.covered r''.zone.pair guard)
  exact pad (Greatest.Permutation.cite (Q:=.bot) valid.valid
    (of_decide_eq_true rfl) (of_decide_eq_true rfl) reply) (by unfold moveBudget; omega)

theorem Safe.history (paid : ∀ r ∈ Records.rule :: fees, closedAtInput r.sentence ∈ Ω)
    (safe : Safe Ω) : HistoryClosure Ω :=
  Mixing.history (Records.Bound.mixing (paid _ List.mem_cons_self)
    (safe.bound (fun r hr => paid r (.tail _ hr))))

end MixedHistory.Projected

open Greatest.Permutation (cite pairInj changeFirst)
open private Union.single from Hub.CodeSiteRankPowerEntry
namespace MixedHistory.Projected
variable {G E L K₀ F k J : Fin n}

private theorem fromBody (eq : Order.EqEnv Γ)
    (h' : Hit Γ (body G r j q k x h) 0) (tag : Pf Γ (op p y r) 24) :
    Pf Γ (op j p k) 14000 ∧ Pf Γ (entry G k y) 14000 := by
  unfold body at h'
  obtain ⟨qp,xy⟩ := pairInj eq h'.right.right.right.pf tag
  have a := changeFirst eq (op (1:Fin 3) 0 2) (of_decide_eq_true rfl) (two j k) qp
    h'.left.pf
  have e := Decide.Graph.entryIntro h'.right.left.pf h'.right.right.left.pf
  have b := changeFirst eq (entry (1:Fin 3) 2 0) (of_decide_eq_true rfl) (two G k) xy e
  exact ⟨pad a (by decide),pad b (by decide)⟩

private theorem openTrace (h : Hit Γ (traced G r) e)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ j q k x a, Hit Δ (body (f G) (f r) j q k x a) 0 → Pf Δ .bot d) :
    Pf Γ .bot (max e d + 240) := by
  unfold traced at h
  refine pad (Union.single (Q:=.bot) (d:=d+192) h (of_decide_eq_true rfl) ?_) (by omega)
  intro _ j₁ h₁ _
  refine pad (Union.single (Q:=.bot) (d:=d+144) h₁ (of_decide_eq_true rfl) ?_) (by omega)
  intro _ j₂ h₂ _
  refine pad (Union.single (Q:=.bot) (d:=d+96) h₂ (of_decide_eq_true rfl) ?_) (by omega)
  intro _ j₃ h₃ _
  refine pad (Union.single (Q:=.bot) (d:=d+48) h₃ (of_decide_eq_true rfl) ?_) (by omega)
  intro _ j₄ h₄ _
  refine pad (Union.single (Q:=.bot) (d:=d) h₄ (of_decide_eq_true rfl) ?_) (by omega)
  intro _ j₅ h₅ _
  exact go (comp j₁ (comp j₂ (comp j₃ (comp j₄ j₅)))) 4 3 2 1 0 h₅

private theorem splitHere (eq : Order.EqEnv Γ)
    (tag : Pf Γ (op p y r) 24) (hit : Pf Γ (pick G v t r) 256)
    (initial : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      Pf Δ (.eq (f v) (f p)) 0 → Pf Δ (.eq (f t) (f y)) 0 → Pf Δ .bot d)
    (past : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ j k, Pf Δ (op j (f p) k) 0 → Pf Δ (entry (f G) k (f y)) 0 → Pf Δ .bot d) :
    Pf Γ .bot (d+16000) := by
  let P := op v t r
  have i := Force.addContext Γ P
  have no : Pf Γ (P.imp .bot) (d+1024) := by
    have a : Pf (P :: Γ) (op v t r) 0 := get List.mem_cons_self
    obtain ⟨vp,ty⟩ := pairInj (eq.map i) a (Order.extra P tag)
    let A := HF.Formula.eq v p
    let B := HF.Formula.eq t y
    have j := comp (Force.addContext (P :: Γ) A) (Force.addContext _ B)
    have h := initial (comp i j) (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
    have z := cite (Q:=.bot) (Order.extra A ty) (of_decide_eq_true rfl) (of_decide_eq_true rfl) h
    have out := cite (Q:=.bot) vp (of_decide_eq_true rfl) (of_decide_eq_true rfl) z
    exact out.impI.enlarge (of_decide_eq_true rfl) (by omega)
  have tr : Hit Γ (traced G r) (d+1100) :=
    ⟨pad (ap hit no) (by omega), of_decide_eq_true rfl⟩
  refine pad (openTrace (d:=d+15000) tr ?_) (by omega)
  intro m Δ f j a b k x h witness
  have tag' : Pf Δ (op (f p) (f y) (f r)) 24 := carry j tag
  obtain ⟨key,row⟩ := fromBody (eq.map j) witness tag'
  let A := op a (f p) k
  let B := entry (f G) k (f y)
  have l := comp (Force.addContext Δ A) (Force.addContext _ B)
  have ans := past (comp j l) a k (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
  have z := cite (Q:=.bot) (Order.extra A row) (of_decide_eq_true rfl) (of_decide_eq_true rfl) ans
  exact pad (cite key (of_decide_eq_true rfl) (of_decide_eq_true rfl) z) (by omega)

theorem Image.split (img : Image Γ w C G v t B E) (eq : Order.EqEnv Γ)
    (hit : Pf Γ (entry E p y) e)
    (initial : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      Pf Δ (.eq (f v) (f p)) 0 → Pf Δ (.eq (f t) (f y)) 0 → Pf Δ .bot d)
    (past : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ j k, Pf Δ (op j (f p) k) 0 → Pf Δ (entry (f G) k (f y)) 0 → Pf Δ .bot d) :
    Pf Γ .bot (max e d+16200) := by
  unfold entry at hit
  refine pad (Atoms.Equation.openOne (q:=.bot) (e:=d+16000) hit
    (of_decide_eq_true rfl) (of_decide_eq_true rfl) ?_) (by omega)
  intro Δ i law
  have a := Hit.mk law (of_decide_eq_true rfl)
  have h := (((img.map i).row 0).left.ap a.right.pf).right.pf
  exact splitHere (eq.map i) a.left.pf (pad h (by decide))
    (fun j => initial (comp i j)) (fun j => past (comp i j))

end MixedHistory.Projected

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Power.Recode.Common
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSitePowerShortCandidate

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSitePowerShortFunctional
section


/-! The ground graph is functional and its keys lie in the head level. -/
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

open HeadForcing.Dependent.Transition (carryHistory refineHistory)
open HeadForcing.Dependent.Transition.Short (Rules sameMap)
open Greatest.Permutation (cite changeTwo pairInj)
namespace MixedHistory.Records
variable {A : QuotientRows.Args n} {K₀ G L k k' J I F x' Y' : Fin n}

/-- Substitution in the recording predicate. The first two slots are
the pair of variables to be identified. -/
private def byValue : HF.Formula 14 :=
  fields ⟨2,3,4,⟨5,5,5⟩,5,5,5⟩ 6 7 8 9 10 11 0 1 12 13

private def byKey : HF.Formula 14 :=
  fields ⟨2,3,4,⟨5,5,5⟩,5,5,5⟩ 6 7 8 9 0 1 10 11 12 13

private def args (A : QuotientRows.Args n) (i v s r j q J Y : Fin n) : Fin 12 → Fin n :=
  Fin.cases A.C (Fin.cases A.R (Fin.cases A.θ (Fin.cases A.w.carrier
    (Fin.cases i (Fin.cases v (Fin.cases s (Fin.cases r (Fin.cases j (three q J Y)))))))))

attribute [local irreducible] Q5Bounds.Choice.SetForcing.Atomic.translate checkAt

private theorem valueSlots (E : Order.EqEnv Γ) (ek : Pf Γ (.eq k' k) 1024)
    (ex' : Pf Γ (.eq x' x) 1024)
    (h : Hit Γ (fields A i v s r j q k' x' J Y) 0) :
    Hit Γ (fields A i v s r j q k x J Y) 14000 := by
  let a := args A i v s r j q J Y
  have h' : Pf Γ (rename (Fin.cases k' (Fin.cases x' a)) byValue) 0 := by
    unfold byValue
    rw [fieldsMap]
    exact h.pf
  have sz : depth byValue ≤ 430 := by decide +kernel
  have z := changeTwo E byValue (sz.trans (by decide)) a ek ex' h'
  have u := (depth_rename (Fin.cases k (Fin.cases x a)) byValue).le.trans sz
  unfold byValue at z u
  rw [fieldsMap] at z u
  exact ⟨pad z (by decide),u⟩

private theorem keySlots (E : Order.EqEnv Γ) (ej : Pf Γ (.eq j' j) 1024)
    (ep : Pf Γ (.eq p q) 1024)
    (h : Hit Γ (fields A i v s r j' p k x J Y) 0) :
    Hit Γ (fields A i v s r j q k x J Y) 14000 := by
  let a := args A i v s r k x J Y
  have h' : Pf Γ (rename (Fin.cases j' (Fin.cases p a)) byKey) 0 := by
    unfold byKey
    rw [fieldsMap]
    exact h.pf
  have sz : depth byKey ≤ 430 := by decide +kernel
  have z := changeTwo E byKey (sz.trans (by decide)) a ej ep h'
  have u := (depth_rename (Fin.cases j (Fin.cases q a)) byKey).le.trans sz
  unfold byKey at z u
  rw [fieldsMap] at z u
  exact ⟨pad z (by decide),u⟩

theorem Table.entryAt (t : Table Γ A i v s K₀ B G) (E : Order.EqEnv Γ)
    (hit : Pf Γ (entry G k x) 512)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ r j q J Y, Hit Δ (fields (A.map f) (f i) (f v) (f s) r j q (f k) (f x) J Y) 0 →
      Pf Δ .bot e) : Pf Γ .bot (max 14000 e+640) := by
  unfold entry at hit
  refine pad (Atoms.Equation.openOne (q:=.bot) (e:=max 14000 e+560) hit
    (of_decide_eq_true rfl) (of_decide_eq_true rfl) ?_) (by omega)
  intro Δ i₀ pair
  have p := Hit.mk pair (of_decide_eq_true rfl)
  refine pad ((t.map i₀).read (d:=max 14000 e+3) (pad p.right.pf (by decide)) ?_) (by omega)
  intro l Ξ g h j q a b J' y law
  have u := comp i₀ h
  have eq := (E.map u)
  have orig : Pf Ξ (op (g k.succ) (g x.succ) (g 0)) 24 := carry h p.left.pf
  have actual := law
  unfold fields at actual
  obtain ⟨ek,ex'⟩ := pairInj eq actual.right.left.pf orig
  have ground := valueSlots eq (pad ek (by decide)) (pad ex' (by decide)) law
  let P := fields (A.map (g ∘ Fin.succ)) (g i.succ) (g v.succ) (g s.succ)
    (g 0) j q (g k.succ) (g x.succ) J' y
  have add := Force.addContext Ξ P
  have z := go (comp u add) (g 0) j q J' y ⟨get List.mem_cons_self,ground.size⟩
  exact cite ground.pf (ground.size.trans (by decide)) (of_decide_eq_true rfl) z

private theorem sameHead (R : Rules Γ A.head)
    (same : Pf Γ (Same.allChecks A.head) (2^246+31))
    (vv : Pf Γ (Force.valid A.head v) 512)
    (hist : Pf Γ (History A.head v a X s) (2^247))
    (l : Hit Γ (fields A i v s r j q k x J Y) 0)
    (r' : Hit Γ (fields A i v s h j q k y I F) 0) :
    Pf Γ (.eq x y) (2^247+3000) := by
  unfold fields at l r'
  have p := l.right.right.right
  have vq : Pf Γ (Force.valid A.head q) 512 := pad p.left.pf (by decide)
  have law := refineHistory R.O vv vq (pad p.right.left.pf (by decide)) hist
  have l₁ := p.right.right.right
  have l₂ := r'.right.right.right.right.right.right
  exact agree R same vq (pad law (by decide))
    (pad l₁.left.pf (by decide)) (pad l₂.left.pf (by decide))
    (pad l₁.right.left.pf (by decide)) (pad l₂.right.left.pf (by decide))
    (pad l₁.right.right.pf (by decide)) (pad l₂.right.right.pf (by decide))

private theorem sameValue (R : Rules Γ A.head)
    (same : Pf Γ (Same.allChecks A.head) (2^246+31))
    (vv : Pf Γ (Force.valid A.head v) 512)
    (hist : Pf Γ (History A.head v a X s) (2^247))
    (l : Hit Γ (fields A i v s r j q k x J Y) 0)
    (r' : Hit Γ (fields A i v s h j' p k y I F) 0) :
    Pf Γ (.eq x y) (2^247+3100) := by
  have left := l
  have right := r'
  unfold fields at left right
  obtain ⟨ej,ep⟩ := pairInj R.E right.left.pf left.left.pf
  have g := keySlots R.E (pad ej (by decide)) (pad ep (by decide)) r'
  let P := fields A i v s h j q k y I F
  have u := Force.addContext Γ P
  have ans := sameHead (A:=A) (R.map u) (sameMap u same) (carryValid u vv)
    (carryHistory u hist) (l.under P) (h:=h) (y:=y) (I:=I) (F:=F)
    ⟨get List.mem_cons_self,g.size⟩
  exact pad (cite g.pf (g.size.trans (by decide)) (of_decide_eq_true rfl) ans) (by decide)

theorem Table.unique (t : Table Γ A i v s K₀ B G) (R : Rules Γ A.head)
    (same : Pf Γ (Same.allChecks A.head) (2^246+31))
    (vv : Pf Γ (Force.valid A.head v) 512)
    (hist : Pf Γ (History A.head v a X s) (2^247))
    (first : Pf Γ (entry G k x) 0) (second : Pf Γ (entry G k y) 0) :
    Pf Γ (.eq x y) (2^247+5000) := by
  let P := (HF.Formula.eq x y).imp .bot
  have add := Force.addContext Γ P
  have ans : Pf (P :: Γ) .bot (2^247+4900) := by
    refine pad ((t.map add).entryAt (e:=2^247+4200) (R.E.map add)
      (k:=k) (x:=x) (pad (Order.extra P first) (by decide)) ?_) (by decide)
    intro m Δ f l r j q J Y left
    have i := comp add l
    have right : Pf Δ (entry (f G) (f k) (f y)) 0 := carry i second
    refine pad ((t.map i).entryAt (e:=2^247+3500) (R.E.map i)
      (pad right (by decide)) ?_) (by decide)
    intro o Ξ g u b j' p I F recd
    have all := comp i u
    have left' := left.map u
    rw [fieldsMap] at left'
    have yes := sameValue (A:=A.map (g ∘ f)) (R.map all) (sameMap all same)
      (carryValid all vv) (carryHistory all hist) left' recd
    have no : Pf Ξ ((HF.Formula.eq (g (f x)) (g (f y))).imp .bot) 0 :=
      get (comp l u _ List.mem_cons_self)
    exact pad (ap no yes) (by decide)
  apply ans.impI.classical.enlarge _ (by decide)
  exact of_decide_eq_true rfl

theorem Table.functional (t : Table Γ A i v s K₀ B G) (R : Rules Γ A.head)
    (same : Pf Γ (Same.allChecks A.head) (2^246+31))
    (vv : Pf Γ (Force.valid A.head v) 512)
    (hist : Pf Γ (History A.head v a X s) (2^247)) :
    Pf Γ (VonNeumannArithmetic.functional G) (2^247+5200) := by
  let P := entry G.succ.succ.succ 2 1
  let Q := entry G.succ.succ.succ 2 0
  have i := comp (Order.Compose.up Γ) (comp (Order.Compose.up _) (Order.Compose.up _))
  have j := comp i (comp (Force.addContext _ P) (Force.addContext _ Q))
  have z := (t.map j).unique (R.map j) (sameMap j same)
    (carryValid j vv) (carryHistory j hist) (k:=2) (x:=1) (y:=0)
    (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
  exact pad (((done z).imp.imp.all.all.all) (of_decide_eq_true rfl)) (by decide)

open Order.Compose (inOfMem memOfIn renBounded ordOfReg)
open GraphKit.Orders (inLevelF dep_in)
open Q5Bounds.Theory (ordinalFormula)
open private Prepared.Bearing.HeadSite.Five.inRank
  from Hub.CodeSiteChooseFire
open private Symmetry.Image.atIndices from Hub.CodeJointProjectedRank

private theorem smallPair (a : CheckRank.Frame Γ c L)
    (pair : Order.pairLaw n ∈ Γ) (e : Pf Γ (empty x) 0)
    (l : Pf Γ (.mem t L) (2^120)) (k : Pf Γ (.mem r L) (2^120))
    (o : Pf Γ (op t r j) 48) :
    Pf Γ (.mem j L) (2^125) := by
  let P := andF (.mem 0 c.succ) (bounded t.succ 0)
  let Q := andF (.mem 0 c.succ.succ) (bounded r.succ.succ 0)
  have i := Order.added P Γ
  have f := Order.added Q (P :: Γ.map (rename Fin.succ))
  have g := comp i f
  have left := (a.values.character t).left.ap l
  have right := ((a.map i).values.character r.succ).left.ap (carry i k)
  have p := carry f left.opened.right.pf
  rw [renBounded] at p
  have h := Symmetry.Image.atIndices (x:=x.succ.succ) (j:=j.succ.succ)
    (a.map g) (Graph.carryPair g pair) (carry g e)
    (carry f left.opened.left.pf) right.opened.left.pf p right.opened.right.pf
    (carry g o)
  have y := right.elim (p:=.mem j.succ L.succ) (done h) (of_decide_eq_true rfl)
  exact pad (left.elim (p:=.mem j L) (done y) (of_decide_eq_true rfl)) (by decide)

theorem keyRank (a : Query Ω Γ α θ H u β M t y σ C R κ p X D)
    (hi : Pf Γ (.mem i σ) 24 ∨ i = σ)
    (f : Hit Γ (fields ⟨C,R,θ,targetSite α,u,σ,y⟩ i v s r j q k x J Y) 0) :
    Pf Γ (inLevelF k θ) (2^140) := by
  unfold fields at f
  have atI : Pf Γ (.mem j i) 72 := f.right.right.left.pf
  have atσ : Pf Γ (.mem j σ) 110 := by
    rcases hi with h | h
    · exact pad (Order.Compose.trans a.ordinal h atI) (by decide)
    · exact h ▸ pad atI (by decide)
  have lo := a.zone.lo
  have jθ := Order.Compose.trans (ordOfReg lo.reg) a.slice.below atσ
  have mj := memOfIn lo.layer.unif lo.lev (lo.layer.contains jθ)
  let P := HF.Formula.mem q C
  have hq : Pf Γ P 96 := f.right.right.right.left.pf
  have rank := Prepared.Bearing.HeadSite.Five.inRank (D:=C) (s:=θ) (y:=q)
    (pad (Order.extra P a.slice.choice.carrier) (by decide)) (get List.mem_cons_self)
  have mq := memOfIn lo.layer.unif lo.lev (rank.inlineProof hq)
  have pair : Pf Γ (op j q k) 24 := f.left.pf
  have mk : Pf Γ (.mem k H) (2^125+48) := by
    refine Atoms.Equation.openOne (q:=.mem k H) (e:=2^125) a.paid.zero
      (of_decide_eq_true rfl) (of_decide_eq_true rfl) ?_
    intro Δ l e
    have po : Pf Δ (op j.succ q.succ k.succ) 24 := carry l pair
    exact smallPair (lo.map l) (Decide.Graph.carryPair l a.zone.pair) e
      (pad (carry l mj) (by decide)) (pad (carry l mq) (by decide)) (pad po (by decide))
  exact pad (inOfMem lo.lev mk) (by decide)

end MixedHistory.Records

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Power.Recode.Common
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSitePowerShortFunctional

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSitePowerShortState
section


/-! Recovering admitted readings from the projected graph. -/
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
namespace MixedHistory.Projected
variable {G E L K₀ F k J : Fin n}

/-- Inputs retained through the consistency and comparison arguments. -/
structure State (Ω : List (HF.Formula 1)) (Γ : List (HF.Formula n)) (α : Fin 19 → Fin n)
    (θ H u β M t y σ C R κ p X D U B T i a s v K₀ L G F E z : Fin n) : Prop where
  query : Query Ω Γ α θ H u β M t y σ C R κ p X D
  names : Names Γ ⟨C,R,θ,targetSite α,u,σ,y⟩ X U B T
  length : Pf Γ (.mem i σ) 24 ∨ i = σ
  checked : Pf Γ (checkAt a i) 24
  live : Pf Γ (.mem v C) 512
  start : Pf Γ (entry R v p) (2^239+18)
  history : Pf Γ (History ⟨C,R,α 16⟩ v a X s) (2^247)
  good : Pf Γ (GoodAt ⟨C,R,α 16⟩ v a s U B T D) (2^247)
  table : Records.Table Γ ⟨C,R,θ,targetSite α,u,σ,y⟩ i v s K₀ L G
  image : Image Γ (targetSite α) C G v t F E
  spec : Pf Γ (spec z M v C (α 14) θ E) 0
  cut : Pf Γ (cutF z θ v) 0

theorem State.map (h : State Ω Γ α θ H u β M t y σ C R κ p X D U B T i a s v K₀ L G F E z)
    (j : Force.extend f Γ Δ) :
    State Ω Δ (f ∘ α) (f θ) (f H) (f u) (f β) (f M) (f t) (f y) (f σ) (f C) (f R) (f κ)
      (f p) (f X) (f D) (f U) (f B) (f T) (f i) (f a) (f s) (f v) (f K₀) (f L) (f G)
      (f F) (f E) (f z) := by
  have desc := carry j h.spec
  have cut := carry j h.cut
  rw [Prepared.Bearing.HeadSite.Five.Mixing.specMap] at desc
  rw [Order.Compose.renCut] at cut
  exact ⟨h.query.map j,h.names.map j,h.length.imp (fun lt => by have z' := carry j lt; exact z') (congrArg f),
    carryCheck j h.checked,carry j h.live,carry j h.start,carryHistory j h.history,
    carryPrefix j h.good,h.table.map j,h.image.map j,desc,cut⟩

def Consistent (Ω : List (HF.Formula 1)) : Prop :=
  ∀ {n} {Γ : List (HF.Formula n)} {α : Fin 19 → Fin n}
    {θ H u β M t y σ C R κ p X D U B T i a s v K₀ L G F E z},
    State Ω Γ α θ H u β M t y σ C R κ p X D U B T i a s v K₀ L G F E z →
    Pf Γ (Order.Compose.raw z) 0 → Pf Γ (inLevelF z (α 11)) 0 →
    Pf Γ (Force.valid (targetSite α) z) (moveBudget-2^242)

def CoversAll (Ω : List (HF.Formula 1)) : Prop :=
  ∀ {n} {Γ : List (HF.Formula n)} {α : Fin 19 → Fin n}
    {θ H u β M t y σ C R κ p X D U B T i a s v K₀ L G F E z},
    State Ω Γ α θ H u β M t y σ C R κ p X D U B T i a s v K₀ L G F E z →
    Pf Γ (Force.valid (targetSite α) z) 512 → Secures Γ (targetSite α) C E z

open Greatest.Permutation (cite changeTwo pairInj)

open private Union.single from Hub.CodeSiteRankPowerEntry
open QuotientRows (payload)
attribute [local irreducible] checkAt Q5Bounds.Choice.SetForcing.Atomic.translate

theorem State.inspect (h : State Ω Γ α θ H u β M t y σ C R κ p X D U B T i a s v K₀ L G F E z)
    (hit : Pf Γ (entry E q x) e)
    (initial : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      Pf Δ (.eq (f v) (f q)) 0 → Pf Δ (.eq (f t) (f x)) 0 → Pf Δ .bot d)
    (past : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ j k r J Y, Hit Δ (Records.fields ((⟨C,R,θ,targetSite α,u,σ,y⟩ : QuotientRows.Args n).map f)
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
  let P := Records.fields ((⟨C,R,θ,targetSite α,u,σ,y⟩ : QuotientRows.Args n).map (g ∘ f))
    (g (f i)) (g (f v)) (g (f s)) r (g j) (g (f q)) (g k) (g (f x)) J Y
  have w := Force.addContext Ξ P
  have ans := past (comp c w) (g j) (g k) r J Y ⟨get List.mem_cons_self,z'.size⟩
  exact pad (cite z'.pf (z'.size.trans (by decide)) (of_decide_eq_true rfl) ans) (by omega)

private theorem initialActive
    (h : State Ω Γ α θ H u β M t y σ C R κ p X D U B T i a s v K₀ L G F E z)
    (same : Pf Γ (.eq v q) 0) (pair : Pf Γ (.eq t x) 0) :
    Pf Γ (payload .member ⟨C,R,θ,targetSite α,u,σ,y⟩ q x) (2^239+16000) := by
  let A : QuotientRows.Args n := ⟨C,R,θ,targetSite α,u,σ,y⟩
  let b : QuotientRows.Args 6 := ⟨2,3,4,⟨5,5,5⟩,5,5,5⟩
  let P : HF.Formula 6 := payload .member b 0 1
  let w : Fin 4 → Fin n := Fin.cases C (three R θ (α 14))
  have l := h.query.start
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

theorem State.admitsAt (h : State Ω Γ α θ H u β M t y σ C R κ p X D U B T i a s v K₀ L G F E z)
    (hit : Pf Γ (entry E q x) e)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      Admits Δ ((⟨C,R,α 16⟩ : Site n).map f) (f θ) (f q) (f x) 512 → Pf Δ .bot d) :
    Pf Γ .bot (max e d + 2^240) := by
  let A : QuotientRows.Args n := ⟨C,R,θ,targetSite α,u,σ,y⟩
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

end MixedHistory.Projected

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Power.Recode.Common
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSitePowerShortState

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeHeadShortMixSupport
section


/-! # Support at the history cutoff

The head conditions themselves supply the selectors. A mixed row has a
coordinate strictly above the head, so the selector fits below that
coordinate even when its stage is the head itself. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Bearing.HeadSite.Five.Mixing
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open Q5Bounds.Frontend.SetProof.Order
open Order.Compose
open Force (Pf)
variable {n : Nat} {Γ : List (HF.Formula n)} {B D η δ M V H e : Fin n}

theorem mixedRawAt (laws : Joint.Ordinals.Inputs Γ)
    (src : Pf Γ (Pin.carrier B η) 48) (dst : Pf Γ (Pin.carrier D δ) 48)
    (h : Pf Γ (spec M V H B D η e) 0)
    (old : Hit Γ (raw H) 72) (c : Common Γ B D η e) :
    Pf Γ (raw M) (2^241) :=
  mixedRaw (s:=η) (δ:=δ) ⟨laws,src,dst,.inr rfl⟩ h old c

end Q5Bounds.Frontend.SetProof.Prepared.Bearing.HeadSite.Five.Mixing
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeHeadShortMixSupport

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeHeadShortMixCollect
section


/-! # Collecting over the keys of a projected history

The projection forgets the index in a key (j,q). For this reason the
projection need not be functional. We use the original functional graph
for collection and handle the extra initial condition separately. -/
set_option pp.maxSteps 900
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Bearing.HeadSite.Five.Mixing
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename two three)
open GraphKit
open Force (Pf get carry pad ap)
open Q5Bounds.Frontend.SetProof.Order
open Order.Compose
open Q5Bounds.Theory (ordinalFormula)
open GraphKit.Orders (inLevelF regularF)
open Q5Bounds.Frontend.SetProof.Decide
open GroundRules (Ready)
open CollectBounds (Collected)
open private Line.rename_comp Line.rename_and Line.rename_ex
  from Hub.ClassCost
open private Collect.solveAt from Hub.ForcingJointGuardedRowRank
open private Collect.liftRank Collect.liftIndex
  from Hub.ForcingJointGuardedRowRank
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {j : Fin n → Fin m} {M V H B D η e p y δ t θ α β G a b : Fin n}
  {Q : HF.Formula n} {index : Bool}

def Keyed (Γ : List (HF.Formula n)) (η G e t : Fin n) : Prop :=
  ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ p y, Pf Δ (entry (f e) p y) 144 → ∀ {d : Nat},
    (∀ {u} {Ξ : List (HF.Formula u)} {g : Fin m → Fin u}, Force.extend g Δ Ξ →
      Pf Ξ (.eq (g (f t)) (g y)) 0 → Pf Ξ .bot d) →
    (∀ {u} {Ξ : List (HF.Formula u)} {g : Fin m → Fin u}, Force.extend g Δ Ξ →
      ∀ k, Pf Ξ (inLevelF k (g (f η))) (2^200) →
        Pf Ξ (entry (g (f G)) k (g y)) 144 → Pf Ξ .bot d) →
    Pf Δ .bot (d + 2^216)

theorem Keyed.map (x : Keyed Γ η G e t) (i : Force.extend j Γ Δ) :
    Keyed Δ (j η) (j G) (j e) (j t) := fun f => x (Force.comp i f)

namespace Keyed
open Collect (predicate someBound)
private theorem byKey (k : SupportData Γ B D η η δ)
    (layer : Rank.Layer Γ β) (fn : Pf Γ (functional G) 168)
    (test : Pf Γ (stageTest index θ) 0) (hy : Pf Γ (.mem y D) 144)
    (link : Pf Γ (entry G p y) 144) (low : Pf Γ (inLevelF p η) (2^200))
    (c : Collected Γ (predicate index) (two G θ) η θ β) :
    Pf Γ (supportAt index y θ β) (2^232) := by
  have r := Collect.solveAt k.laws.ground.equality fn link low (Collect.imageBound k test hy) c
  let P := andF (.mem 0 β.succ) (CollectBounds.atPair (predicate index)
    (Fin.succ ∘ two G θ) p.succ 0)
  let i := added P Γ
  have h : Hit Γ (ex P) (2^231) :=
    ⟨r,Order.Compose.small (CollectBounds.belowSize (Collect.size index) (two G θ) β p)⟩
  have z := h.opened.right.pf
  rw [SetArithmetic.two_map] at z
  have v := Collect.usePoint (layer.map i) h.opened.left.pf
    (e:=G.succ) (p:=p.succ) (y:=y.succ) (carry i link) z
  refine pad (h.elim (p:=supportAt index y θ β) (e:=2^101) ?_
    (Order.Compose.small (supportSize ..))) (by decide)
  rw [renSupported]
  exact done v

private theorem changeValue (E : EqEnv Γ) (eq : Pf Γ (.eq t y) 0)
    (v : Pf Γ (supportAt index t θ β) 0) : Pf Γ (supportAt index y θ β) 2048 := by
  have a : ∀ i, Pf Γ (.eq (three t θ β i) (three y θ β i)) 24 :=
    Fin.cases (pad eq (by decide)) (Fin.cases (pad (E.refl _) (by decide))
      (Fin.cases (pad (E.refl _) (by decide)) fun i => i.elim0))
  have z := supportSize index (0 : Fin 3) 1 2
  have r := E.substitute _ (z.trans (by decide)) (three t θ β) (three y θ β) a
  rw [renSupported,renSupported] at r
  exact pad (ap r v) (by omega)

theorem covered (k : SupportData Γ B D η η δ)
    (fn : Pf Γ (functional G) 168) (test : Pf Γ (stageTest index θ) 0)
    (layer : Rank.Layer Γ β) (c : Collected Γ (predicate index) (two G θ) η θ β)
    (prior : Pf Γ (supportAt index t θ β) 0) (o : Keyed Γ η G e t) :
    Covers Γ index B D η e θ β := by
  intro m Δ f i p y _ _ hy link
  let P := supportAt index y (f θ) (f β)
  let N := P.imp .bot
  let u := Joint.push Δ N
  let v := Force.comp i u
  have no : Pf (N :: Δ) N 0 := get List.mem_cons_self
  have out : Pf (N :: Δ) .bot (2^232+1+2^216) := by
    refine o (d:=2^232+1) v p y (extra N link) ?_ ?_
    · intro l Ξ g h eq
      have j := Force.comp v h
      have a := carry j prior
      rw [renSupported] at a
      have r := carry h no
      unfold N P at r
      rw [rename,renSupported] at r
      exact pad (ap r (changeValue (k.laws.ground.equality.map j) eq a)) (by decide)
    · intro l Ξ g h key low val
      have j := Force.comp v h
      have C : Collected Ξ (predicate index) ((g ∘ f) ∘ two G θ) (g (f η)) (g (f θ)) (g (f β)) := c.map j
      rw [SetArithmetic.two_map] at C
      have a := byKey (k.map j) (layer.map j) (G:=g (f G)) (carry j fn)
        (Collect.carryStage j test) (carry (Force.comp u h) hy) val low C
      have r := carry h no
      unfold N P at r
      rw [rename,renSupported] at r
      exact ap r a
  have size : depth P ≤ 100 := supportSize ..
  refine ⟨out.impI.classical.enlarge ?_ (by decide),size.trans (by decide)⟩
  simp only [Force.K,price,N,depth]; omega
private theorem raiseTo (l : Rank.Layer Γ β)
    (lt : Pf Γ (.mem a β) 2048) (old : Hit Γ (supportAt index t θ a) 24) :
    Pf Γ (supportAt index t θ β) (2^102) := by
  let P := HF.Formula.mem a β
  have next := l.map (Joint.push Γ P)
  have v : Pf (P :: Γ) (supportAt index t θ β) (2^101) := by
    cases index
    · exact Collect.liftRank next (get List.mem_cons_self) ((old.under P).pad (by decide))
    · exact Collect.liftIndex next (get List.mem_cons_self) ((old.under P).pad (by decide))
  exact pad (v.inlineProof lt) (by decide)

private theorem withPrior (r : Ready Γ Collect.rules) (k : SupportData Γ B D η η δ)
    (pair : pairLaw n ∈ Γ) (fn : Pf Γ (functional G) 168) (o : Keyed Γ η G e t)
    (test : Pf Γ (stageTest index θ) 0) (top : CheckRank.Frame Γ θ V)
    (late : Pf Γ (.mem η θ) 0) (init : Pf Γ (.mem α θ) 24)
    (hi : Pf Γ (.mem a θ) 24) (prior : Hit Γ (supportAt index t θ a) 24)
    (sz : depth Q ≤ 430) (body : Collect.Take Γ index B D η e θ α Q d) :
    Pf Γ Q (d+2^232+2^220) := by
  refine pad (CollectBounds.bump (d:=d+2^110+2^232) k.laws top.reg init hi sz ?_) (by omega)
  intro m Δ f i z lt above next
  refine CollectBounds.collect (R:=Collect.predicate index) (σ:=two (f G) (f θ)) (d:=d+2^110)
    (by decide) (Collect.size index) (Collect.useRules (r.map i) index) (k.laws.map i)
    (k.laws.ground.equality.map i) (i _ pair) (top.map i) (pad (carry i late) (by decide)) lt
    ((depth_rename ..).le.trans sz) ?_
  intro l Ξ g j β high rise c
  have ij := Force.comp i j
  have layer := (top.map ij).below high
  have old := prior.map ij
  rw [renSupported] at old
  have th := Order.Compose.trans layer.ordinal rise (carry j next)
  have base := raiseTo layer (pad th (by decide)) old
  have inc := Order.Compose.trans layer.ordinal rise (carry j above)
  let P := HF.Formula.mem (g (f α)) β
  let Z := supportAt index (g (f t)) (g (f θ)) β
  let u := Force.comp (Joint.push Ξ P) (Joint.push _ Z)
  let all := Force.comp ij u
  rw [SetArithmetic.two_map] at c
  have cv : Collected (Z :: P :: Ξ) (predicate index) (two (g (f G)) (g (f θ)))
      (g (f η)) (g (f θ)) β := c.map u
  have cov : Covers (Z :: P :: Ξ) index (g (f B)) (g (f D)) (g (f η)) (g (f e)) (g (f θ)) β :=
    covered (k.map all) (G:=g (f G)) (carry all fn) (Collect.carryStage all test)
    (layer.map u) cv (get List.mem_cons_self) (o.map all)
  have out : Pf (Z :: P :: Ξ) (rename (g ∘ f) Q) d := body all β (carry u high) (get (.tail _ List.mem_cons_self)) cov
  rw [Line.rename_comp]
  exact pad ((out.inlineProof (extra P base)).inlineProof inc) (by omega)

end Keyed

/-- Common support for a relation obtained by dropping the history index
and including one extra pair. The retained indexed graph is functional. -/
theorem commonOfKeys (r : Ready Γ Collect.rules) (k : SupportData Γ B D η η δ)
    (pair : pairLaw n ∈ Γ) (fn : Pf Γ (functional G) 168) (ht : Pf Γ (.mem t D) 144)
    (o : Keyed Γ η G e t) : Common Γ B D η e := by
  apply Collect.toCommon k
  intro m Δ f i index θ α V test init late lev Q d sz body
  let P := andF (.mem 0 θ.succ) (supportAt index (f t).succ θ.succ 0)
  let j := added P Δ
  let ij := Force.comp i j
  have z := Collect.imageBound (k.map i) test (y:=f t) (carry i ht)
  have frame : CheckRank.Frame Δ θ V :=
    ⟨(k.map i).laws.ground,Collect.regularOf test,pad lev (by decide)⟩
  refine pad (z.elim (p:=Q) (e:=d+2^232+2^220) ?_ sz) (by omega)
  exact done (Keyed.withPrior (r.map ij) (k.map ij) (ij _ pair)
    (G:=(f G).succ) (carry ij fn) (o.map ij) (Collect.carryStage j test)
    (frame.map j) (carry j late) (carry j init) z.opened.left.pf z.opened.right
    ((depth_rename ..).le.trans sz) (body.map j))

end Q5Bounds.Frontend.SetProof.Prepared.Bearing.HeadSite.Five.Mixing
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeHeadShortMixCollect

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSitePowerShortKeys
section



/-! Support for the mixed set using the complete indexed graph. -/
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
open Prepared.Bearing.HeadSite.Five.Mixing (Keyed commonOfKeys SupportData mixedRawAt mixedRank spec)
open GraphKit.Orders (inLevelF regularF)
open HeadForcing.Dependent.Transition (carryHistory carryPrefix)
namespace MixedHistory.Projected
variable {G E L K₀ F k J : Fin n}

theorem Image.keyed (h : Query Ω Γ α θ H u β M t y σ C R κ p X D)
    (hi : Pf Γ (.mem i σ) 24 ∨ i = σ)
    (tab : Records.Table Γ ⟨C,R,θ,targetSite α,u,σ,y⟩ i v s K₀ L G)
    (img : Image Γ (targetSite α) C G v t F E) :
    Keyed Γ θ G E t := by
  intro m Δ f j q x tag d first past
  have eq := h.zone.env.ground.equality.map j
  refine pad ((img.map j).split (d:=d+17000) eq tag ?_ ?_) (by omega)
  · intro l Ξ g a _ same
    exact pad (first a same) (by omega)
  intro l Ξ g a n' k _ row
  have e := comp j a
  refine pad ((tab.map e).entryAt (e:=d) (eq.map a)
    (k:=k) (x:=g x) (pad row (by decide)) ?_) (by omega)
  intro o Λ b r y' z' q' w' h' law
  have c := comp e r
  have hi' : Pf Λ (.mem (b (g (f i))) (b (g (f σ)))) 24 ∨ b (g (f i)) = b (g (f σ)) := by
    rcases hi with lt | eq
    · have lt' := carry c lt
      exact .inl lt'
    · exact .inr (congrArg (b ∘ (g ∘ f)) eq)
  have rank := Records.keyRank (h.map c) hi' law
  have val : Pf Λ (entry (b (g (f G))) (b k) (b (g x))) 0 := carry r row
  exact past (comp a r) (b k) (pad rank (by decide)) (pad val (by decide))

def supportRules := Prepared.Bearing.HeadSite.Five.Mixing.Collect.rules

theorem Image.rawAt (h : Query Ω Γ α θ H u β M t y σ C R κ p X D)
    (paid : Ready Γ supportRules)
    (hi : Pf Γ (.mem i σ) 24 ∨ i = σ)
    (vv : Pf Γ (.mem v C) 512)
    (hist : Pf Γ (History ⟨C,R,α 16⟩ v a X s) (2^247))
    (tab : Records.Table Γ ⟨C,R,θ,targetSite α,u,σ,y⟩ i v s K₀ L G)
    (img : Image Γ (targetSite α) C G v t F E)
    (desc : Pf Γ (spec z M v C (α 14) θ E) 0) :
    Pf Γ (Order.Compose.raw z) (2^247+2^245) := by
  have r := rules h.paid h.order h.data
  have same := equality (Ω:=Ω) (C:=C) (R:=R) h.scope r
  have fn := tab.functional r same vv hist
  have keys : Keyed Γ θ G E t := img.keyed h hi tab
  let A := Order.describes carrierF (α 14) (α 11)
  let B := HF.Formula.mem t (α 14)
  let C' := HF.Formula.mem v C
  let D' := VonNeumannArithmetic.functional G
  let Δ := D' :: C' :: B :: A :: Γ
  have e : Force.extend id Γ Δ := comp (Force.addContext Γ A)
    (comp (Force.addContext _ B) (comp (Force.addContext _ C') (Force.addContext _ D')))
  have u := h.map e
  have k : SupportData Δ C (α 14) θ θ (α 11) :=
    ⟨u.zone.env,pad u.slice.choice.carrier (by decide),
      get (.tail _ (.tail _ (.tail _ List.mem_cons_self))),.inr rfl⟩
  have c : Prepared.Bearing.HeadSite.Five.Mixing.Common Δ C (α 14) θ E :=
    commonOfKeys (G:=G) (t:=t) (paid.map e) k u.zone.pair (get List.mem_cons_self)
    (get (.tail _ (.tail _ List.mem_cons_self))) (Keyed.map keys e)
  have old := rawOfMember (p:=v) k.source (get (.tail _ List.mem_cons_self))
  let P := Order.Compose.raw v
  have j := Force.addContext Δ P
  have k' := k.map j
  have c' : Prepared.Bearing.HeadSite.Five.Mixing.Common (P :: Δ) C (α 14) θ E := c.map j
  have out := (mixedRawAt k'.laws k'.source k'.target
    (Order.extra P (Order.extra D' (Order.extra C' (Order.extra B (Order.extra A desc)))))
    ⟨get List.mem_cons_self,old.size⟩ c').inlineProof old.pf
  have one := out.inlineProof (Order.extra C' (Order.extra B (Order.extra A fn)))
  have two := one.inlineProof (Order.extra B (Order.extra A vv))
  exact pad ((two.inlineProof (Order.extra A h.live)).inlineProof h.zone.table.carrier) (by decide)

theorem rankAt (h : Query Ω Γ α θ H u β M t y σ C R κ p X D)
    (desc : Pf Γ (spec z M v C (α 14) θ E) 0)
    (old : Pf Γ (Order.Compose.raw z) 0) : Pf Γ (inLevelF z (α 11)) (2^110) := by
  let P := regularF (α 11)
  let Q := level (α 11) M
  have i := comp (Force.addContext Γ P) (Force.addContext _ Q)
  have out := mixedRank (δ:=α 11) (V:=M) (h.zone.env.ground.map i)
    (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
    (Order.extra Q (Order.extra P desc)) (Order.extra Q (Order.extra P old))
  exact pad ((out.inlineProof (Order.extra P h.zone.hi.lev)).inlineProof h.zone.hi.reg) (by decide)

theorem sound (paid : ∀ r ∈ supportRules, closedAtInput r.sentence ∈ Ω)
    (valid : Consistent Ω) (sec : CoversAll Ω) : Safe Ω := by
  intro n Γ α θ H u β M t y σ C R κ p X D U B T K₀ L G F E z
    h names i a s v hi chk vv vp hist ok tab img desc cut
  have state : State Ω Γ α θ H u β M t y σ C R κ p X D U B T i a s v K₀ L G F E z :=
    ⟨h,names,hi,chk,vv,vp,hist,ok,tab,img,desc,cut⟩
  refine ⟨?_,fun j => sec (state.map j)⟩
  have q : Ready Γ supportRules := fun r hr => BoundedName.receipt h.scope (paid r hr) _ List.mem_cons_self
  have r := img.rawAt h q hi vv hist tab desc
  let P := Order.Compose.raw z
  let Q := inLevelF z (α 11)
  have j := Force.addContext Γ P
  have k := Force.addContext (P :: Γ) Q
  have l := state.map j
  have rank := rankAt l.query l.spec (get List.mem_cons_self)
  have out := valid (l.map k) (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
  have m := Greatest.Permutation.cite (Q:=Force.valid (targetSite α) z) rank
    ((GraphKit.Orders.dep_in ..).trans (by decide)) (of_decide_eq_true rfl) out
  exact pad (Greatest.Permutation.cite r ((depthRaw z).trans (by decide))
    (of_decide_eq_true rfl) m) (by decide)

def allFees : List Rule := Records.rule :: (fees ++ supportRules)

theorem history (paid : ∀ r ∈ allFees, closedAtInput r.sentence ∈ Ω)
    (valid : Consistent Ω) (sec : CoversAll Ω) : HistoryClosure Ω := by
  have h : Safe Ω := sound (fun r hr => paid r (.tail _ (List.mem_append_right _ hr))) valid sec
  have fee : ∀ r ∈ Records.rule :: fees, closedAtInput r.sentence ∈ Ω := by
    intro r hr
    rcases List.mem_cons.mp hr with eq | hr
    · subst r; exact paid _ List.mem_cons_self
    · exact paid r (.tail _ (List.mem_append_left _ hr))
  intro n Γ α θ H u β M t y σ C R κ p X D U B T q names
  exact Safe.history fee h q names

end MixedHistory.Projected

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Power.Recode.Common
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSitePowerShortKeys

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureRankRule
section





/-! # The check of an ordinal cannot be represented in its own level

Quantify the check, representative and condition inside the induction
predicate. A refinement can replace all three when taking the step. -/

noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Checked
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename three)
open GraphKit (depth depth_and depth_ex depth_rename)
open GraphKit.Orders (inLevelF dep_in)
open Q5Bounds.Theory (ordinalFormula)
open Order.Compose (Hit Goal done small renIn renOrd ordDepth)
open Force (Pf T Site get ap pad carry comp checkAt carryValid)
open Atoms.EqLogic (eqAt memAt carryEq carryActive renEq)
open Decide (carryCheck renCheck)
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {w : Site n} {f : Fin n → Fin m} {p a b x y z u v k : Fin n}
namespace Rank

def test (w : Site n) (a k y p : Fin n) :=
  (ordinalFormula a).imp ((checkAt k a).imp ((inLevelF y a).imp
    ((Force.valid w p).imp ((eqAt w p k y).imp .bot))))

def claim (w : Site n) (a : Fin n) :=
  HF.Formula.all (.all (.all (test (((w.map Fin.succ).map Fin.succ).map Fin.succ)
    a.succ.succ.succ 2 1 0)))

def prior (w : Site n) (a : Fin n) :=
  HF.Formula.all (.imp (.mem 0 a.succ) (claim (w.map Fin.succ) 0))

theorem testSize (w : Site n) (a k y p : Fin n) : depth (test w a k y p) ≤ 91 := by
  have h := Atoms.EqLogic.eqDepth w p k y
  have i := dep_in y a
  have j := ordDepth a
  have z := Decide.CheckSeparation.checkHeight k a
  simp only [test,depth,Force.valid]
  omega

theorem claimSize (w : Site n) (a : Fin n) : depth (claim w a) ≤ 94 := by
  have h := testSize (((w.map Fin.succ).map Fin.succ).map Fin.succ)
    a.succ.succ.succ 2 1 0
  simp only [claim,depth]
  omega

theorem priorSize (w : Site n) (a : Fin n) : depth (prior w a) ≤ 96 := by
  have h := claimSize (w.map Fin.succ) 0
  simp only [prior,depth]
  omega

theorem testMap (f : Fin n → Fin m) :
    rename f (test w a k y p) = test (w.map f) (f a) (f k) (f y) (f p) := by
  simp only [test,rename,renOrd,renCheck,renIn,renEq,Force.valid]
  rfl

theorem claimMap (f : Fin n → Fin m) :
    rename f (claim w a) = claim (w.map f) (f a) := by
  simp only [claim,rename,testMap]
  rfl

theorem priorMap (f : Fin n → Fin m) :
    rename f (prior w a) = prior (w.map f) (f a) := by
  simp only [prior,rename,claimMap]
  rfl

end Rank

def rankRule : GroundRules.Rule :=
  GroundRules.Rule.induct (n:=3) (Rank.claim ⟨1,2,3⟩ 0) (by decide)
    ((Rank.claimSize ..).trans (by decide))

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Checked
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureRankRule

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteWindowDescentRule
section




/-! # Induction for equality of names below a fixed level

Fix the site and the cutoff before induction. The second name and both
conditions are quantified inside the predicate, so that the induction
hypothesis can be applied after refining a condition. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Transversal
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename three)
open GraphKit (depth depth_and depth_ex depth_rename)
open GraphKit.Orders (cutF dep_cut)
open Order.Compose (Hit Goal done small)
open Force (Pf Site valid get ap pad carry comp edge carryEdge carryValid)
open Atoms.EqLogic (eqAt memAt active carryEq carryActive)
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {B U W M δ K σ c J S : Fin n} {f : Fin n → Fin m} {w : Site n}
    {p h u v r i x y z X q t b : Fin n} {α : Fin 19 → Fin n} {Ω : List (HF.Formula 1)}

open Foundation.Chain (box)

namespace Descent

def matrix (w : Site n) (c J x y p q : Fin n) :=
  HF.Formula.imp (.mem x J) (.imp (.mem y J) (.imp (Force.valid w p) (.imp (Force.valid w q)
    (.imp (cutF p c q) (.imp (eqAt w p x y) (eqAt w q x y))))))

def claim (w : Site n) (c J x : Fin n) :=
  HF.Formula.all (.all (.all (matrix (((w.map Fin.succ).map Fin.succ).map Fin.succ)
    c.succ.succ.succ J.succ.succ.succ x.succ.succ.succ 2 1 0)))

def test (w : Site n) (c J : Fin n) := claim (w.map Fin.succ) c.succ J.succ 0

theorem matrixSize (w : Site n) (c J x y p q : Fin n) :
    depth (matrix w c J x y p q) ≤ 92 := by
  have u := Atoms.EqLogic.eqDepth w p x y
  have v := Atoms.EqLogic.eqDepth w q x y
  have k := dep_cut p c q
  simp only [matrix,Force.valid,depth]
  omega

theorem claimSize (w : Site n) (c J x : Fin n) : depth (claim w c J x) ≤ 95 := by
  have u := matrixSize (((w.map Fin.succ).map Fin.succ).map Fin.succ)
    c.succ.succ.succ J.succ.succ.succ x.succ.succ.succ 2 1 0
  simp only [claim,depth]
  omega

theorem testSize (w : Site n) (c J : Fin n) : depth (test w c J) ≤ 95 :=
  claimSize ..

theorem boxSize (w : Site n) (c J : Fin n) : depth (box (box (test w c J))) ≤ 2^251 := by
  have k := testSize w c J
  have u := Foundation.Chain.boxDepth (test w c J)
  have v := Foundation.Chain.boxDepth (box (test w c J))
  omega

end Descent

def descentRule : GroundRules.Rule :=
  GroundRules.Rule.induct (box (box (Descent.test (n:=5) ⟨0,1,2⟩ 3 4)))
    (by decide) (Descent.boxSize ..)

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Transversal
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteWindowDescentRule

-- BEGIN Q5Bounds.Q5.Lower.Frontend.ForcingMeasureLevels
section



/-! # Covering the two levels before either selection

The first level contains every subset of λ. The second contains every
family of subsets of λ. In particular, every subset of the selected
domain is in the second level, independently of which name was chosen.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Measure.Seed.Support.Pick
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open GraphKit (depth depth_and)
open Force (Pf T Site tr Bundle checkAt)
open Search.Reflection.Operation
open Search.Reflection.Operation.Forward.Joint
open Prepared.Bearing
open Pinned (targetSite)
open SetArithmetic (rename two three)
open Superhuge (subset both)
open Two (domain orderType)
open CodeInduction
open private smallFilter from Hub.ForcingMeasureMonotone
open private Force.trRename from Hub.CodeSiteTagRank

variable {n h : Nat} {Γ : List (HF.Formula n)} {w : Site n}
    {p L R : Fin n} {ρ : Fin 7 → Fin n} {Ω : List (HF.Formula 1)} {α : Fin 19 → Fin n}

def addFilters (Ω : List (HF.Formula 1)) :=
  closedAtInput (Filter.law (filterOn domainQ)) ::
  closedAtInput (Filter.law (filterOn seedQ)) :: Ω

theorem added (Ω : List (HF.Formula 1)) : FilterLaws (addFilters Ω) :=
  ⟨List.mem_cons_self,.tail _ List.mem_cons_self⟩

theorem background (b : Background Ω) : Background (addFilters Ω) := by
  have c := b.consClosed (Filter.atSetup ((smallFilter seedSmall).trans (by decide))) (by decide) (by decide)
  exact c.consClosed (Filter.atSetup ((smallFilter domainSmall).trans (by decide))) (by decide) (by decide)

def families : HF.Formula 2 :=
  .all (.imp (.all (.imp (.mem 0 1) (subset 0 3))) (.mem 0 1))

/-- Slots are the selected domain, κ, λ and the second level. -/
private def premises : List (HF.Formula 4) := [domain 0 1 2, rename (two 3 2) families]

private theorem covered : Pr premises (rename (two 3 0) covers) 64 := by
  let H := subset (0 : Fin 5) 1
  let Γ := H :: premises.map (rename Fin.succ)
  let Δ := (HF.Formula.mem 0 1 : HF.Formula 6) :: Γ.map (rename Fin.succ)
  have d : Pr Δ (domain 2 3 4) 0 :=
    take (.tail _ (.tail _ List.mem_cons_self))
  have s : Pr Δ (subset 1 2) 0 := take (.tail _ List.mem_cons_self)
  have k : Pr Δ (.mem 0 1) 0 := take List.mem_cons_self
  have a : Pr Δ (.imp (.mem 0 1) (.mem 0 2)) 2 := specialize s 0 (by decide)
  have b : Pr Δ (both (.mem 0 2) (andF (subset 0 4) (orderType 0 3))) 2 :=
    specialize d 0 (by decide +kernel)
  have c : Pr Δ (subset 0 4) 51 :=
    (ap (b.left (cost (by decide +kernel))) (ap a k)).left (cost (by decide +kernel))
  have r : Pr Γ (.all (.imp (.mem 0 1) (subset 0 4))) 57 :=
    c.impI.allI.enlarge (by decide +kernel) (by decide)
  have t : Pr Γ (.all (.imp (.all (.imp (.mem 0 1) (subset 0 5))) (.mem 0 5))) 0 :=
    take (.tail _ (.tail _ List.mem_cons_self))
  have z : Pr Γ (.imp (.all (.imp (.mem 0 1) (subset 0 4))) (.mem 0 4)) 2 :=
    specialize t 0 (by decide)
  exact (ap z r).impI.allI.enlarge (by decide +kernel) (by decide)

private def four (a b c d : Fin n) : Fin 4 → Fin n := Fin.cases a (three b c d)

attribute [local irreducible] Force.tr

theorem coverDomain
    (laws : Force.Laws Γ w) (live : Pf Γ (Force.valid w p) T)
    (names : ∀ i, Pf Γ (Force.named w (ρ i)) T)
    (level : Pf Γ (Force.named w R) T)
    (a : Pf Γ (tr w p ρ (domain 4 1 2)) h)
    (b : Pf Γ (tr w p (two R (ρ 2)) families) h)
    (enough : 2*T ≤ h) :
    Pf Γ (tr w p (two R (ρ 4)) covers) (h+1280) := by
  let σ := four (ρ 4) (ρ 1) (ρ 2) R
  have slots : ∀ i, Pf Γ (Force.named w (σ i)) T :=
    Fin.cases (names 4) (Fin.cases (names 1) (Fin.cases (names 2) (Fin.cases level (fun i => i.elim0))))
  have ready : Bundle.Ready Γ w p σ premises h := by
    refine ⟨⟨fun u i => ?_⟩,live,slots⟩
    simp only [premises,List.mem_cons,List.not_mem_nil,or_false] at i
    rcases i with rfl | rfl
    · rw [show domain (4 : Fin 7) 1 2 = rename (three 4 1 2) (domain 0 1 2) from rfl,
          Force.trRename,SetArithmetic.three_map] at a
      rw [show domain (0 : Fin 4) 1 2 = rename (three 0 1 2) (domain 0 1 2) from rfl,
          Force.trRename,SetArithmetic.three_map]
      exact a
    rw [Force.trRename,SetArithmetic.two_map]
    exact b
  have c := ready.force covered le_rfl (by
    simp only [premises,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,
      implies_true,and_true]; decide +kernel) laws enough
  rw [Force.trRename,SetArithmetic.two_map] at c
  exact c

end Q5Bounds.Frontend.SetProof.Measure.Seed.Support.Pick
end
end
-- END Q5Bounds.Q5.Lower.Frontend.ForcingMeasureLevels

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureCompareFirst
section



/-! # The ambient ordinal comparison from two instances of set induction

The outer induction compares an ordinal with every other ordinal.
The inner induction proves reverse inclusion under the two negative
comparison hypotheses. Both inductions take place in the same universe.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Measure.Seed.Support.Pick.Comparison
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open Q5Bounds.Theory (ordinalFormula transitiveFormula)
open CodeInduction
open Line.Ground (inductionF beforeF progressiveF)
open Superhuge (subset both uncountableCardinal)
open Q5Bounds.Frontend.SetProof.Order (closed EqEnv)
open SetArithmetic (rename two)
open private Line.downF from Hub.ClassCost

variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {x y z t : Fin n}

/-- Include irreflexivity, needed also at the larger checked ordinal. -/
def contrast (x : Fin n) : HF.Formula n :=
  andF ((HF.Formula.mem x x).imp .bot)
    ((ordinalFormula x).imp (.all ((ordinalFormula 0).imp
      (.imp ((HF.Formula.mem x.succ 0).imp .bot)
        (.imp ((HF.Formula.mem 0 x.succ).imp .bot) (.eq x.succ 0))))))

def outer : HF.Formula 3 := contrast 0
def inner : HF.Formula 3 := .imp (.mem 0 2) (.mem 0 1)
def reverseLaw : HF.Formula 0 := .all (.all (inductionF inner))

def prior (x : Fin n) : HF.Formula n :=
  .all (.imp (.mem 0 x.succ) (contrast 0))

structure Logic (Γ : List (HF.Formula n)) : Prop where
  eqs : EqEnv Γ
  ext : Pr Γ (closed n GroundMatrix.Equality.extF) 0
  ind : Pr Γ (closed n reverseLaw) 0

theorem Logic.map (A : Logic Γ) (i : Force.extend f Γ Δ) : Logic Δ := by
  have ext := move i A.ext
  have ind := move i A.ind
  exact ⟨A.eqs.map i, ext, ind⟩

theorem transfer (A : Logic Γ) (h : Pr Γ (.eq x y) d) (j : Pr Γ (.mem x z) 0) :
    Pr Γ (.mem y z) (max d 2 + 11) := by
  have r := Order.AtRank.refl (k:=R) (by decide) A.eqs z
  exact ap (Order.AtRank.mem (by decide) A.eqs h r) j

theorem fromSubsets (A : Logic Γ) (i : Pr Γ (subset x y) d) (j : Pr Γ (subset y x) e) :
    Pr Γ (.eq x y) (max d e + 31) := by
  have ext : Pr Γ (.imp (.all (both (.mem 0 x.succ) (.mem 0 y.succ))) (.eq x y)) 4 :=
    ((A.ext.allE x).allE y).enlarge (of_decide_eq_true rfl) le_rfl
  have a : Pr (Γ.map (rename Fin.succ)) (.imp (.mem 0 x.succ) (.mem 0 y.succ)) (d+2) :=
    i.fresh.enlarge (of_decide_eq_true rfl) le_rfl
  have b : Pr (Γ.map (rename Fin.succ)) (.imp (.mem 0 y.succ) (.mem 0 x.succ)) (e+2) :=
    j.fresh.enlarge (of_decide_eq_true rfl) le_rfl
  have p := (a.andI b (of_decide_eq_true rfl)).allI.enlarge
    (r:=R) (of_decide_eq_true rfl) le_rfl
  exact pad (ap ext p) (by omega)

theorem trans (o : Pr Γ (ordinalFormula x) 0) (i : Pr Γ (.mem y x) 0)
    (j : Pr Γ (.mem z y) 0) : Pr Γ (.mem z x) 30 := by
  have s := specialize (o.left (of_decide_eq_true rfl)) y (of_decide_eq_true rfl)
  exact ap (specialize (ap s i) z (of_decide_eq_true rfl)) j

theorem memberOrdinal (o : Pr Γ (ordinalFormula x) 0) (i : Pr Γ (.mem y x) 0) :
    Pr Γ (ordinalFormula y) 86 := by
  have members := o.right (of_decide_eq_true rfl)
  have first : Pr Γ (transitiveFormula y) 27 :=
    ap (specialize members y (of_decide_eq_true rfl)) i
  let Δ := HF.Formula.mem 0 y.succ :: Γ.map (rename Fin.succ)
  have j : Force.extend Fin.succ Γ Δ := Order.added _ _
  have child := trans (x:=x.succ) (y:=y.succ) (z:=0)
    (move j o) (move j i) (take List.mem_cons_self)
  have second : Pr Δ (transitiveFormula 0) 31 :=
    ap (specialize (move j members) 0 (of_decide_eq_true rfl)) child
  exact pad (first.andI (second.impI.allI.enlarge (of_decide_eq_true rfl) le_rfl)
    (of_decide_eq_true rfl)) (by decide)

/-- A member of X outside Z would make Z a member of X. -/
theorem contained (A : Logic Γ) (h : Pr Γ (prior x) 0)
    (o : Pr Γ (ordinalFormula x) 0) (u : Pr Γ (ordinalFormula z) 86)
    (out : Pr Γ (.imp (.mem z x) .bot) 0) : Pr Γ (subset x z) 124 := by
  let Δ := (HF.Formula.mem (0 : Fin (n+1)) z.succ).imp .bot ::
    HF.Formula.mem 0 x.succ :: Γ.map (rename Fin.succ)
  have i : Force.extend Fin.succ Γ Δ := fun _ a => .tail _ (.tail _ (List.mem_map_of_mem a))
  have mx : Pr Δ (.mem 0 x.succ) 0 := take (.tail _ List.mem_cons_self)
  have no : Pr Δ (.imp (.mem 0 z.succ) .bot) 0 := take List.mem_cons_self
  have ox : Pr Δ (ordinalFormula x.succ) 0 := move i o
  have notin : Pr Δ (.imp (.mem z.succ 0) .bot) 33 := by
    have j := Force.addContext Δ (.mem z.succ 0)
    exact (ap (move j (move i out))
      (trans (move j ox) (move j mx) (take List.mem_cons_self))).impI.enlarge
        (of_decide_eq_true rfl) le_rfl
  have c : Pr Δ (contrast 0) 3 :=
    ap (specialize (move i h) 0 (of_decide_eq_true rfl)) mx
  have a := ap (c.right (of_decide_eq_true rfl)) (memberOrdinal ox mx)
  have oz : Pr Δ (ordinalFormula z.succ) 86 := move i u
  have b := ap (specialize a z.succ (of_decide_eq_true rfl)) oz
  have same : Pr Δ (.eq 0 z.succ) 92 := ap (ap b no) notin
  have bad := ap (move i out) (transfer (A.map i) same mx)
  exact bad.impI.classical.impI.allI.enlarge (of_decide_eq_true rfl) (by decide)

end Q5Bounds.Frontend.SetProof.Measure.Seed.Support.Pick.Comparison
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureCompareFirst

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSitePureFoundation
section


/-! # Induction on the complement of a set supplies Foundation in its rank -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Core
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename)
open GraphKit (depth depth_and depth_ex)
open Prepared.Tag (closedAt)
open Order.Compose (iffF)
open private Line.downF Line.powersF Line.omegaF from Hub.ClassCost
open private LaverWA0.VonNeumannArithmetic.inductiveSet from Q5Bounds.Theory.VonNeumannArithmetic
variable {n d e : Nat} {Γ : List (HF.Formula n)} {p q : HF.Formula n}
  {P : HF.Formula (n+1)} {x y z c : Fin n}

open Line.Ground (inductionF beforeF progressiveF)

def avoids : HF.Formula 3 := .imp (.mem 0 1) .bot
def ambientInd : HF.Formula 1 := .all (inductionF avoids)
def minimal : HF.Formula 3 :=
  andF (.mem 0 1) (restrictAt 2 (.imp (.mem 0 2) (.imp (.mem 0 1) .bot)))

private theorem minimalAt {Δ : List (HF.Formula 3)}
    (i : Proof Δ (beforeF avoids) 0) (m : Proof Δ (.mem 0 1) 0) :
    Proof Δ minimal 48 := by
  let A := HF.Formula.mem (0 : Fin 4) 3
  let B := HF.Formula.mem (0 : Fin 4) 2
  let C := HF.Formula.mem (0 : Fin 4) 1
  let Ξ := C :: B :: A :: Δ.map (rename Fin.succ)
  have a : Proof Ξ B 0 := useHyp (.tail _ List.mem_cons_self)
  have b : Proof Ξ C 0 := useHyp List.mem_cons_self
  have t : Proof Ξ (C.imp (B.imp .bot)) 2 :=
    more C (more B (more A (i.fresh.enlarge (of_decide_eq_true rfl) le_rfl)))
  have v := ((t.mp b).mp a).impI.impI.impI.allI
  exact (m.andI (v.enlarge (r:=4096) (e:=14) (of_decide_eq_true rfl) le_rfl)
    (of_decide_eq_true rfl)).enlarge (of_decide_eq_true rfl) (by decide)

private theorem progress {Δ : List (HF.Formula 2)}
    (down : Proof Δ (downAt 1) 0) (m : Proof Δ (.mem 0 1) 0)
    (no : Proof Δ ((inside 1 minimal).imp .bot) 0) :
    Proof Δ (progressiveF avoids) 80 := by
  let A := beforeF avoids
  let B := HF.Formula.mem (0 : Fin 3) 1
  let Ξ := B :: A :: Δ.map (rename Fin.succ)
  have i : Proof Ξ A 0 := useHyp (.tail _ List.mem_cons_self)
  have j : Proof Ξ B 0 := useHyp List.mem_cons_self
  have l := descend (c:=2) (x:=1) (more B (more A (up down))) (more B (more A (up m))) j
  have a := insideI (c:=2) (P:=andF (.mem 0 2) (restrictAt 3 (.imp (.mem 0 3) (.imp (.mem 0 1) .bot))))
    0 l (minimalAt i j) (of_decide_eq_true rfl)
  have b := (more B (more A (up no))).mp a
  exact b.impI.impI.allI.enlarge (of_decide_eq_true rfl) (by decide)

theorem foundation : Deduces ambientInd .foundation := by
  let A := HF.Formula.mem (0 : Fin 2) 1
  let B := inside (1 : Fin 2) (.mem 0 1)
  let N := (inside (1 : Fin 2) minimal).imp .bot
  let Ξ := N :: B :: A :: [Line.downF,ambientInd].map (rename Fin.succ)
  have no : Proof Ξ N 0 := useHyp List.mem_cons_self
  have witness : Proof Ξ B 0 := useHyp (.tail _ List.mem_cons_self)
  have m : Proof Ξ A 0 := useHyp (.tail _ (.tail _ List.mem_cons_self))
  have d : Proof Ξ (downAt 1) 0 := useHyp (.tail _ (.tail _ (.tail _ List.mem_cons_self)))
  have t : Proof Ξ (inductionF avoids) 2 :=
    more N (more B (more A ((useHyp (p:=ambientInd) (.tail _ List.mem_cons_self)).fresh.enlarge
      (of_decide_eq_true rfl) le_rfl)))
  have r := restrictAll 1 (t.mp (progress d m no)) (of_decide_eq_true rfl)
  exact (witness.mp r).impI.classical.impI.impI.allI.enlarge (of_decide_eq_true rfl) (by decide)

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Core
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSitePureFoundation
