import Hub.CodeSitePowerShortEarlier
import Hub.CodeHeadShortDensity
import Hub.CodeSitePowerCommonRows
import Hub.CodeSiteRankPairReverse

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSitePowerShortRecords
section



/-! A separated graph of all checked readings, indexed by the pair of the index and the head. -/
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

open GraphCollect.Assemble.Gap.Early.Index.DC.First
open HeadForcing.Dependent.Transition (validStep validPrefix prefixArgs carryPrefix refinePrefix)
open HeadForcing.Dependent.Transition.Short (belowLink carryLink)
open private lower from Hub.CodeSiteBuildRows
open private Union.single from Hub.CodeSiteRankPowerEntry
variable {A : QuotientRows.Args n} {J I F : Fin n}
attribute [local irreducible] checkAt

open GroundRules (Ready Rule)
open Order.Compose (iffF)
open HeadForcing.Normal (ProductBound withProduct)
open HeadForcing.Dependent.Transition.Short (Rules sameMap)
open Hierarchy.FirstHead (powerLaw renameAtomic)
namespace MixedHistory.Records
variable {K₀ G E L : Fin n} {laws : List Rule}

/-- Both selectors are retained. The key is the pair of the index j
and the head q, and the value is the actual condition x. -/
def fields (A : QuotientRows.Args n) (i v s r j q k x J Y : Fin n) :=
  andF (op j q k) (andF (op k x r) (andF (.mem j i)
    (andF (.mem q A.C) (andF (entry A.R q v)
      (andF (QuotientRows.payload .member A q x)
        (andF (checkAt J j) (andF (checkAt Y x) (Link A.head q s J Y))))))))

def records (A : QuotientRows.Args n) (i v s r : Fin n) :=
  let f : Fin n → Fin (n+6) :=
    Fin.succ ∘ Fin.succ ∘ Fin.succ ∘ Fin.succ ∘ Fin.succ ∘ Fin.succ
  ex (ex (ex (ex (ex (ex (fields (A.map f) (f i) (f v) (f s) (f r) 5 4 3 2 1 0))))))

def describes (A : QuotientRows.Args n) (i v s B G : Fin n) :=
  HF.Formula.all (iffF (.mem 0 G.succ)
    (andF (.mem 0 B.succ) (records (A.map Fin.succ) i.succ v.succ s.succ 0)))

theorem fieldsMap (f : Fin n → Fin m) :
    rename f (fields A i v s r j q l x J Y) =
      fields (A.map f) (f i) (f v) (f s) (f r) (f j) (f q) (f l) (f x) (f J) (f Y) := by
  simp only [fields,Line.rename_and,QuotientRows.payloadMap,Decide.renCheck,Link,tr,
    renameAtomic,SetArithmetic.three_map]
  rfl

theorem recordsMap (f : Fin n → Fin m) :
    rename f (records A i v s r) = records (A.map f) (f i) (f v) (f s) (f r) := by
  simp only [records,Line.rename_ex,fieldsMap]
  rfl

theorem describesMap (f : Fin n → Fin m) :
    rename f (describes A i v s B G) = describes (A.map f) (f i) (f v) (f s) (f B) (f G) := by
  simp only [describes,iffF,rename,Line.rename_and,recordsMap]
  rfl

def filter : HF.Formula 8 := records ⟨1,2,3,⟨4,4,4⟩,4,4,4⟩ 5 6 7 0

theorem filterSize : depth filter ≤ 350 := by decide +kernel

def slots (A : QuotientRows.Args n) (i v s : Fin n) : Fin 7 → Fin n :=
  Fin.cases A.C (Fin.cases A.R (Fin.cases A.θ (Fin.cases A.w.carrier (three i v s))))

theorem recordsSize (A : QuotientRows.Args n) (i v s r : Fin n) :
    depth (records A i v s r) ≤ 350 := by
  have h := (depth_rename (Fin.cases r (slots A i v s)) filter).le.trans filterSize
  unfold filter at h
  rw [recordsMap] at h
  exact h

theorem describesSize (A : QuotientRows.Args n) (i v s B G : Fin n) :
    depth (describes A i v s B G) ≤ 400 := by
  have h := recordsSize (A.map Fin.succ) i.succ v.succ s.succ 0
  simp only [describes,iffF,depth_and,depth]
  omega

def rule : Rule := Rule.separate (n:=7) filter (by decide) (filterSize.trans (by decide))

structure Table (Γ : List (HF.Formula n)) (A : QuotientRows.Args n) (i v s K₀ B G : Fin n) :
    Prop where
  keys : ProductBound Γ i A.C K₀
  rows : ProductBound Γ K₀ A.w.carrier B
  law : Pf Γ (describes A i v s B G) 0

theorem Table.map (t : Table Γ A i v s K₀ B G) (k : Force.extend f Γ Δ) :
    Table Δ (A.map f) (f i) (f v) (f s) (f K₀) (f B) (f G) :=
  ⟨ProductBound.map t.keys k,ProductBound.map t.rows k,
    by rw [← describesMap]; exact carry k t.law⟩

theorem Table.row (t : Table Γ A i v s K₀ B G) (r : Fin n) :
    Hit Γ (iffF (.mem r G) (andF (.mem r B) (records A i v s r))) 2 := by
  have p := Hit.mk t.law ((describesSize ..).trans (by decide))
  unfold describes at p
  have b := p.atSlot r
  simp only [iffF,rename,Line.rename_and,recordsMap] at b
  exact b

private theorem separate (h : Ready Γ laws) (paid : rule ∈ laws)
    (A : QuotientRows.Args n) (i v s B : Fin n) :
    Pf Γ (ex (describes (A.map Fin.succ) i.succ v.succ s.succ B.succ 0)) 16 := by
  have j : Rule.separate (n:=7) filter (by decide) (filterSize.trans (by decide)) ∈ laws := paid
  have k := h.separate j B (slots A i v s)
  simp only [PathSeparate.schema,Line.rename_ex,Line.rename_and,rename,filter,recordsMap] at k
  exact k

theorem withTable (h : Ready Γ laws) (paid : rule ∈ laws) (R : Rules Γ A.head)
    (un : Atoms.Equation.Unions Γ) (pwr : Order.closed n powerLaw ∈ Γ)
    (i v s : Fin n)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ K₀ B G, Table Δ (A.map f) (f i) (f v) (f s) K₀ B G → Pf Δ .bot d) :
    Pf Γ .bot (max 16 d+440) := by
  refine pad (withProduct (d:=max 16 d+240) i A.C R.E R.pair un pwr ?_) (by omega)
  intro m Δ f k c keys
  have u := R.map k
  refine pad (withProduct (d:=max 16 d+48) c (f A.w.carrier) u.E u.pair (un.map k)
    (DecoderArithmetic.Values.closedMap k pwr) ?_) (by omega)
  intro o Ξ g l b rows
  have kl := comp k l
  let P := describes ((A.map (g ∘ f)).map Fin.succ) (g (f i)).succ
    (g (f v)).succ (g (f s)).succ b.succ 0
  have j := Order.added P Ξ
  have keys' : ProductBound (P :: Ξ.map (rename Fin.succ)) (g (f i)).succ (g (f A.C)).succ
      (g c).succ := ProductBound.map keys (comp l j)
  have rows' : ProductBound (P :: Ξ.map (rename Fin.succ)) (g c).succ (g (f A.w.carrier)).succ
      b.succ := ProductBound.map rows j
  have ans := go (comp kl j) (g c).succ b.succ 0 ⟨keys',rows',get List.mem_cons_self⟩
  have sz : depth (ex P) ≤ 430 := by
    have a : depth P ≤ 400 := describesSize ..
    rw [depth_ex]; omega
  exact (separate (h.map kl) paid (A.map (g ∘ f)) (g (f i)) (g (f v)) (g (f s)) b).exE
    (q:=.bot) ans (Order.room sz) (of_decide_eq_true rfl)

theorem Table.read (t : Table Γ A i v s K₀ B G)
    (mem : Pf Γ (.mem r G) 512)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ j q k x J Y, Hit Δ (fields (A.map f) (f i) (f v) (f s) (f r) j q k x J Y) 0 →
      Pf Δ .bot d) :
    Pf Γ .bot (max 512 d + 512) := by
  have h := ((t.row r).left.ap mem).right
  unfold records at h
  refine pad (Union.single (Q:=.bot) (d:=d+240) h (of_decide_eq_true rfl) ?_) (by omega)
  intro _ j₁ h₁ _
  refine pad (Union.single (Q:=.bot) (d:=d+192) h₁ (of_decide_eq_true rfl) ?_) (by omega)
  intro _ j₂ h₂ _
  refine pad (Union.single (Q:=.bot) (d:=d+144) h₂ (of_decide_eq_true rfl) ?_) (by omega)
  intro _ j₃ h₃ _
  refine pad (Union.single (Q:=.bot) (d:=d+96) h₃ (of_decide_eq_true rfl) ?_) (by omega)
  intro _ j₄ h₄ _
  refine pad (Union.single (Q:=.bot) (d:=d+48) h₄ (of_decide_eq_true rfl) ?_) (by omega)
  intro _ j₅ h₅ _
  refine pad (Union.single (Q:=.bot) (d:=d) h₅ (of_decide_eq_true rfl) ?_) (by omega)
  intro _ j₆ h₆ _
  exact go (comp j₁ (comp j₂ (comp j₃ (comp j₄ (comp j₅ j₆))))) 5 4 3 2 1 0 h₆

attribute [local irreducible] Q5Bounds.Choice.SetForcing.Atomic.translate

private theorem emit (key : Pf Γ (op j q l) 0) (row : Pf Γ (op l x r) 0)
    (hj : Pf Γ (.mem j i) 24) (cj : Pf Γ (checkAt J j) 24)
    (vq : Pf Γ (Force.valid A.head q) 512) (qv : Pf Γ (edge A.head q v) (2^240))
    (vx : Pf Γ (Force.valid A.w x) 512) (cy : Pf Γ (checkAt Y x) 2000)
    (below : Admits Γ A.head A.θ q x (2^239)) (link : Pf Γ (Link A.head q s J Y) 512) :
    Pf Γ (records A i v s r) (2^240+400) := by
  have active := QuotientRows.activePayload (A:=A) vx below
  have h : Goal Γ (fields A i v s r j q l x J Y) (2^240+328) := by
    unfold fields
    exact ((done key).leftRight ((done row).leftRight ((done hj).leftRight
      ((done vq).leftRight ((done qv).leftRight ((done active).leftRight
        ((done cj).leftRight ((done cy).leftRight (done link))))))))).raise (by decide)
  refine (show Goal Γ (records A i v s r) (2^240+400) from ?_)
    ((recordsSize ..).trans (by decide))
  unfold records
  refine Goal.witness (d:=2^240+388) j ?_
  simp only [Line.rename_ex,fieldsMap]
  refine Goal.witness (d:=2^240+376) q ?_
  simp only [Line.rename_ex,fieldsMap]
  refine Goal.witness (d:=2^240+364) l ?_
  simp only [Line.rename_ex,fieldsMap]
  refine Goal.witness (d:=2^240+352) x ?_
  simp only [Line.rename_ex,fieldsMap]
  refine Goal.witness (d:=2^240+340) J ?_
  rw [Line.rename_ex,fieldsMap]
  refine Goal.witness (d:=2^240+328) Y ?_
  rw [fieldsMap]
  exact h

private theorem withinProduct (t : Table Γ A i v s K₀ B G)
    (key : Pf Γ (op j q l) 0) (row : Pf Γ (op l x r) 0)
    (hj : Pf Γ (.mem j i) 24)
    (vq : Pf Γ (Force.valid A.head q) 512) (vx : Pf Γ (Force.valid A.w x) 512) :
    Pf Γ (.mem r B) 3000 := by
  let P := HF.Formula.mem q A.C
  have k := Force.addContext Γ P
  have bound := t.keys k j q l (Order.extra P hj) (get List.mem_cons_self)
    (pad (Order.extra P key) (by decide))
  have item := bound.inlineProof vq
  let H := HF.Formula.mem l K₀
  let X := HF.Formula.mem x A.w.carrier
  have u := comp (Force.addContext Γ H) (Force.addContext _ X)
  have val := t.rows u l x r (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
    (pad (Order.extra X (Order.extra H row)) (by decide))
  exact pad ((val.inlineProof (Order.extra H vx)).inlineProof item) (by decide)

theorem Table.put (t : Table Γ A i v s K₀ B G)
    (key : Pf Γ (op j q l) 0) (row : Pf Γ (op l x r) 0)
    (hj : Pf Γ (.mem j i) 24) (cj : Pf Γ (checkAt J j) 24)
    (vq : Pf Γ (Force.valid A.head q) 512) (qv : Pf Γ (edge A.head q v) (2^240))
    (vx : Pf Γ (Force.valid A.w x) 512) (cy : Pf Γ (checkAt Y x) 2000)
    (below : Admits Γ A.head A.θ q x (2^239)) (link : Pf Γ (Link A.head q s J Y) 512) :
    Pf Γ (.mem r G) (2^240+500) := by
  have a := withinProduct t key row hj vq vx
  have b := emit (A:=A) key row hj cj vq qv vx cy below link
  have h := t.row r
  exact pad (ap h.right.pf (((done a).leftRight (done b)) h.right.assume.size)) (by decide)

def Covered (Γ : List (HF.Formula n)) (w : Site n) (C G z : Fin n) : Prop :=
  ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ j q k x r, Pf Δ (.mem q (f C)) 512 → Pf Δ (Force.valid (w.map f) x) 512 →
      Pf Δ (op j q k) 0 → Pf Δ (op k x r) 0 →
      Pf Δ (.mem r (f G)) (2^240+500) →
      Pf Δ (covers (w.map f) (f z) q x) (2^243)

theorem Table.protect (t : Table Γ A i v s K₀ B G)
    (pair : Order.pairLaw n ∈ Γ) (cov : Covered Γ A.w A.C G z) :
    Protect Γ A i v s z := by
  intro m Δ f k j J q x Y hj cj vq qv vx cy below link
  have pair' := Decide.Graph.carryPair k pair
  refine pad (Atoms.Equation.openOne (e:=2^243+48) (Order.makePairs pair' j q)
    (of_decide_eq_true rfl) ((coversSize ..).trans (by decide)) ?_) (by decide)
  intro Ξ l key
  rw [coversMap]
  refine pad (Atoms.Equation.openOne (e:=2^243)
    (Order.makePairs (Decide.Graph.carryPair l pair') 0 x.succ)
    (of_decide_eq_true rfl) ((coversSize ..).trans (by decide)) ?_) (by decide)
  intro Λ u row
  rw [coversMap]
  have lu := comp l u
  have all := comp k lu
  have m' := (t.map k).map lu
  have key' : Pf Λ (op j.succ.succ q.succ.succ 1) 0 := carry u key
  have hj' := carry lu hj
  have cj' := carryCheck lu cj
  have vq' := carryValid lu vq
  have qv' := carryEdge lu qv
  have vx' := carryValid lu vx
  have cy' := carryCheck lu cy
  have below' := below.map lu
  have link' := carryLink lu link
  have record := m'.put key' row hj' cj' vq' qv' vx' cy' below' link'
  exact cov all j.succ.succ q.succ.succ 1 x.succ.succ 0 vq' vx' key' row record

/-- Remaining ground construction on a separated graph of all records. -/
def Bound (Ω : List (HF.Formula 1)) : Prop :=
  ∀ {n} {Γ : List (HF.Formula n)} {α : Fin 19 → Fin n}
    {θ H u β M t y σ C R κ p X D U B T K₀ L G},
    Query Ω Γ α θ H u β M t y σ C R κ p X D →
    Names Γ ⟨C,R,θ,targetSite α,u,σ,y⟩ X U B T →
    ∀ i a s v, (Pf Γ (.mem i σ) 24 ∨ i = σ) → Pf Γ (checkAt a i) 24 →
      Pf Γ (.mem v C) 512 → Pf Γ (entry R v p) (2^239+18) →
      Pf Γ (History ⟨C,R,α 16⟩ v a X s) (2^247) →
      Pf Γ (GoodAt ⟨C,R,α 16⟩ v a s U B T D) (2^247) →
    Table Γ ⟨C,R,θ,targetSite α,u,σ,y⟩ i v s K₀ L G →
    ∀ {e : Nat}, (∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m},
      Force.extend f Γ Δ → ∀ z,
        Pf Δ (Force.valid (targetSite (f ∘ α)) z) 512 →
        Pf Δ (cutF z (f θ) (f v)) 512 →
        Pf Δ (edge (targetSite (f ∘ α)) z (f t)) (2^244) →
        Covered Δ (targetSite (f ∘ α)) (f C) (f G) z → Pf Δ .bot e) →
      Pf Γ .bot (max moveBudget e + 2^243)

theorem Bound.mixing (fees : closedAtInput rule.sentence ∈ Ω) (mix : Bound Ω) :
    Mixing Ω := by
  intro n Γ α θ H u β M t y σ C R κ p X D U B T a names i b s v hi cb vv vp hist ok e go
  let A : QuotientRows.Args n := ⟨C,R,θ,targetSite α,u,σ,y⟩
  have law : Ready Γ [rule] := BoundedName.receipt a.scope fees
  have paid := a.paid
  have rr : Rules Γ A.head :=
    ⟨a.data,a.order,paid.basis.ords.ground.equality,paid.basis.pair,
      paid.zero,paid.basis.unique,paid.checks⟩
  refine pad (withTable (A:=A) (d:=max moveBudget e+2^243) law List.mem_cons_self
    rr a.zone.un paid.basis.power i v s ?_) (by omega)
  intro m Δ f j K₀ L G tab
  have pos : Pf Δ (.mem (f i) (f σ)) 24 ∨ f i = f σ := by
    rcases hi with lt | eq
    · have lt' := carry j lt
      exact .inl lt'
    · exact .inr (congrArg f eq)
  refine mix (e:=e) (a.map j) (names.map j) (f i) (f b) (f s) (f v) pos
    (carryCheck j cb) (carry j vv) (carry j vp)
    (HeadForcing.Dependent.Transition.carryHistory j hist) (carryPrefix j ok) tab ?_
  intro l Ξ g k z vz cz zt cov
  have all := comp j k
  exact go all z vz cz zt ((tab.map k).protect (Decide.Graph.carryPair all rr.pair) cov)

open private HeadForcing.Normal.supplies from Hub.CodeSiteRankPairReverse

open GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion.PathName (atSingle)

/-- Agreement of outputs recorded for one key does not require
a deciding antichain. Both readings persist to the same head. -/
private theorem agreeAt (R : Rules Γ w) (same : Pf Γ (Same.allChecks w) (2^246+31))
    (vp : Pf Γ (Force.valid w p) 512) (hist : Pf Γ (History w p a X s) (2^247+2000))
    (cx : Pf Γ (checkAt c x) 512) (cy : Pf Γ (checkAt Y y) 512)
    (one : Pf Γ (Link w p s J c) (2^244+13000)) (two' : Pf Γ (Link w p s J Y) (2^244+13000)) :
    Pf Γ (.eq x y) (2^247+3000) := by
  let P := (HF.Formula.eq x y).imp .bot
  have add := Force.addContext Γ P
  have out : Pf (P :: Γ) .bot (2^247+2900) := by
    have v := carryValid add vp
    have h := HeadForcing.Dependent.Transition.carryHistory add hist
    change Pf (P :: Γ) (tr p w.carrier w.order (three s a X)
      (andF (functional 0) (andF HeadForcing.Normal.supplies HeadForcing.Normal.noStrays))) _ at h
    refine pad (HeadForcing.Dependent.openBoth (e:=2^247+2750) (R.O.map add) v
      (.every (.every (.every .arrow))) (by decide +kernel) h ?_) (by decide)
    intro m Δ f k q vq qp fn _
    have all := comp add k
    have g := R.O.map all
    have vq' := pad vq (show 0 ≤ 512 by decide)
    have vp' := carryValid all vp
    have left := belowLink g vp' vq' qp (carryLink all one)
    have right := belowLink g vp' vq' qp (carryLink all two')
    rw [SetArithmetic.three_map] at fn
    have neg : Pf Δ ((HF.Formula.eq (f x) (f y)).imp .bot) 0 :=
      get (k _ List.mem_cons_self)
    have yes := Same.toGround (sameMap all same) (pad vq' (by decide))
      (pad (carryCheck all cx) (by decide)) (pad (carryCheck all cy) (by decide))
    have z := atSingle g vq' (ap (g.refl q) vq') fn
      (pad left (by decide)) (pad right (by decide))
    exact pad (ap neg (ap yes z)) (by decide)
  apply out.impI.classical.enlarge _ (by decide)
  exact of_decide_eq_true rfl

private theorem changeIndex (E : Order.EqEnv Γ)
    (same : Pf Γ (.eq I J) (2^244)) (h : Pf Γ (Link w p s I Y) 512) :
    Pf Γ (Link w p s J Y) (2^244+13000) := by
  let P : HF.Formula 6 := Link ⟨1,2,2⟩ 3 4 0 5
  let args : Fin 5 → Fin n := Fin.cases w.carrier (Fin.cases w.order (three p s Y))
  have small : depth P ≤ 1000 :=
    (Source.Forcing.Realize.Critical.forceDepth (entry (0:Fin 3) 1 2) (3:Fin 6)
      1 2 (three 4 0 5)).trans (by decide +kernel)
  have read : Pf Γ (rename (Fin.cases I args) P) 512 := by
    unfold P Link tr
    rw [renameAtomic,SetArithmetic.three_map]
    exact h
  have u := Greatest.Permutation.changeFirst E P small args same read
  unfold P Link tr at u
  rw [renameAtomic,SetArithmetic.three_map] at u
  exact pad u (by decide)

/-- Two witnesses of one index may use different check names. Uniqueness
of checks aligns the source entries before applying functionality. -/
theorem agree (R : Rules Γ w) (same : Pf Γ (Same.allChecks w) (2^246+31))
    (vp : Pf Γ (Force.valid w p) 512) (hist : Pf Γ (History w p a X s) (2^247+2000))
    (cj : Pf Γ (checkAt J j) 512) (ci : Pf Γ (checkAt I j) 512)
    (cx : Pf Γ (checkAt c x) 512) (cy : Pf Γ (checkAt Y y) 512)
    (one : Pf Γ (Link w p s J c) 512) (two' : Pf Γ (Link w p s I Y) 512) :
    Pf Γ (.eq x y) (2^247+3000) := by
  have h := R.uniq (Atoms.EqLogic.keep (fun _ h => h)) j I J ci cj
  exact agreeAt R same vp hist cx cy (pad one (by decide)) (changeIndex R.E h two')

end MixedHistory.Records

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Power.Recode.Common
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSitePowerShortRecords

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeHeadShortSupply
section



/-! # Reading the actual child at a checked index

After the totality clause has supplied a value, membership in Y chooses
an active child at a further refinement. Persist the forced entry and
replace its last argument by that very child before recording it. -/
set_option pp.maxSteps 900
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
open private Line.rename_and Line.rename_ex Line.rename_comp
  from Hub.ClassCost
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {W : Site n} {f : Fin n → Fin m}
  {v z y j b x r c u I J F R B Y S : Fin n}
local notation "op" => VonNeumannArithmetic.ordered

open private Normal.supplies from Hub.CodeSiteRankPairReverse
open private lower from Hub.CodeSiteBuildRows

private theorem atIndex {σ : Fin 4 → Fin n}
    (h : Pf Γ (memAt W v (σ 0) (σ 2)) d) :
    Pf Γ (tr v W.carrier W.order σ (.mem 0 2)) d := h

attribute [local irreducible] Q5Bounds.Choice.SetForcing.Atomic.translate memAt

theorem obtainValue (C : Rules Γ W) (vz : Pf Γ (Force.valid W z) 512)
    (hi : Pf Γ (memAt W z j J) (2^245))
    (law : Pf Γ (History W z J Y S) d)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ y b, Pf Δ (Force.valid (W.map f) y) 512 → Pf Δ (edge (W.map f) y (f z)) (2^240) →
       Pf Δ (memAt (W.map f) y b (f Y)) (2^245) →
       Pf Δ (Link (W.map f) y (f S) (f j) b) 0 → Pf Δ .bot e) :
    Pf Γ .bot (max (max d (2^246)) e + 200) := by
  change Pf Γ (tr z W.carrier W.order (three S J Y)
    (andF (functional 0) (andF Normal.supplies Normal.noStrays))) _ at law
  refine pad (Normal.takeRight (e:=max (2^246) e+150) C.O vz
    (by decide +kernel) law ?_) (by omega)
  intro m Δ f i q vq qz both
  have vq' := pad vq (by decide : 0 ≤ 512)
  refine pad (openBoth (a:=Normal.supplies) (b:=Normal.noStrays)
    (e:=max (2^246) e+125) (C.O.map i)
    vq' (.every .arrow) (by decide +kernel) both ?_) (by omega)
  intro l Ξ g k r vr rq total _
  have ik := comp i k
  have vr' := pad vr (by decide : 0 ≤ 512)
  have rz := chainJoin (C.O.map ik) (carryValid ik vz) (carry k vq') vr' rq (carry k qz)
  have mem := lower (C.A.map ik) (carryValid ik vz) vr' rz (carryMem ik hi)
  unfold Normal.supplies at total
  rw [SetArithmetic.three_map,SetArithmetic.three_map] at total
  have next := everyAt (by decide +kernel) total (g (f j))
  have ans := applyAt (by decide +kernel) next vr (ap ((C.O.map ik).refl r) vr)
    (atIndex (W:=W.map (g ∘ f)) (v:=r)
      (σ:=Fin.cases (g (f j)) (three (g (f S)) (g (f J)) (g (f Y)))) mem)
  refine pad (openEx (a:=andF (.mem (0:Fin 5) 4) (entry 2 1 0))
    (e:=max (2^245) e+44) (C.O.map ik) vr'
    (by decide +kernel) ans ?_) (by unfold Force.T; omega)
  intro o Θ t a h b vh hr row
  have ika := comp ik a
  have vh' := pad vh (by decide : 0 ≤ 512)
  have hz := chainJoin (C.O.map ika) (carryValid ika vz) (carry a vr') vh' hr (carry a rz)
  refine pad (Normal.takeMember (e:=e) (j:=(0:Fin 5)) (u:=4) (b:=entry 2 1 0)
    (C.A.map ika) (C.O.map ika) vh'
    (by decide +kernel) row ?_) (by omega)
  intro o' Λ α s y vy yh got link
  have all := comp ika s
  have vy' := pad vy (by decide : 0 ≤ 512)
  have yz := chainJoin (C.O.map all) (carryValid all vz) (carry s vh') vy' yh (carry s hz)
  rw [show entry (2:Fin 5) 1 0 = rename (three 2 1 0) (entry 0 1 2) by rfl,
    reindex,SetArithmetic.three_map] at link
  exact go all y (α b) vy' (pad yz (by decide)) (pad got (by decide)) link

end Q5Bounds.Frontend.SetProof.HeadForcing.Dependent.Transition.Short.Origin
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeHeadShortSupply

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSitePowerShortDense
section


/-! Recover a ready value together with a covering selector at each checked index. -/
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

open GraphCollect.Assemble.Gap.Early.Index.DC.First
open HeadForcing.Dependent.Transition (validStep validPrefix prefixArgs carryPrefix refinePrefix)
open HeadForcing.Dependent.Transition.Short (belowLink carryLink)
open private lower from Hub.CodeSiteBuildRows
open private Union.single from Hub.CodeSiteRankPowerEntry
variable {A : QuotientRows.Args n} {J I F : Fin n}
attribute [local irreducible] checkAt

open HeadForcing.Dependent.Transition.Short (Rules sameMap)
open private MixedHistory.budget from Hub.CodeSitePowerShortEarlier

namespace MixedHistory

open HeadForcing.Dependent.Transition (carryHistory refineHistory)
open HeadForcing.Dependent.Transition.Short.Origin (obtainValue)
attribute [local irreducible] Q5Bounds.Choice.SetForcing.Atomic.translate

private theorem atMember (R : Rules Γ w) (vp : Pf Γ (Force.valid w p) 512)
    (ca : Pf Γ (checkAt a i) 24) (cj : Pf Γ (checkAt J j) 512)
    (hi : Pf Γ (.mem j i) 48) : Pf Γ (memAt w p J a) (2^245) := by
  have act := Decide.Graph.realiseAt w p R.E R.pair R.zero R.uniq
    (pad ca (by decide)) (pad hi (by decide)) cj
  exact pad (Decide.childMember R.A vp act) (by decide)

private theorem readDecision (R : Rules Γ A.head) (N : Names Γ A X U B T)
    (same : Pf Γ (Same.allChecks A.head) (2^246+31))
    (vv : Pf Γ (Force.valid A.head v) 512) (vp : Pf Γ (Force.valid A.head p) 512)
    (pv : Pf Γ (edge A.head p v) (2^242))
    (ca : Pf Γ (checkAt a i) 24) (ok : Pf Γ (GoodAt A.head v a s U B T t) (2^247))
    (hi : Pf Γ (.mem j i) 48) (cj : Pf Γ (checkAt J j) 512)
    (cx : Pf Γ (checkAt Y x) 2000) (read : Pf Γ (Link A.head p s J Y) (2^247))
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      Pf Δ (ready (A.w.map f) (f A.u) (f A.σ) (f A.y) (f j) (f x)) 512 → Pf Δ .bot e) :
    Pf Γ .bot (max e MixedHistory.budget+30000) := by
  have size : depth (Link A.head p s J Y) ≤ 256 :=
    (Source.Forcing.Realize.Critical.forceDepth (entry (0:Fin 3) 1 2) p
      A.head.carrier A.head.order (three s J Y)).trans (by decide +kernel)
  have m := atMember R vp ca cj hi
  let P := edge A.head p v
  let Q := Link A.head p s J Y
  have k := comp (Force.addContext Γ P) (Force.addContext _ Q)
  have u := R.map k
  have w := carryValid k vp
  have good := refinePrefix u.O (carryValid k vv) w
    (get (.tail _ List.mem_cons_self)) (carryPrefix k ok)
  have law := step u.O w good (pad (carryMem k m) (by decide))
    (y:=Y) (j:=J) (get List.mem_cons_self)
  have body := stepReady (A:=A) (e:=e) u (N.map k) (sameMap k same) w
    (pad (carryCheck k cj) (by decide)) (carryCheck k cx) law (fun i => go (comp k i))
  have cut := Greatest.Permutation.cite (Q:=.bot) (Order.extra P read)
    (size.trans (by decide)) (of_decide_eq_true rfl) body
  exact pad (Greatest.Permutation.cite (Q:=.bot) pv (of_decide_eq_true rfl)
    (of_decide_eq_true rfl) cut) (by unfold MixedHistory.budget; omega)

private theorem coveredValue (L : Protect Γ A i v s z) (R : Rules Γ A.head)
    (N : Names Γ A X U B T) (same : Pf Γ (Same.allChecks A.head) (2^246+31))
    (vv : Pf Γ (Force.valid A.head v) 512) (vp : Pf Γ (Force.valid A.head p) 512)
    (pv : Pf Γ (edge A.head p v) (2^239))
    (ca : Pf Γ (checkAt a i) 24) (ok : Pf Γ (GoodAt A.head v a s U B T t) (2^247))
    (hi : Pf Γ (.mem j i) 48) (cj : Pf Γ (checkAt J j) 512)
    (read : Pf Γ (Link A.head p s J y) 0)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ q x, Pf Δ (Force.valid (A.head.map f) q) 512 →
        Pf Δ (edge (A.head.map f) q (f p)) (2^240) →
        Pf Δ (Force.valid (A.w.map f) x) 512 →
        Pf Δ (ready (A.w.map f) (f A.u) (f A.σ) (f A.y) (f j) x) 512 →
        Pf Δ (covers (A.w.map f) (f z) q x) (2^244) → Pf Δ .bot e) :
    Pf Γ .bot (max e MixedHistory.budget+36000) := by
  have h := atMember R vp ca cj hi
  refine pad (Protect.actual L (e:=max e MixedHistory.budget+30000) N R.E R.O R.A vv vp pv ca ok
    (pad h (by decide)) (pad read (by decide)) ?_) (by unfold MixedHistory.budget; omega)
  intro m Δ f k q x Y vq qp vx _ cx eq cv
  have u := R.map k
  have v' := carryValid k vv
  have p' := carryValid k vp
  have qv := chainJoin u.O v' p' vq qp (carryEdge k pv)
  have link := descendLink u.O p' vq qp (carryLink k read)
  have refl := ap (u.A.here.refl q (f J)) vq
  have good := replace u.A vq (pad refl (by decide)) (pad eq (by decide)) link
  refine readDecision (A:=A.map f) (e:=e) u (N.map k) (sameMap k same) v' vq (pad qv (by decide))
    (carryCheck k ca) (carryPrefix k ok) (carry k hi) (carryCheck k cj)
    cx (pad good (by decide)) ?_
  intro l Ξ g j rd
  have cv' := carry j cv
  rw [coversMap] at cv'
  have q' := carryValid j vq
  have qp' := carryEdge j qp
  have x' := carryValid j vx
  exact go (comp k j) (g q) (g x) q' qp' x' rd cv'

theorem Protect.densePast (L : Protect Γ A i v s z) (R : Rules Γ A.head)
    (N : Names Γ A X U B T) (same : Pf Γ (Same.allChecks A.head) (2^246+31))
    (vv : Pf Γ (Force.valid A.head v) 512) (ca : Pf Γ (checkAt a i) 24)
    (hist : Pf Γ (History A.head v a X s) (2^247))
    (ok : Pf Γ (GoodAt A.head v a s U B T t) (2^247)) :
    DensePast Γ A.head A.w A.u A.σ A.y i z v := by
  intro m d Δ f k p j hi vp pv go
  let price := max d MixedHistory.budget
  have h := refineHistory (R.O.map k) (carryValid k vv) vp
    (pad pv (by decide)) (carryHistory k hist)
  refine pad (HeadForcing.withCheck (Q:=.bot) (d:=price+37000) (R.checks.map k) j
    (of_decide_eq_true rfl) ?_) (by unfold price moveBudget MixedHistory.budget; omega)
  intro l Ξ g r J cj
  have kr := comp k r
  have V := R.map kr
  have a' := carryCheck kr ca
  have v' := carryValid kr vv
  have p' := carryValid r vp
  have hj := carry r hi
  have idx := atMember V p' a' (pad cj (by decide)) hj
  have h' := carryHistory r h
  refine pad (obtainValue (e:=price+36500) V p' idx h' ?_)
    (by unfold price MixedHistory.budget; omega)
  intro o Θ α s' q y vq qp _ read
  have total := comp kr s'
  have later := comp r s'
  have wv := carryValid s' v'
  have wp := carryValid s' p'
  have ep := carryEdge later pv
  have qv := chainJoin (R.O.map total) wv wp vq qp ep
  let P := edge (A.head.map (α ∘ g ∘ f)) q (α (g (f v)))
  have add := Force.addContext Θ P
  have all := comp total add
  refine pad (Greatest.Permutation.cite (Q:=.bot) (e:=price+36400) qv
    (of_decide_eq_true rfl) (of_decide_eq_true rfl) ?_) (by unfold price MixedHistory.budget; omega)
  have vq' := carryValid add vq
  have hi' := carry (comp later add) hi
  have cj' := carryCheck (comp s' add) cj
  have read' := carryLink add read
  refine pad (coveredValue (e:=max d (2^244)+16) (L.map all) (R.map all) (N.map all)
    (sameMap all same) (carryValid all vv) vq' (get List.mem_cons_self)
    (carryCheck all ca) (carryPrefix all ok) hi'
    (pad cj' (by decide)) read' ?_)
    (by unfold price MixedHistory.budget; omega)
  intro b Λ c w r' x vr rq vx ready' cv
  have tail := comp (comp later add) w
  have p'' := carryValid tail vp
  have q'' := carryValid (comp add w) vq
  have qp' := carryEdge (comp add w) qp
  have rp := chainJoin (R.O.map (comp all w)) p'' q'' vr rq qp'
  let Q := edge (A.head.map (c ∘ α ∘ g ∘ f)) r' (c (α (g p)))
  let S := covers (A.w.map (c ∘ α ∘ g ∘ f)) (c (α (g (f z)))) r' x
  have h₁ := comp (Force.addContext Λ Q) (Force.addContext _ S)
  have va := carryValid h₁ vr
  have vs := carryValid h₁ vx
  have out := go (comp tail h₁) r' x va (get (.tail _ List.mem_cons_self))
    vs (Order.extra S (Order.extra Q ready')) (get List.mem_cons_self)
  have h₂ := Greatest.Permutation.cite (Q:=.bot) (Order.extra Q cv)
    ((coversSize ..).trans (by decide)) (of_decide_eq_true rfl) out
  exact pad (Greatest.Permutation.cite (Q:=.bot) rp
    (of_decide_eq_true rfl) (of_decide_eq_true rfl) h₂) (by omega)

theorem rules (paid : Receipt Γ) (O : Force.Preorder Γ w) (D : Foundation.Data Γ w) :
    Rules Γ w :=
  ⟨D,O,paid.basis.ords.ground.equality,paid.basis.pair,paid.zero,paid.basis.unique,paid.checks⟩

theorem equality (scope : Force.extend α (expanded (target (site Ω))) Γ)
    (r : Rules Γ ⟨C,R,α 16⟩) :
    Pf Γ (Same.allChecks ⟨C,R,α 16⟩) (2^246+31) := by
  let Ξ := full (Joint.augment (baseList (site Ω)))
  let Λ := Prepared.Bearing.HeadSite.Five.initial (site Ω)
  have k := Select.localExtension (target (site Ω)) Prepared.Bearing.HeadSite.R
  have i := comp (comp k (Prepared.Bearing.HeadSite.localExtension _)) scope
  have cs := (Operation.checks Ξ).map i
  have c := (Order.Compose.Joint.Ordinals.headClosed (setupTheory Λ)).map scope
  have paid : closedAtInput Same.ax ∈ setupTheory Λ :=
    setupKept (collectionKept List.mem_cons_self)
  have u : Decide.Numericity.CheckRules Γ ⟨C,R,α 16⟩ :=
    ⟨r.E,r.A,cs.live,cs.total,Decide.realise _ r.E r.pair r.zero r.uniq,cs.unique⟩
  exact Same.run u ((setupGround Λ).map i) (c _ paid)

/-- Ground coverage suffices for both uses of the bound. -/
theorem Mixing.history (k : Mixing Ω) : HistoryClosure Ω := by
  intro n Γ α θ H u β M t y σ C R κ p X D U B T h names i a s v hi ca vv vp hist ok e go
  refine k h names i a s v hi ca vv vp hist ok ?_
  intro m Δ f j z vz cz zt bound
  have r := h.map j
  have R' := rules r.paid r.order r.data
  have v' := carryValid (w:=⟨C,R,α 16⟩) j vv
  have c' := carryCheck j ca
  have ok' := carryPrefix j ok
  have low := Protect.asLower bound (names.map j) r.paid r.order r.data
    (Union.preorderAt r.scope) v' c' ok' vz cz zt
  exact go j z low (Protect.densePast bound R' (names.map j)
    (equality (Ω:=Ω) (C:=f C) (R:=f R) r.scope R') v' c' (carryHistory j hist) ok')

end MixedHistory

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Power.Recode.Common
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSitePowerShortDense
