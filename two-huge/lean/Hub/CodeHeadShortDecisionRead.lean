import Hub.CodeInitialListingGraphRows
import Hub.CodeSitePowerShortRecords
import Hub.CodeHeadBoundsSubset
import Hub.CodeInitialExclusionPick
import Hub.CodeSitePowerCommonRead
import Hub.ForcingJointGuardedRowRank
import Hub.CodeSitePowerCommonRows
import Hub.CodeHeadSpace
import Hub.CodeSiteRankPairReverse

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeHeadShortDecisionRead
section


/-! # Decoding a ground decision at the actual condition

The pair exposing entry R x y need not have been made by insertion.
Injectivity identifies both coordinates, so activation and the forced
entry are recovered at y itself. -/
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

open Greatest.Permutation (pairInj changeTwo openAt openPair)

private theorem change (E : Order.EqEnv Γ) (pr : Pf Γ (op u v r) 24)
    (other : Pf Γ (op x y r) 24) (h : Pf Γ (decision W Y S u v) 24) :
    Pf Γ (decision W Y S x y) 13000 := by
  obtain ⟨first,last⟩ := pairInj E pr other
  let σ : Fin 4 → Fin n := Fin.cases W.carrier (three W.order Y S)
  let P := decision (n:=6) ⟨2,3,2⟩ 4 5 0 1
  have hit : Pf Γ (rename (Fin.cases u (Fin.cases v σ)) P) 24 := by
    unfold P
    rw [decisionMap]
    exact h
  have a := changeTwo E P ((decisionSize ..).trans (by decide)) σ first last hit
  unfold P at a
  rw [decisionMap] at a
  exact pad a (by decide)

private theorem readDecision (t : Table Γ W Y S I F B R) (E : Order.EqEnv Γ)
    (hi : Pf Γ (entry R x y) d) : Pf Γ (decision W Y S x y) (max d 13000+300) := by
  let A := andF (op x.succ y.succ 0) (.mem 0 R.succ)
  refine pad (openAt (Q:=decision W Y S x y) (A:=A) (e:=13100)
    hi (of_decide_eq_true rfl) ((decisionSize ..).trans (by decide)) ?_) (by omega)
  intro Δ k obs
  rw [decisionMap]
  have pair := Hit.mk obs (of_decide_eq_true rfl)
  unfold A at pair
  have val := (((t.map k).row 0).left.ap pair.right.pf).right
  have sz := val.size
  unfold selects at val sz
  rw [depth_ex,depth_ex] at sz
  refine pad (openPair (e:=13000) val.pf (by omega)
    ((decisionSize ..).trans (by decide)) ?_) (by omega)
  intro Ξ i cell
  rw [decisionMap]
  have row := Hit.mk cell (by omega)
  have p : Pf Ξ (op x.succ.succ.succ y.succ.succ.succ 2) 24 := carry i pair.left.pf
  exact change (E.map (comp k i)) row.left.pf p row.right.pf

theorem Table.read (t : Table Γ W Y S I F B R) (E : Order.EqEnv Γ)
    (hi : Pf Γ (entry R x y) d)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ j b, Pf Δ (checkAt j (f x)) 512 → Pf Δ (Atoms.EqLogic.active (W.map f) (f y) b (f Y)) 512 →
        Pf Δ (Link (W.map f) (f y) (f S) j b) 512 → Pf Δ .bot e) :
    Pf Γ .bot (max (max d 13000) e + 400) := by
  have resp := readDecision t E hi
  unfold decision at resp
  refine pad (openPair (Q:=.bot) (e:=e) resp ((fieldsSize ..).trans (by decide))
    (of_decide_eq_true rfl) ?_) (by omega)
  intro Δ i h
  have u := Hit.mk h ((fieldsSize ..).trans (by decide))
  unfold fields at u
  exact go i 1 0 (pad u.left.pf (by decide)) (pad u.right.left.pf (by decide))
    (pad u.right.right.pf (by decide))

end Q5Bounds.Frontend.SetProof.HeadForcing.Dependent.Transition.Short.Origin
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeHeadShortDecisionRead

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeHeadShortDecisionDense
section




/-! # Reading the actual child at a checked index

After the totality clause has supplied a value, membership in Y chooses
an active child at a further refinement. Persist the forced entry and
replace its last argument by that very child before recording it. -/
set_option pp.maxSteps 1200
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

attribute [local irreducible] Q5Bounds.Choice.SetForcing.Atomic.translate memAt

private theorem replaceValue (A : Foundation.Data Γ W) (vy : Pf Γ (Force.valid W y) 512)
    (same : Pf Γ (eqAt W y u b) 512) (value : Pf Γ (Link W y S j u) (2^241)) :
    Pf Γ (Link W y S j b) (2^246) := by
  have refl (x : Fin n) : Pf Γ (eqAt W y x x) (2^245) :=
    pad (ap (A.here.refl y x) vy) (by decide)
  have slot : EqualAt Γ W y (three S j u) (three S j b) (2^245) :=
    ⟨Fin.cases (refl S) (Fin.cases (refl j) (Fin.cases (pad same (by decide)) fun i => i.elim0)),
     Fin.cases (refl S) (Fin.cases (refl j)
       (Fin.cases (pad (A.symmetry vy same) (by decide)) fun i => i.elim0))⟩
  have sm : depth (entry (0:Fin 3) 1 2) ≤ 140 := by decide +kernel
  exact pad (ap (slot.transfer A vy (by decide) sm) value) (by decide +kernel)

theorem activeValue (C : Rules Γ W) (vz : Pf Γ (Force.valid W z) 512)
    (hi : Pf Γ (memAt W z j J) (2^245))
    (law : Pf Γ (History W z J Y S) d)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ y b, Pf Δ (Force.valid (W.map f) y) 512 → Pf Δ (edge (W.map f) y (f z)) (2^241) →
       Pf Δ (Atoms.EqLogic.active (W.map f) y b (f Y)) 512 →
       Pf Δ (Link (W.map f) y (f S) (f j) b) (2^246) → Pf Δ .bot e) :
    Pf Γ .bot (max (max d (2^246)) e + 360) := by
  refine pad (obtainValue (e:=max (2^245) e + 160) C vz hi law ?_) (by omega)
  intro m Δ f i q u vq qz mem link
  have qq : Pf Δ (edge (W.map f) q q) (2^239) :=
    pad (ap ((C.O.map i).refl q) vq) (by decide)
  refine Foundation.witness (q:=q) (k:=e) (e:=2^239) mem (pad vq (by decide)) qq ?_
  intro l Ξ g k y b vy yq act eq
  have ik := comp i k
  have prior := carryValid k vq
  have step := carryEdge k qz
  have old := carryLink k link
  have yz := chainJoin (C.O.map ik) (carryValid ik vz) prior vy yq step
  have atY := belowLink (C.O.map ik) prior vy (pad yq (by decide)) old
  have fromY := replaceValue (C.A.map ik) vy eq (pad atY (by decide))
  exact go ik y b vy (pad yz (by decide)) act fromY

/-! The separated ground relation is dense in the whole cone. -/
open Greatest.Permutation (cite)

private theorem publish (t : Table Γ W Y S I F B R) (C : Rules Γ W)
    (cone : Cone Γ W v F) (vv : Pf Γ (Force.valid W v) 512)
    (hz : Pf Γ (.mem z F) 512) (ix : Pf Γ (.mem x I) 24) (ck : Pf Γ (checkAt j x) 512)
    (vy : Pf Γ (Force.valid W y) 512) (yz : Pf Γ (edge W y z) (2^241))
    (act : Pf Γ (Atoms.EqLogic.active W y b Y) 512) (link : Pf Γ (Link W y S j b) (2^246))
    (go : ∀ {Δ : List (HF.Formula n)}, Force.extend id Γ Δ →
      Pf Δ (.mem y F) 512 → Pf Δ (entry R x y) 512 → Pf Δ .bot e) :
    Pf Γ .bot (max (2^247) e + 6) := by
  let P := HF.Formula.mem y F
  let Q := entry R x y
  have i := Force.addContext Γ P
  have k := Force.addContext (P :: Γ) Q
  have fy := cone.extend C.O vv hz vy yz
  have row := (t.map i).put (carryPair i C.pair) (Order.extra P ix)
    (get List.mem_cons_self) (Order.extra P ck) (Order.extra P act) (Order.extra P link)
  have ans := go (comp i k) (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
  exact pad (cite fy (of_decide_eq_true rfl) (of_decide_eq_true rfl)
    (cite row (of_decide_eq_true rfl) (of_decide_eq_true rfl) ans)) (by omega)

private theorem atCheck (t : Table Γ W Y S I F B R) (C : Rules Γ W)
    (cone : Cone Γ W v F) (vv : Pf Γ (Force.valid W v) 512)
    (ci : Pf Γ (checkAt J I) 512) (hist : Pf Γ (History W v J Y S) (2^248+2^247+10214))
    (ix : Pf Γ (.mem x I) 24) (hz : Pf Γ (.mem z F) 512)
    (vz : Pf Γ (Force.valid W z) 512) (ck : Pf Γ (checkAt j x) 512)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ y, Pf Δ (.mem y (f F)) 512 → Pf Δ (entry (f R) (f x) y) 512 →
        Pf Δ (edge (W.map f) y (f z)) (2^245) → Pf Δ .bot e) :
    Pf Γ .bot (max (2^249) e + 500) := by
  have index := Decide.Graph.realiseAt W z C.E C.pair C.zero C.uniq ci (pad ix (by decide)) ck
  have mem := Decide.childMember C.A vz index
  have hs := refineHistory C.O vv vz (pad (cone.below hz) (by decide)) hist
  refine pad (activeValue (e:=max (2^247) e+6) C vz
    (pad mem (by unfold Force.T; decide)) hs ?_) (by omega)
  intro m Δ f i y b vy yz act link
  refine publish (t.map i) (C.map i) (cone.map i) (carryValid i vv)
    (carry i hz) (carry i ix) (carryCheck i ck) vy yz act link ?_
  intro Ξ k fy got
  have step := carryEdge k yz
  exact go (comp i k) y fy got (pad step (by decide))

theorem Table.dense (t : Table Γ W Y S I F B R) (C : Rules Γ W)
    (cone : Cone Γ W v F) (vv : Pf Γ (Force.valid W v) 512)
    (ci : Pf Γ (checkAt J I) 512) (hist : Pf Γ (History W v J Y S) (2^248+2^247+10214)) :
    Projected.Dense Γ W I F R := by
  intro m Δ f i x z ix hz e go
  refine pad (withCheck (d:=max (2^249) e+1200) (Q:=.bot) (C.checks.map i) x
    (of_decide_eq_true rfl) ?_) (by omega)
  intro l Ξ g k c ck
  let P := Force.valid (W.map (g ∘ f)) (g z)
  have ext := Force.addContext Ξ P
  have all := comp (comp i k) ext
  have vz := (cone.map (comp i k)).valid (carry k hz)
  have ans : Pf (P :: Ξ) .bot (max (2^249) e+500) := by
    refine atCheck (t.map all) (C.map all) (cone.map all) (carryValid all vv)
      (carryCheck all ci) (carryHistory all hist) (carry (comp k ext) ix)
      (carry (comp k ext) hz) (get List.mem_cons_self) (pad (Order.extra P ck) (by decide)) ?_
    intro o Ω α s y fy r yz
    exact go (comp (comp k ext) s) y fy r yz
  exact pad (ans.inlineProof vz) (by omega)

theorem withRows (ready : Ready Γ rules) (paid : rule ∈ rules) (C : Rules Γ W)
    (un : Atoms.Equation.Unions Γ) (pwr : Order.closed n Hierarchy.FirstHead.powerLaw ∈ Γ)
    (cone : Cone Γ W v F) (vv : Pf Γ (Force.valid W v) 512)
    (ci : Pf Γ (checkAt J I) 512) (hist : Pf Γ (History W v J Y S) (2^248+2^247+10214))
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ B R, Table Δ (W.map f) (f Y) (f S) (f I) (f F) B R →
        Projected.Dense Δ (W.map f) (f I) (f F) R → Pf Δ .bot d) :
    Pf Γ .bot (max 10 d+240) := by
  refine withTable ready paid C un pwr Y S I F ?_
  intro m Δ f i B R t
  exact go i B R t (t.dense (C.map i) (cone.map i) (carryValid i vv)
    (carryCheck i ci) (carryHistory i hist))
end Q5Bounds.Frontend.SetProof.HeadForcing.Dependent.Transition.Short.Origin
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeHeadShortDecisionDense

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeInitialHistoryDecision
section





/-! # Deciding all rows of one short sequence

The mixed lower bound for the *whole* sequence is obtained by
calling the same closure rule as at each earlier step. Its permitted
indices run up to κ, strictly above the prescribed length. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion.PathName.Enumeration
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open GraphKit (depth)
open GraphKit.Orders (cutF)
open Force (Site Pf K get ap pad comp carry carryValid carryEdge checkAt edge)
open GroundRules (Ready Rule)
open HeadForcing.Dependent (History Link Run)
open HeadForcing.Dependent.Transition
open Q5Bounds.Theory (ordinalFormula)
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {w v : Site n} {α : Fin 7 → Fin n}
  {p t η r x C B T C' B' r' x' q h z i j k a b c I J Y U A X F R κ l s y : Fin n}

def General (Γ : List (HF.Formula n)) (w v : Site n) (κ : Fin n) : Prop :=
  ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ z p X F B T t, Pf Δ (Force.valid (v.map f) z) 512 →
    Pf Δ (Force.valid (w.map f) p) 512 → Pf Δ (cutF z (f κ) p) 512 →
    Short.Cone Δ (v.map f) z F → Pf Δ (checkAt X F) 512 → Pf Δ (checkAt t z) 512 →
    Short.Read Δ (w.map f) (v.map f) F (f κ) B →
    Short.Write Δ (w.map f) (v.map f) F (f κ) B →
    Short.Mix Δ (w.map f) p (f κ) X F B T t (f κ) (2^249)

def Covers (Γ : List (HF.Formula n)) (v : Site n) (z k o : Fin n) : Prop :=
  ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ r, Pf Δ (Force.valid (v.map f) r) 512 → Pf Δ (edge (v.map f) r (f z)) 512 →
    Pf Δ (edge (v.map f) r (f k)) 512 → Pf Δ (edge (v.map f) r (f o)) (2^245)

def Marks (Γ : List (HF.Formula n)) (w v : Site n) (z h₀ a Y U : Fin n) : Prop :=
  ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ j h, Pf Δ (.mem j (f a)) 24 → Pf Δ (Force.valid (w.map f) h) 512 →
      Pf Δ (edge (w.map f) h (f h₀)) (2^245) → ∀ {d : Nat},
    (∀ {l} {Ξ : List (HF.Formula l)} {g : Fin m → Fin l}, Force.extend g Δ Ξ →
      ∀ k o J b, Pf Ξ (Force.valid (w.map (g ∘ f)) k) 512 →
        Pf Ξ (edge (w.map (g ∘ f)) k (g h)) (2^245) →
        Pf Ξ (Force.valid (v.map (g ∘ f)) o) 512 →
        Pf Ξ (checkAt J (g j)) 512 →
        Pf Ξ (Atoms.EqLogic.active (v.map (g ∘ f)) o b (g (f Y))) 512 →
        Pf Ξ (Link (v.map (g ∘ f)) o (g (f U)) J b) 512 →
        Covers Ξ (v.map (g ∘ f)) (g (f z)) k o → Pf Ξ .bot d) →
      Pf Δ .bot (max d (2^249)+2^245)

def TakeMarks (Γ : List (HF.Formula n)) (w v : Site n) (κ t₀ a Y U : Fin n) : Prop :=
  ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ z h₀, Pf Δ (Force.valid (v.map f) z) 512 → Pf Δ (edge (v.map f) z (f t₀)) (2^245) →
      Pf Δ (Force.valid (w.map f) h₀) 512 → Pf Δ (cutF z (f κ) h₀) 512 →
      Marks Δ (w.map f) (v.map f) z h₀ (f a) (f Y) (f U) → Pf Δ .bot (2^249+2^248)

def Decision (Γ : List (HF.Formula n)) (w v : Site n) (κ q η : Fin n) : Prop :=
  ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ t₀ a i Y U, Pf Δ (Force.valid (v.map f) t₀) 512 →
      Pf Δ (edge (v.map f) t₀ (f q)) 512 → Pf Δ (.mem a (f η)) 0 → Pf Δ (checkAt i a) 0 →
      Pf Δ (History (v.map f) (f q) i Y U) (2^248+2^247+10214) →
      TakeMarks Δ (w.map f) (v.map f) (f κ) t₀ a Y U →
      Pf Δ .bot (2^250+2^246+2^245)

theorem General.map (u : General Γ w v κ) (i : Force.extend f Γ Δ) :
    General Δ (w.map f) (v.map f) (f κ) :=
  fun j => u (comp i j)
theorem Covers.map (u : Covers Γ v z k a) (i : Force.extend f Γ Δ) :
    Covers Δ (v.map f) (f z) (f k) (f a) :=
  fun j => u (comp i j)
theorem Marks.map (u : Marks Γ w v z h a Y U) (i : Force.extend f Γ Δ) :
    Marks Δ (w.map f) (v.map f) (f z) (f h) (f a) (f Y) (f U) :=
  fun j => u (comp i j)
theorem TakeMarks.map (u : TakeMarks Γ w v κ t a Y U) (i : Force.extend f Γ Δ) :
    TakeMarks Δ (w.map f) (v.map f) (f κ) (f t) (f a) (f Y) (f U) :=
  fun j => u (comp i j)

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion.PathName.Enumeration
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeInitialHistoryDecision

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSitePowerRunBase
section


/-! # Passing to refinements when proving a step or a graph entry

Both tests are negative formulas with a persistent antecedent. Consequently
a positive instance at any stronger condition refutes the challenge. -/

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

namespace RunProof

variable {P : HF.Formula k} {ρ : Fin k → Fin n}

def Challenge (Γ : List (HF.Formula n)) (w : Site n) (p : Fin n)
    (ρ : Fin k → Fin n) (P : HF.Formula k) (d : Nat) : Prop :=
  ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ q, Pf Δ (Force.valid (w.map f) q) 512 → Pf Δ (edge (w.map f) q (f p)) (2^243) →
      Pf Δ (tr q (f w.carrier) (f w.order) (f ∘ ρ) P) d →
      Pf Δ .bot (max d (2^244) + 2000)

theorem rejectChallenge (o : Force.Preorder Γ w) (g : Guarded P)
    (sz : depth (P.imp .bot) ≤ 140) (vp : Pf Γ (Force.valid w p) 512)
    (h : Pf Γ (tr p w.carrier w.order ρ P) 0) (d : Nat) :
    Challenge Γ w p ρ (P.imp .bot) d := by
  intro m Δ f b q vq qp yes
  have sp : depth P ≤ 140 := by rw [depth] at sz; omega
  have low : Pf Δ (tr q (f w.carrier) (f w.order) (f ∘ ρ) P) (2^244) := by
    have ins := Force.addContext Δ (edge (w.map f) q (f p))
    have l := descend ((o.map b).map ins) g sp (carryValid ins (carryValid b vp))
      (carryValid ins vq) (get List.mem_cons_self) (carryAt ins (carryAt b h))
    exact pad (l.inlineProof qp) (by omega)
  exact pad (applyAt sz yes vq (ap ((o.map b).refl q) vq) low) (by omega)

theorem stepSlots (f : Fin n → Fin m) :
    f ∘ Fin.cases y (prefixArgs i s U B T D) =
      Fin.cases (f y) (prefixArgs (f i) (f s) (f U) (f B) (f T) (f D)) := by
  rw [← prefixMap]
  exact funext (Fin.cases rfl (fun _ => rfl))

theorem carryStep (b : Force.extend f Γ Δ) (h : Pf Γ (StepAt w p i s y U B T D) d) :
    Pf Δ (StepAt (w.map f) (f p) (f i) (f s) (f y) (f U) (f B) (f T) (f D)) d := by
  have a := carryAt (a:=validStep) b h
  rw [stepSlots] at a
  exact a

def RejectStep (Γ : List (HF.Formula n)) (w : Site n) (p i s y U B T D : Fin n)
    (d : Nat) : Prop :=
  ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ q, Pf Δ (Force.valid (w.map f) q) 512 → Pf Δ (edge (w.map f) q (f p)) (2^243) →
      Pf Δ (StepAt (w.map f) q (f i) (f s) (f y) (f U) (f B) (f T) (f D)) d →
      Pf Δ .bot (max d (2^244) + 2000)

theorem proveStep (o : Force.Preorder Γ w) (d : Nat)
    (h : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ q, Pf Δ (Force.valid (w.map f) q) 512 → Pf Δ (edge (w.map f) q (f p)) 0 →
        RejectStep Δ (w.map f) q (f i) (f s) (f y) (f U) (f B) (f T) (f D) d →
        Pf Δ .bot e) : Pf Γ (StepAt w p i s y U B T D) (e+10) := by
  unfold StepAt validStep HeadForcing.Dependent.Transition.next andF
  apply introAt _ (by decide +kernel)
  intro l Ξ g a q vq qp bad
  rw [stepSlots] at bad
  have v : Pf Ξ (Force.valid (w.map g) q) 512 := pad vq (by decide)
  refine h a q v qp ?_
  intro j Θ k b r vr rq yes
  refine rejectChallenge (ρ:=Fin.cases (g y) (prefixArgs (g i) (g s) (g U) (g B) (g T) (g D)))
    (o.map a) .arrow (by decide +kernel) v bad d b r vr rq ?_
  rw [stepSlots]
  exact yes

end RunProof
end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Power.Recode.Common
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSitePowerRunBase

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSitePowerRunGood
section




/-! # Comparing entries and changing the history of a step

Use checked names to reduce the ordinal calculation to the ground theory.
Forced equality transports the premises and the resulting step. -/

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

namespace RunProof
open private lower from Hub.CodeSiteBuildRows

theorem checkedMember (C : Rules Γ w) (vp : Pf Γ (Force.valid w p) 512)
    (ci : Pf Γ (checkAt I i) 512) (cj : Pf Γ (checkAt J j) 512)
    (ji : Pf Γ (.mem j i) 512) : Pf Γ (memAt w p J I) (2^245) := by
  have z := Decide.Graph.realiseAt w p C.E C.pair C.zero C.uniq ci ji cj
  exact pad (Decide.childMember C.A vp z) (by decide)

theorem smaller (C : Rules Γ w) (vp : Pf Γ (Force.valid w p) 512)
    (ord : Pf Γ (ordinalFormula i) 128)
    (ci : Pf Γ (checkAt I i) 512) (cj : Pf Γ (checkAt J j) 512)
    (ji : Pf Γ (.mem j i) 24) (xj : Pf Γ (memAt w p x J) (2^245)) :
    Pf Γ (memAt w p x I) (2^245+3000) := by
  unfold memAt
  refine pad (Decide.regular (d:=2^245+2800) (σ:=two x I) C.A vp
    (.mem 0 1) (by decide) ?_) (by decide)
  intro m Δ f a q vq qp no
  rw [SetArithmetic.two_map] at no
  have low := lower (C.A.map a) (carryValid a vp) vq qp (carryMem a xj)
  refine pad (HeadForcing.Normal.readMember (e:=2^245+2500) (C.E.map a) (C.O.map a)
    vq (carryCheck a cj) low ?_) (by decide)
  intro l Ξ g b r k K vr rq kj ck eq
  have z := comp a b
  have w' := C.map z
  have o := carry z ord
  rw [Order.Compose.renOrd] at o
  have ki := Order.Compose.trans o (carry z ji) kj
  have u := checkedMember w' vr (carryCheck z ci) (pad ck (by decide)) (pad ki (by decide))
  have m := Decide.transport w'.A vr (w'.A.symmetry vr eq)
    (ap (w'.A.here.refl _ _) vr) u
  have n := Decide.carryNotMem (w:=w.map f) (p:=q) (x:=f x) (y:=f I) b no
  exact pad (Decide.denyMem vr rq n m) (by decide)

section
attribute [local irreducible] Q5Bounds.Choice.SetForcing.Atomic.translate

theorem readAtCheck (A : Foundation.Data Γ w) (vp : Pf Γ (Force.valid w p) 512)
    (same : Pf Γ (eqAt w p j J) 512)
    (l : Pf Γ (Link w p s j y) d) :
    Pf Γ (Link w p s J y) (max d (2^246)+1) := by
  have self (x : Fin n) : Pf Γ (eqAt w p x x) (2^245) :=
    pad (ap (A.here.refl p x) vp) (by decide)
  have eq : EqualAt Γ w p (three s j y) (three s J y) (2^245) :=
    ⟨Fin.cases (self s) (Fin.cases (pad same (by decide)) (fun _ => self y)),
     Fin.cases (self s) (Fin.cases (pad (A.symmetry vp same) (by decide)) (fun _ => self y))⟩
  have sz : depth (entry (0:Fin 3) 1 2) ≤ 140 := by decide +kernel
  exact pad (ap (eq.transfer A vp (by decide) sz) l) (by omega)

theorem stepFromCheck (A : Foundation.Data Γ w) (vp : Pf Γ (Force.valid w p) 512)
    (same : Pf Γ (eqAt w p j J) 512) (l : Pf Γ (StepAt w p J s y U B T D) d) :
    Pf Γ (StepAt w p j s y U B T D) (max d (2^246)+1) := by
  have self (x : Fin n) : Pf Γ (eqAt w p x x) (2^245) :=
    pad (ap (A.here.refl p x) vp) (by decide)
  have eq : EqualAt Γ w p (prefixArgs j s U B T D) (prefixArgs J s U B T D) (2^245) :=
    ⟨Fin.cases (pad same (by decide)) (fun k => self (prefixArgs j s U B T D k.succ)),
     Fin.cases (pad (A.symmetry vp same) (by decide)) (fun k => self (prefixArgs j s U B T D k.succ))⟩
  have sz : depth validStep ≤ 140 := by decide +kernel
  exact pad (ap ((eq.flip.fresh A vp y (by decide)).transfer A vp (by decide) sz) l) (by omega)

theorem stepValue (A : Foundation.Data Γ w) (vp : Pf Γ (Force.valid w p) 512)
    (same : Pf Γ (eqAt w p x y) (2^246)) (l : Pf Γ (StepAt w p i s x U B T D) d) :
    Pf Γ (StepAt w p i s y U B T D) (max d (2^246+10000)+1) := by
  have self (a : Fin n) : Pf Γ (eqAt w p a a) (2^246+4) :=
    pad (ap (A.here.refl p a) vp) (by decide)
  have rev := HeadForcing.Dependent.Transition.Short.Inject.flipEq A vp same
  have eq : EqualAt Γ w p (Fin.cases x (prefixArgs i s U B T D))
      (Fin.cases y (prefixArgs i s U B T D)) (2^246+4) :=
    ⟨Fin.cases (pad same (by decide)) (fun j => self (prefixArgs i s U B T D j)),
     Fin.cases rev (fun j => self (prefixArgs i s U B T D j))⟩
  have sz : depth validStep ≤ 140 := by decide +kernel
  exact pad (ap (eq.transfer A vp (by decide) sz) l) (by omega)
end

/-! # Moving a step to a history with the same earlier entries

Only the last clause of a step refers to the history. For that clause
we need an entry of the new history to imply the corresponding entry of
the old history. This implication is needed only below the step index. -/
open HeadForcing.Dependent (openBoth)
open HeadForcing.Dependent.Transition.Short (Earlier)
open Order.Compose.Joint.GuardRow (cutHere)

abbrev level := 2^246+2^243

def Includes (Γ : List (HF.Formula n)) (w : Site n) (p i a s : Fin n) : Prop :=
  ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ q j z, Pf Δ (Force.valid (w.map f) q) 512 →
      Pf Δ (edge (w.map f) q (f p)) 0 →
      Pf Δ (memAt (w.map f) q j (f i)) (2^245) →
      Pf Δ (Link (w.map f) q (f a) j z) 0 →
      Pf Δ (Link (w.map f) q (f s) j z) level

private theorem useIncludes (incl : Includes Γ w p i a s)
    (vq : Pf Γ (Force.valid w q) 512)
    (qp : Pf Γ (edge w q p) d) (m : Pf Γ (memAt w q j i) (2^245))
    (hit : Pf Γ (Link w q a j z) 0) :
    Pf Γ (Link w q s j z) (max d level + 3) := by
  have sm : depth (Link w q s j z) ≤ 430 :=
    (Source.Forcing.Realize.Critical.forceDepth (entry (0:Fin 3) 1 2)
      q w.carrier w.order (three s j z)).trans (by decide +kernel)
  have b := Force.addContext Γ (edge w q p)
  exact cutHere qp (of_decide_eq_true rfl) sm
    (incl b q j z (carryValid b vq) (get List.mem_cons_self) (carryMem b m) (carryLink b hit))

def past : HF.Formula 7 :=
  .all (.imp (.mem 0 2) (.all (.imp (entry 4 1 0) (entry 6 2 0))))

private theorem transferPast (incl : Includes Γ w p i a s)
    (o : Force.Preorder Γ w)
    (vp : Pf Γ (Force.valid w p) 512) (vq : Pf Γ (Force.valid w q) 512)
    (qp : Pf Γ (edge w q p) (2^241))
    (yes : Pf Γ (tr q w.carrier w.order (Fin.cases y (prefixArgs i s U B T D)) past) 0) :
    Earlier Γ w q i a B y (level+50) := by
  intro l Ξ g b r j z vr rq mem hit
  have hq := carryValid b vq
  have rp := chainJoin (o.map b) (carryValid b vp) hq vr rq (carryEdge b qp)
  have old : Includes Ξ (w.map g) (g p) (g i) (g a) (g s) :=
    fun k => incl (comp b k)
  have src := useIncludes old vr rp mem hit
  have u := carryAt b yes
  rw [stepSlots] at u
  unfold past at u
  have gmem := everyAt (by decide +kernel) u j
  let ρ : Fin 8 → Fin l := Fin.cases j (Fin.cases (g y) (prefixArgs (g i) (g s) (g U) (g B) (g T) (g D)))
  have m : Pf Ξ (tr r (g w.carrier) (g w.order) ρ (.mem 0 2)) (2^245) := mem
  have t := everyAt (by decide +kernel) (applyAt (by decide +kernel) gmem vr rq m) z
  have row : Pf Ξ (tr r (g w.carrier) (g w.order) (Fin.cases z ρ) (entry 4 1 0)) (level+3) := by
    erw [linkSlots (w:=w.map g)]
    exact src
  have ans := applyAt (by decide +kernel) t vr (ap ((o.map b).refl r) vr) row
  erw [linkSlots (w:=w.map g)] at ans
  exact pad ans (by decide)

section
attribute [local irreducible] Q5Bounds.Choice.SetForcing.Atomic.translate
theorem transferStep (incl : Includes Γ w p i a s) (C : Rules Γ w)
    (vp : Pf Γ (Force.valid w p) 512) (yes : Pf Γ (StepAt w p i s y U B T D) d) :
    Pf Γ (StepAt w p i a y U B T D) (max d level + 10000) := by
  refine pad (proveStep (e:=max d level + 9900) C.O (level+5000) ?_) (by omega)
  intro l Ξ g b t vt tp no
  have sz : depth validStep ≤ 140 := by decide +kernel
  have low := descend (a:=validStep) (C.O.map b) .arrow sz (carryValid b vp) vt
    (pad tp (by decide)) (carryStep b yes)
  have law := pad low (show _ ≤ max d (2^239)+1500 by omega)
  unfold validStep HeadForcing.Dependent.Transition.next at law
  refine pad (HeadForcing.Normal.takeMember (e:=level+9700) (j:=0) (u:=3)
    (C.A.map b) (C.O.map b) vt (by decide +kernel) law ?_) (by unfold level; omega)
  intro m Δ f k q vq qt active body
  have bk := comp b k
  have hq := pad vq (by decide : 0 ≤ 512)
  refine pad (openBoth (e:=level+9500) (C.O.map bk) hq .arrow
    (by decide +kernel) body ?_) (by unfold level; omega)
  intro m' Λ h t' r vr rq start tail
  have bkt := comp bk t'
  have hr := pad vr (by decide : 0 ≤ 512)
  refine pad (openBoth (e:=level+9200) (C.O.map bkt) hr .arrow
    (by decide +kernel) tail ?_) (by unfold level; omega)
  intro j Θ α e u vu ur meet old
  have te := comp t' e
  have ke := comp k te
  have all := comp b ke
  let F := α ∘ h ∘ f ∘ g
  have R := C.map all
  have hp := carryValid all vp
  have ht := carryValid ke vt
  have hq' := carry te hq
  have hr' := carry e hr
  have hu : Pf Θ (Force.valid (w.map F) u) 512 := pad vu (by decide)
  have uq := chainJoin R.O hq' hr' hu ur (carry e rq)
  have ut := chainJoin R.O ht hq' hu uq (carry te qt)
  have tp' := carryEdge ke tp
  have up := chainJoin R.O hp ht hu ut tp'
  have val := carryMem te active
  have mem := lower R.A hq' hu uq val
  erw [linkSlots (w:=w.map (h ∘ f ∘ g))] at start
  have first := carryLink e start
  have below := belowLink R.O hr' hu ur first
  erw [linkSlots (w:=w.map F)] at meet
  have inc : Includes Θ (w.map F) (F p) (F i) (F a) (F s) := fun z => incl (comp all z)
  change Pf Θ (tr u (F w.carrier) (F w.order)
    ((α ∘ h ∘ f) ∘ Fin.cases (g y) (prefixArgs (g i) (g s) (g U) (g B) (g T) (g D))) past) 0 at old
  rw [stepSlots] at old
  have past' : Earlier Θ (w.map F) u (F i) (F a) (F B) (F y) (level+50) :=
    transferPast (U:=F U) (T:=F T) (D:=F D) inc R.O hp hu (pad up (by decide)) old
  have yes' := HeadForcing.Dependent.Transition.Short.issue (d:=level+50) (i:=F i) (s:=F a) (y:=F y) (U:=F U) (B:=F B) (T:=F T)
    (t:=F D) R.A R.O hu (pad mem (by decide)) (pad below (by decide)) (pad meet (by decide)) past'
  exact pad (no ke u hu (pad ut (by decide)) (pad yes' (by decide))) (by decide)

end
/-! # Applying the induction hypothesis to arbitrary forced indices -/
theorem rowApply (vq : Pf Γ (Force.valid w q) 512) (qp : Pf Γ (edge w q p) (2^242))
    (yes : Pf Γ (RowAt w p i s U B T D) d)
    (read : Pf Γ (Link w q s i y) e) :
    Pf Γ (StepAt w q i s y U B T D) (max (max d e) (2^242)+10) := by
  unfold RowAt row at yes
  have h := everyAt (by decide +kernel) yes y
  have m : Pf Γ (tr q w.carrier w.order (Fin.cases y (prefixArgs i s U B T D))
      (entry 2 1 0)) e := by
    rw [linkSlots (w:=w)]; exact read
  exact pad (applyAt (by decide +kernel) h vq qp m) (by omega)

theorem rowIntro
    (h : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ q y, Pf Δ (Force.valid (w.map f) q) 512 → Pf Δ (edge (w.map f) q (f p)) 0 →
        Pf Δ (Link (w.map f) q (f s) (f i) y) 0 →
        Pf Δ (StepAt (w.map f) q (f i) (f s) y (f U) (f B) (f T) (f D)) d) :
    Pf Γ (RowAt w p i s U B T D) (d+14) := by
  unfold RowAt row
  apply introEvery (by decide +kernel)
  intro m Δ f b y
  rw [prefixMap]
  apply introAt _ (by decide +kernel)
  intro l Ξ g c q vq qp got
  rw [stepSlots] at got ⊢
  erw [linkSlots (w:=w.map (g ∘ f))] at got
  exact h (comp b c) q (g y) (pad vq (by decide)) qp got

theorem goodIntro
    (h : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ q j, Pf Δ (Force.valid (w.map f) q) 512 → Pf Δ (edge (w.map f) q (f p)) 0 →
        Pf Δ (memAt (w.map f) q j (f i)) 0 →
        Pf Δ (RowAt (w.map f) q j (f s) (f U) (f B) (f T) (f D)) d) :
    Pf Γ (GoodAt w p i s U B T D) (d+14) := by
  unfold GoodAt validPrefix HeadForcing.Dependent.Transition.good
  apply introEvery (by decide +kernel)
  intro m Δ f a j
  rw [prefixMap]
  apply introAt _ (by decide +kernel)
  intro l Ξ g b q vq qp mem
  let ρ : Fin 7 → Fin l := g ∘ Fin.cases j (prefixArgs (f i) (f s) (f U) (f B) (f T) (f D))
  let u : Fin 6 → Fin 7 := Fin.cases 0 (Fin.cases 2 (Fin.cases 3 (three 4 5 6)))
  change Pf Ξ (tr q (g (f w.carrier)) (g (f w.order)) ρ (rename u row)) d
  rw [reindex]
  have t : ρ ∘ u = prefixArgs (g j) (g (f s)) (g (f U)) (g (f B)) (g (f T)) (g (f D)) := by
    funext k
    exact Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl
      (Fin.cases rfl (fun i => i.elim0)))))) k
  rw [t]
  exact h (comp a b) q (g j) (pad vq (by decide)) qp mem

theorem Rows.good (rows : Rows Γ w p i s U B T D d) (C : Rules Γ w)
    (vp : Pf Γ (Force.valid w p) 512) (ci : Pf Γ (checkAt I i) 512) :
    Pf Γ (GoodAt w p I s U B T D) (max d (2^246)+4000) := by
  refine pad (goodIntro (d:=max d (2^246)+3500) ?_) (by omega)
  intro l Ξ g a q j vq qp mem
  refine pad (rowIntro (d:=max d (2^246)+3400) ?_) (by omega)
  intro m Δ f b r y vr rq read
  have ab := comp a b
  refine pad (proveStep (e:=max d (2^246)+3300) (C.O.map ab) (max d (2^246)+100) ?_) (by omega)
  intro l' Λ h c t vt tr no
  have bc := comp b c
  have abc := comp a bc
  have R := C.map abc
  have hq := carryValid bc vq
  have vr' := carryValid c vr
  have rq' := carryEdge c rq
  have tq := chainJoin R.O hq vr' vt tr rq'
  have m' := carryMem bc mem
  have hm := lower R.A hq vt tq m'
  refine pad (HeadForcing.Normal.readMember (e:=max d (2^246)+3000) R.E R.O vt
    (carryCheck abc ci) hm ?_) (by unfold Force.T; omega)
  intro j' Θ α e u z Z vu ut hz cz eq
  have all := comp abc e
  have S := C.map all
  have ce := comp c e
  have bce := comp bc e
  have ht := carryValid e vt
  have hr := carryValid ce vr
  have hq' := carryValid e hq
  have qp' := carryEdge bce qp
  have tr' := carryEdge e tr
  have val := carryLink ce read
  have uq := chainJoin S.O hq' ht vu ut (carry e tq)
  have up := chainJoin S.O (carryValid all vp) hq' vu uq qp'
  have ur := chainJoin S.O hr ht vu ut tr'
  have low := belowLink S.O hr vu (pad ur (by decide)) val
  have got := readAtCheck S.A vu eq low
  have row := rows all z Z hz cz
  have hit := rowApply vu (pad up (by decide)) row got
  have back := stepFromCheck S.A vu eq hit
  exact pad (no e u vu (pad ut (by decide)) (pad back (by omega))) (by omega)

end RunProof
end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Power.Recode.Common
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSitePowerRunGood

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSitePowerFullIndex
section




/-! The history, restriction, returned value, and accepted transition
all hold at one common refinement of the original condition. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.HeadForcing.Dependent
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename three)
open GraphKit (depth)
open Force (Pf K Site get pad ap carry comp edge carryEdge carryValid)
open GraphCollect.Assemble.Gap.Early.Index.DC.First
open Q5Bounds.Choice (seqFormula)
open Order.Compose.Joint.GuardRow (cutHere)
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {w : Site n} {f : Fin n → Fin m} {p : Fin n}

private theorem openTight {a b : HF.Formula 7} {σ : Fin 7 → Fin n}
    (O : Force.Preorder Γ w) (vp : Pf Γ (Force.valid w p) 512)
    (guard : Guarded a) (size : depth (andF a b) ≤ 140)
    (yes : Pf Γ (tr p w.carrier w.order σ (andF a b)) 0)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ q, Pf Δ (Force.valid (w.map f) q) 0 → Pf Δ (edge (w.map f) q (f p)) 0 →
      Pf Δ (tr q (f w.carrier) (f w.order) (f ∘ σ) a) (2^240) →
      Pf Δ (tr q (f w.carrier) (f w.order) (f ∘ σ) b) 0 → Pf Δ .bot e) :
    Pf Γ .bot (max e (2^239)+30) := by
  refine pad (openBoth (e:=max e (2^239)+3) O vp guard size yes ?_) (by omega)
  intro m Δ f i q vq qp l r
  let A := edge (w.map f) q (f p)
  exact pad (cutHere qp (of_decide_eq_true rfl) (of_decide_eq_true rfl)
    (go (comp i (Force.addContext Δ A)) q (Order.extra A vq)
      (get List.mem_cons_self) (Order.extra A l) (Order.extra A r))) (by omega)

private theorem previousMember {s a i j : Fin n} (h : Pf Γ (Atoms.EqLogic.memAt w p j i) e) :
    Pf Γ (tr p w.carrier w.order (Fin.cases j (three s a i)) (.mem 0 3)) e := h

attribute [local irreducible] Q5Bounds.Choice.SetForcing.Atomic.translate

private def previous : HF.Formula 7 :=
  .all (.imp (.mem 0 3) (.all (.imp (entry 3 1 0) (entry 5 1 0))))

def previousIndex : HF.Formula 3 :=
  .all (.imp (.mem 0 3) (.all (.imp (entry 2 1 0) (entry 3 1 0))))

abbrev Previous (w : Site n) (p s a i : Fin n) :=
  tr p w.carrier w.order (three s a i) previousIndex

theorem openFour {σ : Fin 7 → Fin n} (O : Force.Preorder Γ w)
    (vp : Pf Γ (Force.valid w p) 512)
    (h : Pf Γ (tr p w.carrier w.order σ atIndex) 0)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ q, Pf Δ (Force.valid (w.map f) q) 0 → Pf Δ (edge (w.map f) q (f p)) (2^239) →
      Pf Δ (History (w.map f) q (f (σ 2)) (f (σ 5)) (f (σ 1))) (2^241) →
      Pf Δ (Previous (w.map f) q (f (σ 1)) (f (σ 3)) (f (σ 2))) (2^241) →
      Pf Δ (Link (w.map f) q (f (σ 3)) (f (σ 2)) (f (σ 0))) (2^241) →
      Pf Δ (Link (w.map f) q (f (σ 4)) (f (σ 1)) (f (σ 0))) 0 → Pf Δ .bot d) :
    Pf Γ .bot (max d (2^240)+100) := by
  refine pad (openTight (e:=max d (2^239)+60) (a:=seqFormula 1 2 5)
    (b:=andF previous (andF (entry 3 2 0) (entry 4 1 0))) (σ:=σ)
    O vp .arrow (by decide +kernel) h ?_) (by omega)
  intro m Δ f i q vq qp seq tail₁
  refine pad (openTight (a:=previous) (b:=andF (entry 3 2 0) (entry 4 1 0)) (e:=max d (2^239)+30) (O.map i) (pad vq (by decide))
    (.every .arrow) (by decide +kernel) tail₁ ?_) (by omega)
  intro k Ξ g j r vr rq ext tail₂
  refine openTight (a:=entry 3 2 0) (b:=entry 4 1 0) (e:=d) (O.map (comp i j)) (pad vr (by decide))
    .arrow (by decide +kernel) tail₂ ?_
  intro l Θ a u v vv vrst obj act
  have ju := comp j u
  have z := comp i ju
  have o := O.map z
  have v₁ := carry ju (pad vq (by decide : 0 ≤ 512))
  have v₂ := carry u (pad vr (by decide : 0 ≤ 512))
  have v₃ := pad vv (by decide : 0 ≤ 512)
  have vq' := chainJoin o v₁ v₂ v₃ vrst (carry u rq)
  have vp' := chainJoin o (carryValid z vp) v₁ v₃ vq' (carry ju qp)
  have hist := descend o (a:=seqFormula (1:Fin 7) 2 5) .arrow (by decide +kernel)
    v₁ v₃ (pad vq' (by decide)) (carryAt ju seq)
  have prev := descend o (a:=previous) (.every .arrow) (by decide +kernel)
    v₂ v₃ (pad vrst (by decide)) (carryAt u ext)
  rw [show seqFormula (1:Fin 7) 2 5 = rename (three 1 2 5) (seqFormula 0 1 2) by rfl,
    reindex,SetArithmetic.three_map] at hist
  rw [show previous = rename (three 1 3 2) previousIndex by rfl,
    reindex,SetArithmetic.three_map] at prev
  rw [show entry (3:Fin 7) 2 0 = rename (three 3 2 0) (entry 0 1 2) by rfl,
    reindex,SetArithmetic.three_map] at obj
  rw [show entry (4:Fin 7) 1 0 = rename (three 4 1 0) (entry 0 1 2) by rfl,
    reindex,SetArithmetic.three_map] at act
  exact go z v vv (pad vp' (by decide)) (pad hist (by decide +kernel))
    (pad prev (by decide +kernel)) (pad obj (by decide)) act

open Atoms.EqLogic (memAt)
open Transition.Short (linkSlots)
variable {q s a i j z : Fin n} {h : Nat}

theorem Previous.map (k : Force.extend f Γ Δ) (l : Pf Γ (Previous w p s a i) d) :
    Pf Δ (Previous (w.map f) (f p) (f s) (f a) (f i)) d := by
  have t := carryAt k l
  rw [SetArithmetic.three_map] at t
  exact t

theorem Previous.below (O : Force.Preorder Γ w) (vp : Pf Γ (Force.valid w p) 512)
    (vq : Pf Γ (Force.valid w q) 512) (qp : Pf Γ (edge w q p) (2^239))
    (l : Pf Γ (Previous w p s a i) d) :
    Pf Γ (Previous w q s a i) (max d (2^239) + 1500) := by
  have sm : depth previousIndex ≤ 140 := by decide +kernel
  exact pad (descend (a:=previousIndex) O (.every .arrow) sm vp vq qp l) (by omega)

theorem Previous.use (O : Force.Preorder Γ w) (vp : Pf Γ (Force.valid w p) 512)
    (l : Pf Γ (Previous w p s a i) d) (m : Pf Γ (memAt w p j i) e)
    (hit : Pf Γ (Link w p s j z) h) :
    Pf Γ (Link w p a j z) (max (max (max d e) h) (2^238) + 50) := by
  have pp := ap (O.refl p) vp
  have large := everyAt (φ:=.imp (.mem (0:Fin 4) 3)
    (.all (.imp (entry 2 1 0) (entry 3 1 0)))) (by decide +kernel) l j
  have k := applyAt (by decide +kernel) large vp pp
    (previousMember (s:=s) (a:=a) m)
  have law := everyAt (by decide +kernel) k z
  have src : Pf Γ (tr p w.carrier w.order (Fin.cases z (Fin.cases j (three s a i))) (entry 2 1 0)) h := by
    rw [linkSlots (w:=w)]
    exact hit
  have out := applyAt (by decide +kernel) law vp pp src
  rw [linkSlots (w:=w)] at out
  exact pad out (by omega)

end Q5Bounds.Frontend.SetProof.HeadForcing.Dependent
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSitePowerFullIndex

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSitePowerFullUnique
section





/-! A forced history has only one value at each argument. To disprove a
local denial of equality, refine once to expose the functionality clause.
Both entries persist to that condition, so functionality contradicts the denial. -/
set_option pp.maxSteps 1500
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Power.Recode.Common
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (two three)
open Force (Pf Site pad ap carryValid carryEdge comp)
open Atoms.EqLogic (eqAt)
open GraphCollect.Assemble.Gap.Early.Index.DC.First
open HeadForcing HeadForcing.Dependent HeadForcing.Dependent.Transition
open private Normal.supplies from Hub.CodeSiteRankPairReverse

variable {n d : Nat} {Γ : List (HF.Formula n)} {w : Site n}
    {p κ X s i x y : Fin n}

private theorem fromEq {ρ : Fin 6 → Fin n}
    (h : Pf Γ (tr p w.carrier w.order ρ (.eq 1 0)) d) :
    Pf Γ (eqAt w p (ρ 1) (ρ 0)) d := h

attribute [local irreducible] Q5Bounds.Choice.SetForcing.Atomic.translate

private def uniqueRow : HF.Formula 6 :=
  .imp (entry 3 2 1) (.imp (entry 3 2 0) (.eq 1 0))

private theorem atEntry (O : Force.Preorder Γ w) (vp : Pf Γ (Force.valid w p) 512)
    (one : Pf Γ (tr p w.carrier w.order (three s κ X) (functional 0)) (2^240))
    (left : Pf Γ (Link w p s i x) d) (right : Pf Γ (Link w p s i y) d) :
    Pf Γ (eqAt w p x y) (max d (2^240)+32) := by
  have a := everyAt (φ:=.all (.all uniqueRow)) (by decide +kernel) one i
  have b := everyAt (φ:=.all uniqueRow) (by decide +kernel) a x
  have c := everyAt (φ:=uniqueRow) (by decide +kernel) b y
  let ρ : Fin 6 → Fin n := Fin.cases y (Fin.cases x (Fin.cases i (three s κ X)))
  have hx : Pf Γ (tr p w.carrier w.order ρ (entry 3 2 1)) d := by
    rw [Short.linkSlots (w:=w)]; exact left
  have hy : Pf Γ (tr p w.carrier w.order ρ (entry 3 2 0)) d := by
    rw [Short.linkSlots (w:=w)]; exact right
  have pp := ap (O.refl p) vp
  have l := applyAt (σ:=ρ) (a:=entry 3 2 1) (b:=.imp (entry 3 2 0) (.eq 1 0))
    (by decide +kernel) c vp pp hx
  have r := applyAt (by decide +kernel) l vp pp hy
  exact pad (fromEq (w:=w) (ρ:=ρ) r) (by omega)

theorem historyUnique (C : Short.Rules Γ w)
    (vp : Pf Γ (Force.valid w p) 512)
    (hist : Pf Γ (History w p κ X s) (2^245))
    (left : Pf Γ (Link w p s i x) (2^245))
    (right : Pf Γ (Link w p s i y) (2^245)) :
    Pf Γ (eqAt w p x y) (2^246) := by
  unfold eqAt
  refine pad (Decide.regular (d:=2^245+3500) (σ:=two x y) C.A vp (.eq 0 1)
    (by decide) ?_) (by decide)
  intro m Δ f k q vq qp no
  rw [SetArithmetic.two_map] at no
  have O := C.O.map k
  have h := refineHistory O (carryValid k vp) vq (pad qp (by decide)) (carryHistory k hist)
  change Pf Δ (tr q (f w.carrier) (f w.order) (three (f s) (f κ) (f X))
    (andF (functional 0) (andF Normal.supplies Normal.noStrays))) _ at h
  refine pad (openBoth (e:=2^245+3300) O vq (.every (.every (.every .arrow)))
    (by decide +kernel) h ?_) (by decide)
  intro l Θ g j r vr rq one _
  rw [SetArithmetic.three_map] at one
  have J := O.map j
  have vr' := pad vr (by decide : 0 ≤ 512)
  have pq := carryValid j vq
  have below {b : Fin n} (link : Pf Γ (Link w p s i b) (2^245)) :=
    let middle := Short.belowLink O (carryValid k vp) vq (pad qp (by decide)) (Short.carryLink k link)
    Short.belowLink J pq vr' rq (Short.carryLink j middle)
  have eq := atEntry J vr' one (below left) (below right)
  have reject := Decide.carryNotEq (w:=w.map f) j no
  exact pad (Decide.denyEq vr' rq reject eq) (by decide)

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Power.Recode.Common
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSitePowerFullUnique

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSitePowerFullReverse
section





/-! The restriction at i agrees with the whole sequence at every j in i.
Choose the restricted entry densely, pass it to the whole sequence, and
use uniqueness there. No inverse to a name transport is required. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.HeadForcing.Dependent
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename two three)
open GraphKit (depth)
open Force (Pf K Site get pad ap carry comp edge carryEdge carryValid)
open Atoms.EqLogic (eqAt memAt)
open Foundation (carryMem)
open GraphCollect.Assemble.Gap.Early.Index.DC.First
open Q5Bounds.Choice (seqFormula)
open Transition (refineHistory carryHistory)
open Transition.Short (Rules carryLink belowLink)
open Transition.Short.Origin (obtainValue)
open Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Power.Recode.Common (historyUnique)
open private lower from Hub.CodeSiteBuildRows
open Source.Forcing.Realize.Critical (forceDepth)
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {w : Site n} {f : Fin n → Fin m} {p q r s a i j b y z κ X : Fin n}
private theorem trBot {k : Nat} {σ : Fin k → Fin n} {p c d : Fin n} :
    tr p c d σ (.bot : HF.Formula k) = .bot := rfl

private theorem boundedMem : depth (memAt w p j i) ≤ 640 :=
  (Source.Forcing.Realize.Critical.forceDepth (.mem (0:Fin 2) 1) p w.carrier w.order
    (two j i)).trans (show _ ≤ 640 by decide)

attribute [local irreducible] Q5Bounds.Choice.SetForcing.Atomic.translate

private def against : HF.Formula 3 :=
  .all (.imp (andF (VonNeumannArithmetic.ordered 2 3 0) (.mem 0 1)) .bot)

private theorem changeValue (C : Rules Γ w) (vp : Pf Γ (Force.valid w p) 512)
    (l : Pf Γ (Link w p s j b) 0) (h : Pf Γ (eqAt w p b y) (2^246)) :
    Pf Γ (Link w p s j y) (2^246+5000) := by
  let d := 2^246+4
  have refl (u : Fin n) := pad (ap (C.A.here.refl p u) vp) (show _ ≤ d by unfold d; decide)
  have back := Transition.Short.Inject.flipEq C.A vp h
  have eq : EqualAt Γ w p (three s j b) (three s j y) d :=
    ⟨Fin.cases (refl s) (Fin.cases (refl j)
      (Fin.cases (pad h (by unfold d; decide)) (fun k => k.elim0))),
     Fin.cases (refl s) (Fin.cases (refl j) (Fin.cases back (fun k => k.elim0)))⟩
  have sm : depth (entry (0:Fin 3) 1 2) ≤ 140 := by decide +kernel
  exact pad (ap (eq.transfer C.A vp (by unfold d; decide) sm) l) (by unfold d; decide +kernel)

private theorem rejectEntry (O : Force.Preorder Γ w) (vq : Pf Γ (Force.valid w q) 512)
    (vr : Pf Γ (Force.valid w r) 512) (rq : Pf Γ (edge w r q) 512)
    (no : Pf Γ (tr q w.carrier w.order (three s j y) against) 0)
    (read : Pf Γ (Link w r s j y) (2^246+5000)) : Pf Γ .bot (2^246+5100) := by
  have n := descend (a:=against) O (.every .arrow) (by decide +kernel)
    vq vr (pad rq (by decide)) no
  have bad := applyAt (a:=against) (b:=.bot) (by decide +kernel) read vr (ap (O.refl r) vr) n
  rw [trBot] at bad
  exact pad bad (by decide +kernel)

/-- The two entries being compared meet at an actual refinement, with
no assumption that the delivered restricted value was the requested y. -/
private theorem rendezvous (C : Rules Γ w)
    (vp : Pf Γ (Force.valid w p) 512) (vq : Pf Γ (Force.valid w q) 512)
    (vr : Pf Γ (Force.valid w r) 512) (qp : Pf Γ (edge w q p) 512)
    (rq : Pf Γ (edge w r q) 512)
    (h : Pf Γ (Previous w p s a i) 0)
    (right : Pf Γ (History w p κ X a) 0)
    (hi : Pf Γ (memAt w p j i) 0) (read : Pf Γ (Link w p a j y) 0)
    (no : Pf Γ (tr q w.carrier w.order (three s j y) against) 0)
    (sb : Pf Γ (Link w r s j b) 0) : Pf Γ .bot (2^246+5100) := by
  have rp := chainJoin C.O vp vq vr rq qp
  have tag := lower C.A vp vr rp hi
  have later := Previous.below C.O vp vr (pad rp (by decide)) h
  have p₁ := Previous.use C.O vr later tag sb
  have p₂ := belowLink C.O vp vr (pad rp (by decide)) read
  have hist := refineHistory C.O vp vr (pad rp (by decide)) right
  have eq := historyUnique C vr (pad hist (by decide)) (pad p₁ (by decide)) (pad p₂ (by decide))
  exact rejectEntry C.O vq vr rq no (changeValue C vr sb eq)

private theorem reverseLow (C : Rules Γ w) (vp : Pf Γ (Force.valid w p) 512)
    (h : Pf Γ (Previous w p s a i) 0)
    (left : Pf Γ (History w p i X s) (2^245))
    (right : Pf Γ (History w p κ X a) 0)
    (hi : Pf Γ (memAt w p j i) 0) (read : Pf Γ (Link w p a j y) 0) :
    Pf Γ (Link w p s j y) (2^246+6000) := by
  refine pad (introAt (σ:=three s j y) (C:=w.carrier) (D:=w.order)
    (a:=against) (b:=.bot) (d:=2^246+5500) p (by decide +kernel) ?_) (by decide)
  intro m Δ f k q vq qp no
  rw [trBot]
  rw [SetArithmetic.three_map] at no
  have tag := lower (C.A.map k) (carryValid k vp) (pad vq (by decide))
    qp (carryMem k hi)
  have lhs := refineHistory (C.O.map k) (carryValid k vp) (pad vq (by decide))
    (pad qp (by decide)) (carryHistory k left)
  refine pad (obtainValue (e:=2^246+5200) (C.map k) (pad vq (by decide))
    (pad tag (by decide)) lhs ?_) (by decide)
  intro l Ξ g z r b vr rq _ sb
  let P := edge (w.map (g ∘ f)) r (g q)
  have x := Force.addContext Ξ P
  have all := comp k (comp z x)
  have no' := carryAt z no
  rw [SetArithmetic.three_map] at no'
  have out := rendezvous (C.map all) (carryValid all vp)
    (pad (carry (comp z x) vq) (by decide)) (Order.extra P vr)
    (pad (carry (comp z x) qp) (by decide)) (get List.mem_cons_self)
    (Previous.map all h) (carryHistory all right) (carryMem all hi)
    (carryLink all read) (Order.extra P no') (Order.extra P sb)
  exact pad (Order.Compose.Joint.GuardRow.cutHere rq (of_decide_eq_true rfl)
    (of_decide_eq_true rfl) out) (by decide)

private theorem bindThree {A B D Z : HF.Formula n}
    (h : Pf Γ A (2^245)) (r : Pf Γ B (2^245)) (m : Pf Γ D (2^245))
    (out : Pf (D :: B :: A :: Γ) Z (2^246+6000))
    (a : depth A ≤ 640) (b : depth B ≤ 640)
    (c : depth D ≤ 640) (t : depth Z ≤ 640) :
    Pf Γ Z (2^246+2^242) := by
  apply (h.cut ((Order.extra A r).cut ((Order.extra B (Order.extra A m)).cut out))).enlarge _ (by decide)
  simp only [price,depth,K]
  omega

private theorem boundedPrevious : depth (Previous w p s a i) ≤ 640 :=
  (forceDepth previousIndex p w.carrier w.order (three s a i)).trans (by decide +kernel)

private theorem boundedHistory : depth (History w p κ X a) ≤ 640 :=
  (forceDepth (seqFormula (0:Fin 3) 1 2)
    p w.carrier w.order (three a κ X)).trans (by decide +kernel)

private theorem boundedLink : depth (Link w p s j y) ≤ 640 :=
  (forceDepth (entry (0:Fin 3) 1 2) p w.carrier w.order (three s j y)).trans
    (by decide +kernel)

theorem Previous.reverse (C : Rules Γ w) (vp : Pf Γ (Force.valid w p) 512)
    (h : Pf Γ (Previous w p s a i) (2^245))
    (left : Pf Γ (History w p i X s) (2^245))
    (right : Pf Γ (History w p κ X a) (2^245))
    (m : Pf Γ (memAt w p j i) (2^245)) (read : Pf Γ (Link w p a j y) 0) :
    Pf Γ (Link w p s j y) (2^246+2^242) := by
  let A := Previous w p s a i
  let B := History w p κ X a
  let D := memAt w p j i
  have k : Force.extend id Γ (D :: B :: A :: Γ) := Atoms.EqLogic.keep fun _ b =>
    .tail _ (.tail _ (.tail _ b))
  have out : Pf (D :: B :: A :: Γ) (Link w p s j y) (2^246+6000) :=
    reverseLow (w:=w) (p:=p) (y:=y) (X:=X) (C.map k) (carryValid k vp)
      (s:=s) (a:=a) (i:=i) (κ:=κ) (j:=j)
      (get (.tail _ (.tail _ List.mem_cons_self))) (carryHistory k left)
      (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self) (carryLink k read)
  exact bindThree h right m out boundedPrevious boundedHistory boundedMem boundedLink

end Q5Bounds.Frontend.SetProof.HeadForcing.Dependent
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSitePowerFullReverse

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSitePowerTransitionAlign
section




/-! # Reading the actual arguments of a transition

An activated pair and a table entry share the code of the pair, but may
present different names for each coordinate. Project the two equalities
at a common refinement and transport the entire legal-move assertion. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Power.Recode.Common
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename two three)
open GraphKit (depth)
open Force (Pf K Site get pad ap carry comp edge carryEdge carryValid)
open Atoms.EqLogic (eqAt)
open GraphCollect.Assemble.Gap.Early.Index.DC.First
open Q5Bounds.Choice (seqFormula)
open BoundedName (Table)
open HeadForcing HeadForcing.Dependent HeadForcing.Dependent.Transition
open HeadForcing.Dependent.Transition.Short (Rules)
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {w : Site n} {f : Fin n → Fin m} {p q i j a y b κ X U B T D H r s z : Fin n}

attribute [local irreducible] Q5Bounds.Choice.SetForcing.Atomic.translate
namespace Reading

private theorem align (C : Rules Γ w) (vp : Pf Γ (Force.valid w p) 512)
    (ha : Pf Γ (eqAt w p a s) (2^245)) (hy : Pf Γ (eqAt w p y z) (2^245))
    (law : Pf Γ (moveAt w p j s z b κ X U B T D) (2^240)) :
    Pf Γ (moveAt w p j a y b κ X U B T D) (2^246) := by
  let d := 2^245+10
  have refl (t : Fin n) : Pf Γ (eqAt w p t t) d :=
    pad (ap (C.A.here.refl p t) vp) (by decide)
  let tail : Fin 7 → Fin n := Fin.cases b (Fin.cases κ (Fin.cases X (Fin.cases U (three B T D))))
  have self (i : Fin 7) := refl (tail i)
  have both : EqualAt Γ w p (arguments s z b κ X U B T D) (arguments a y b κ X U B T D) d :=
    ⟨Fin.cases (pad (Short.Inject.flipEq C.A vp ha) (by decide))
      (Fin.cases (pad (Short.Inject.flipEq C.A vp hy) (by decide)) self),
     Fin.cases (pad ha (by decide)) (Fin.cases (pad hy (by decide)) self)⟩
  have sm : depth allowed ≤ 140 := by decide +kernel
  have same := both.fresh C.A vp j (by decide)
  exact pad (ap (same.transfer C.A vp (by decide) sm) law) (by unfold d; omega)

private theorem lowerPair (k : Force.extend f Γ Δ) {q : Fin m}
    (C : Rules Γ w) (vp : Pf Γ (Force.valid w p) 512)
    (vq : Pf Δ (Force.valid (w.map f) q) 512) (qp : Pf Δ (edge (w.map f) q (f p)) (2^239))
    (pair : Pf Γ (pairAt w p a y b) d) :
    Pf Δ (pairAt (w.map f) q (f a) (f y) (f b)) (max d (2^239)+218) := by
  have t := carry k pair
  rw [Short.Inject.pairRename] at t
  exact pairBelow (C.O.map k) (carryValid k vp) vq qp t

private theorem expose (C : Rules Γ w) (vp : Pf Γ (Force.valid w p) 512)
    (pair : Pf Γ (pairAt w p a y b) (2^246))
    (yes : Pf Γ (forces w p s z b κ X U B T D) (2^240))
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ q j, Pf Δ (Force.valid (w.map f) q) 512 → Pf Δ (edge (w.map f) q (f p)) (2^239+20) →
      Pf Δ (pairAt (w.map f) q (f a) (f y) (f b)) (2^246+700) →
      Pf Δ (pairAt (w.map f) q (f s) (f z) (f b)) (2^240) →
      Pf Δ (moveAt (w.map f) q j (f s) (f z) (f b) (f κ) (f X) (f U) (f B) (f T) (f D)) 0 →
      Pf Δ .bot e) : Pf Γ .bot (max e (2^240)+80) := by
  let σ := arguments s z b κ X U B T D
  let core := andF (VonNeumannArithmetic.ordered (1:Fin 10) 2 3) allowed
  refine pad (openEx (σ:=σ) (a:=andF (.mem 0 4) core) (e:=max e (2^240)+60)
    C.O vp (by decide +kernel) yes ?_) (by omega)
  intro m Δ f k u j vu up first
  have hu := pad vu (by decide : 0 ≤ 512)
  have l := lowerPair k C vp hu (pad up (by decide)) pair
  refine pad (Normal.takeRight (a:=.mem (0:Fin 10) 4) (b:=core)
    (e:=max e (2^240)+30) (C.O.map k) hu (by decide +kernel) first ?_) (by omega)
  intro t Θ g h v hv vu' second
  have hv' := pad hv (by decide : 0 ≤ 512)
  have kh := comp k h
  have l' := lowerPair h (C.map k) hu hv' vu' l
  have mid := chainJoin (C.O.map kh) (carryValid kh vp) (carryValid (f:=g) h hu) hv' vu' (carryEdge (f:=g) h up)
  refine pad (openBoth (a:=VonNeumannArithmetic.ordered (1:Fin 10) 2 3) (b:=allowed) (e:=e)
    (C.O.map kh) hv' .arrow (by decide +kernel) second ?_) (by omega)
  intro o Ξ r i q hq qv pr law
  have hq' := pad hq (by decide : 0 ≤ 512)
  have all := comp kh i
  have low := lowerPair i (C.map kh) hv' hq' qv l'
  have qp := chainJoin (C.O.map all) (carryValid all vp) (carryValid (f:=r) i hv') hq' qv (carryEdge (w:=w.map (g ∘ f)) (f:=r) i mid)
  let F := r ∘ g ∘ f
  have act : Pf Ξ (pairAt (w.map F) q (F s) (F z) (F b)) (2^240) := by
    erw [indexPair (w:=w.map F)] at pr
    exact pr
  have veq : r ∘ g ∘ (Fin.cases j (f ∘ σ) : Fin 10 → Fin m) =
      Fin.cases (r (g j)) (arguments (F s) (F z) (F b) (F κ) (F X) (F U) (F B) (F T) (F D)) :=
    funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl
      (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl
      (fun i => i.elim0)))))))))))
  rw [veq] at law
  exact go all q (r (g j)) hq' (pad qp (by decide)) (pad low (by decide)) act law

theorem readMove (C : Rules Γ w) (vp : Pf Γ (Force.valid w p) 512)
    (table : Table Γ Transition.test (params w κ X U B T D) H r)
    (link : Pf Γ (Link w p r a y) (2^246+2000))
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ q j b, Pf Δ (Force.valid (w.map f) q) 512 → Pf Δ (edge (w.map f) q (f p)) (2^239+40) →
      Pf Δ (moveAt (w.map f) q j (f a) (f y) b (f κ) (f X) (f U) (f B) (f T) (f D)) (2^246) →
      Pf Δ .bot e) : Pf Γ .bot (max e (2^246)+3000) := by
  refine pad (Short.openLink (e:=max e (2^246)+2400) C vp link ?_) (by omega)
  intro m Δ f k v b hv vp' active pair
  refine pad (Transition.decode (Q:=.bot) (d:=max e (2^246)+1700) (mapTable table k)
    (C.E.map k) (C.O.map k) hv active (of_decide_eq_true rfl) ?_) (by omega)
  intro t Θ g l s z yes
  have kg := comp k l
  have pr := carry l pair
  rw [Short.Inject.pairRename] at pr
  have hv' := carryValid l hv
  refine pad (expose (e:=max e (2^246)+1500) (C.map kg) hv' pr yes ?_) (by omega)
  intro m' Ξ h j q i vq qv old act law
  have kgj := comp kg j
  have qp := chainJoin (C.O.map kgj) (carryValid kgj vp) (carryValid (f:=h) j hv') vq qv
    (carryEdge (f:=h ∘ g) (comp l j) vp')
  refine pad (Short.Inject.injectLow (e:=e) (C.A.map kgj) (C.O.map kgj) vq old act ?_) (by omega)
  intro o Λ r u p' hp pq ha hy
  have all := comp kgj u
  have low := chainJoin (C.O.map all) (carryValid all vp) (carryValid (f:=r) u vq) hp pq (carryEdge (w:=w.map (h ∘ g ∘ f)) (f:=r) u qp)
  have sm : depth allowed ≤ 140 := by decide +kernel
  have down := descend (a:=allowed) (C.O.map all) .arrow sm (carryValid (f:=r) u vq) hp
    (pad pq (by decide)) (carryMove (f:=r) u law)
  exact go all p' (r i) (r (h (g b))) hp (pad low (by decide))
    (align (C.map all) hp ha hy (pad down (by omega)))

/-! ## Extracting the positive implication -/
open private Cases.preMap Cases.stepMap Cases.seqMap
  from Hub.CodeHeadBoundsSubset

abbrev positive (w : Site n) (p j a y b κ X U B T D : Fin n) :=
  tr p w.carrier w.order (Fin.cases j (arguments a y b κ X U B T D)) Cases.left

theorem takePrefix (C : Rules Γ w) (vp : Pf Γ (Force.valid w p) 512)
    (law : Pf Γ (moveAt w p j a y b κ X U B T D) (2^246))
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ q, Pf Δ (Force.valid (w.map f) q) 512 → Pf Δ (edge (w.map f) q (f p)) (2^239+20) →
      Pf Δ (History (w.map f) q (f j) (f X) (f a)) (2^241) →
      Pf Δ (positive (w.map f) q (f j) (f a) (f y) (f b)
        (f κ) (f X) (f U) (f B) (f T) (f D)) (2^240) →
      Pf Δ .bot e) : Pf Γ .bot (max e (2^246)+90) := by
  let σ : Fin 10 → Fin n := Fin.cases j (arguments a y b κ X U B T D)
  let both := andF Cases.left Cases.right
  refine pad (openBoth (σ:=σ) (a:=Cases.sequence) (b:=andF (.mem 2 5) both)
    (e:=max e (2^246)+60) C.O vp .arrow (by decide +kernel) law ?_) (by omega)
  intro m Δ f k u vu up hist rest
  have hu := pad vu (by decide : 0 ≤ 512)
  have hu' : Pf Δ (History (w.map f) u (f j) (f X) (f a)) (2^240) := by
    erw [Cases.seqMap (w:=w.map f)] at hist
    exact hist
  refine pad (Normal.takeRight (a:=.mem (2:Fin 10) 5) (b:=both)
    (e:=max e (2^246)+30) (C.O.map k) hu (by decide +kernel) rest ?_) (by omega)
  intro t Θ g h v vv vur pair
  have hv := pad vv (by decide : 0 ≤ 512)
  have kh := comp k h
  have hv' := refineHistory (C.O.map kh) (carryValid (f:=g) h hu) hv vur (carryHistory (f:=g) h hu')
  have mid := chainJoin (C.O.map kh) (carryValid kh vp) (carryValid (f:=g) h hu) hv vur
    (carryEdge (f:=g) h up)
  refine pad (openBoth (a:=Cases.left) (b:=Cases.right) (e:=e) (C.O.map kh) hv
    .arrow (by decide +kernel) pair ?_) (by omega)
  intro o Ξ r i q vq qv yes _
  have hq := pad vq (by decide : 0 ≤ 512)
  have all := comp kh i
  have hq' := refineHistory (C.O.map all) (carryValid (f:=r) i hv) hq qv (carryHistory (f:=r) i hv')
  have qp := chainJoin (C.O.map all) (carryValid all vp) (carryValid (f:=r) i hv) hq qv
    (carryEdge (w:=w.map (g ∘ f)) (f:=r) i mid)
  let F := r ∘ g ∘ f
  have veq : r ∘ g ∘ f ∘ σ =
      Fin.cases (F j) (arguments (F a) (F y) (F b) (F κ) (F X) (F U) (F B) (F T) (F D)) :=
    funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl
      (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl
      (fun i => i.elim0)))))))))))
  rw [veq] at yes
  exact go all q hq (pad qp (by decide)) (pad hq' (by decide)) yes

theorem onPrefix (C : Rules Γ w) (vp : Pf Γ (Force.valid w p) 512)
    (same : Pf Γ (eqAt w p i j) (2^246+2^244+10000))
    (yes : Pf Γ (positive w p j a y b κ X U B T D) (2^240))
    (good : Pf Γ (GoodAt w p i a U B T D) (2^246+2^244+10000)) :
    Pf Γ (StepAt w p i a y U B T D) (2^246+2^244+20000) := by
  let d := 2^246+2^244+10010
  let slots := arguments a y b κ X U B T D
  have self (v : Fin 9) : Pf Γ (eqAt w p (slots v) (slots v)) d :=
    pad (ap (C.A.here.refl p _) vp) (by decide)
  have vars : EqualAt Γ w p (Fin.cases j slots) (Fin.cases i slots) d :=
    ⟨Fin.cases (pad (Short.Inject.flipEq C.A vp same) (by decide)) self,
     Fin.cases (pad same (by decide)) self⟩
  have sz : depth Cases.left ≤ 140 := by decide +kernel
  have moved := ap (vars.transfer C.A vp (by decide) sz) yes
  have pre : Pf Γ (tr p w.carrier w.order (Fin.cases i slots) Cases.admissible)
      (2^246+2^244+10000) := by
    rw [Cases.preMap (w:=w)]
    exact good
  have step := applyAt (a:=Cases.admissible) (b:=Cases.fresh) sz moved vp (ap (C.O.refl _) vp) pre
  rw [Cases.stepMap (w:=w)] at step
  exact pad step (by unfold d; omega)

end Reading
end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Power.Recode.Common
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSitePowerTransitionAlign

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSitePowerTransitionLength
section





/-! # The length of a forced history is unique

A row found by totality for one domain belongs to the common history.
Reading it with the other domain recovers a second pair description.
The first coordinates agree on a refinement, ruling out any denial
of membership in the second domain.
-/
set_option pp.maxSteps 1800
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Power.Recode.Common
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (two)
open GraphKit (depth)
open Force (Pf K Site get pad ap carry comp edge carryValid carryEdge)
open Atoms.EqLogic (eqAt memAt included)
open Foundation (carryMem)
open GraphCollect.Assemble.Gap.Early.Index.DC.First (chainJoin)
open HeadForcing
open HeadForcing.Dependent (History)
open HeadForcing.Dependent.Transition
open private lower from Hub.CodeSiteBuildRows
variable {n : Nat} {Γ : List (HF.Formula n)} {w : Site n}
  {p q x y z u v i j X a : Fin n}

namespace Length

attribute [local irreducible] Q5Bounds.Choice.SetForcing.Atomic.translate memAt

private theorem oppose (C : Short.Rules Γ w)
    (vp : Pf Γ (Force.valid w p) 512) (vq : Pf Γ (Force.valid w q) 512)
    (qp : Pf Γ (edge w q p) (2^242)) (no : Pf Γ (Decide.notMem w p x j) 512)
    (uj : Pf Γ (memAt w q u j) (2^245))
    (row : Pf Γ (pairAt w q u v z) 0)
    (original : Pf Γ (pairAt w q x y z) (2^246+2^240)) :
    Pf Γ .bot (2^246+2^240+600) := by
  refine pad (Short.Inject.injectLow (e:=2^245+1000) C.A C.O vq row original ?_) (by decide)
  intro m Δ f e r vr rq same _
  have D := C.map e
  have vq' := carryValid e vq
  have rp := chainJoin D.O (carryValid e vp) vq' vr rq (carryEdge e qp)
  have ur := lower D.A vq' vr rq (carryMem e uj)
  have yes := Decide.transport D.A vr same (ap (D.A.here.refl r (f j)) vr) ur
  exact pad (Decide.denyMem vr rp (Decide.carryNotMem e no) yes) (by decide)

private theorem readRow (C : Short.Rules Γ w)
    (vp : Pf Γ (Force.valid w p) 512) (vq : Pf Γ (Force.valid w q) 512)
    (qp : Pf Γ (edge w q p) (2^241)) (no : Pf Γ (Decide.notMem w p x j) 512)
    (hist : Pf Γ (History w q j X a) (2^245))
    (mem : Pf Γ (memAt w q z a) (2^245))
    (pair : Pf Γ (pairAt w q x y z) (2^246)) :
    Pf Γ .bot (2^246+2^240+800) := by
  refine Normal.readHistory (e:=2^246+2^240+600) C.A C.O vq hist mem ?_
  intro m Δ f e s u v vs sq uj _ row
  have D := C.map e
  have vq' := carryValid e vq
  have vp' := carryValid e vp
  have sp := chainJoin D.O vp' vq' vs sq (carryEdge e qp)
  have h := carry e pair
  rw [Short.Inject.pairRename] at h
  let L := edge (w.map f) s (f q)
  have b := pairBelow (p:=f q) (q:=s) (w:=w.map f)
    (D.O.map (Force.addContext Δ L)) (Order.extra L vq') (Order.extra L vs)
    (get List.mem_cons_self) (Order.extra L h)
  exact oppose D vp' vs (pad sp (by decide)) (Decide.carryNotMem e no) uj row
    (pad (b.inlineProof sq) (by decide))

private theorem denial (C : Short.Rules Γ w) (vp : Pf Γ (Force.valid w p) 512)
    (h₁ : Pf Γ (History w p i X a) (2^240)) (h₂ : Pf Γ (History w p j X a) (2^240))
    (xi : Pf Γ (memAt w p x i) (2^245)) (no : Pf Γ (Decide.notMem w p x j) 512) :
    Pf Γ .bot (2^246+2^240+1300) := by
  refine pad (Short.Origin.obtainValue (e:=2^246+2^240+1050) C vp xi h₁ ?_) (by decide)
  intro m Δ f e q y vq qp _ link
  refine pad (Short.openLink (e:=2^246+2^240+800) (C.map e) vq link ?_) (by decide)
  intro k Θ g l r z vr rq active pair
  have el := comp e l
  have D := C.map el
  have vp' := carryValid el vp
  have vq' := carryValid l vq
  have qp' := carryEdge l qp
  have rp := chainJoin D.O vp' vq' vr rq qp'
  let L := edge (w.map (g ∘ f)) r (g (f p))
  have h := refineHistory (p:=g (f p)) (q:=r) (w:=w.map (g ∘ f))
    (D.O.map (Force.addContext Θ L)) (Order.extra L vp') (Order.extra L vr)
    (get List.mem_cons_self) (Order.extra L (carryHistory el h₂))
  have m₀ := Decide.childMember D.A vr active
  exact readRow D vp' vr (pad rp (by decide)) (Decide.carryNotMem el no)
    (pad (h.inlineProof rp) (by decide)) (pad m₀ (by decide)) pair

theorem inclusion (C : Short.Rules Γ w) (vp : Pf Γ (Force.valid w p) 512)
    (h₁ : Pf Γ (History w p i X a) 0) (h₂ : Pf Γ (History w p j X a) 0) :
    Pf Γ (included w p i j) (2^246+2^240+1500) := by
  refine pad (Normal.includeVia (cost:=2^246+2^240+1400) ?_) (by decide)
  intro m Δ f e t x vt tp active
  have member := Decide.childMember (C.A.map e) vt active
  unfold memAt
  refine pad (Decide.regular (d:=2^246+2^240+1300) (σ:=two x (f j))
    (C.A.map e) vt (.mem 0 1) (by decide) ?_) (by decide)
  intro k Θ g l q vq qt no
  rw [SetArithmetic.two_map] at no
  have el := comp e l
  have D := C.map el
  have vp' := carryValid el vp
  have vt' := carryValid l vt
  have tp' := carryEdge l tp
  have qp := chainJoin D.O vp' vt' vq qt tp'
  have first := refineHistory D.O vp' vq (pad qp (by decide)) (carryHistory el h₁)
  have second := refineHistory D.O vp' vq (pad qp (by decide)) (carryHistory el h₂)
  have mt := carryMem l member
  have xi := lower D.A vt' vq qt mt
  exact denial (x:=g x) D vq (pad first (by decide)) (pad second (by decide))
    (pad xi (by decide)) no

end Length

/-- Two forced sequence predicates for the same graph have equal domains. -/
theorem historyLength (C : Short.Rules Γ w)
    (vp : Pf Γ (Force.valid w p) 512)
    (h₁ : Pf Γ (History w p i X a) 0) (h₂ : Pf Γ (History w p j X a) 0) :
    Pf Γ (eqAt w p i j) (2^246+2^241) := by
  have left := Length.inclusion C vp h₁ h₂
  have right := Length.inclusion C vp h₂ h₁
  let Δ := included w p j i :: included w p i j :: Γ
  have e : Force.extend id Γ Δ := Atoms.EqLogic.keep fun _ h => .tail _ (.tail _ h)
  have both : Pf Δ (eqAt w p i j) (2^241+30) :=
    Atoms.EqLogic.merge (p:=p) (x:=i) (y:=j) (w:=w) (C.A.map e).expand (carryValid e vp)
      (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
  apply ((both.impI.impI.mp left).mp right).enlarge _ (by decide)
  have l := Atoms.EqLogic.inclDepth w p i j
  have r := Atoms.EqLogic.inclDepth w p j i
  have a := Atoms.EqLogic.eqDepth w p i j
  simp only [price,depth,K]
  omega

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Power.Recode.Common
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSitePowerTransitionLength

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSitePowerTransitionRead
section




/-! # Reading a successful step from a forced transition

A challenge to the step permits a refinement. Read an actual row there,
align both arguments of its pair and compare the recovered domain with
the caller's domain. The resulting positive test refutes the challenge.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Power.Recode.Common
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename two three)
open GraphKit (depth)
open Force (Pf K Site get pad ap carry comp edge carryEdge carryValid)
open Atoms.EqLogic (eqAt)
open GraphCollect.Assemble.Gap.Early.Index.DC.First
open Q5Bounds.Choice (seqFormula)
open BoundedName (Table)
open HeadForcing HeadForcing.Dependent HeadForcing.Dependent.Transition
open HeadForcing.Dependent.Transition.Short (Rules)
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {w : Site n} {f : Fin n → Fin m} {p q i j a y b κ X U B T D H r s z : Fin n}

attribute [local irreducible] Q5Bounds.Choice.SetForcing.Atomic.translate
namespace Reading

private theorem useFact {P Q : HF.Formula n} (yes : Pf Γ P d) (ps : depth P ≤ 640)
    (qs : depth Q ≤ 640) (body : Pf (P :: Γ) Q e) : Pf Γ Q (max d e+3) := by
  apply (yes.cut body).enlarge _ (by omega)
  simp only [price,depth,K]; omega

private theorem histSize (w : Site n) (p i X a : Fin n) : depth (History w p i X a) ≤ 640 :=
  (Source.Forcing.Realize.Critical.forceDepth (seqFormula (0:Fin 3) 1 2)
    p w.carrier w.order (three a i X)).trans (by decide +kernel)

private theorem matchDomain (C : Rules Γ w) (vp : Pf Γ (Force.valid w p) 512)
    (h₁ : Pf Γ (History w p i X a) (2^246+2^244+5000))
    (h₂ : Pf Γ (History w p j X a) (2^241)) :
    Pf Γ (eqAt w p i j) (2^246+2^244+10000) := by
  have qs := (Atoms.EqLogic.eqDepth w p i j).trans (by decide : 86 ≤ 640)
  have k := Force.addContext Γ (History w p i X a)
  have l := Force.addContext (History w p i X a :: Γ) (History w p j X a)
  have g := comp k l
  have same := historyLength (C.map g) (carryValid g vp)
    (i:=i) (j:=j) (a:=a) (X:=X) (get (.tail _ (.head _))) (get (.head _))
  have partialEq := useFact (carryHistory k h₂) (histSize ..) qs same
  exact pad (useFact h₁ (histSize ..) qs partialEq) (by decide)

theorem answer (C : Rules Γ w) (vp : Pf Γ (Force.valid w p) 512)
    (hist : Pf Γ (History w p i X a) (2^246))
    (good : Pf Γ (GoodAt w p i a U B T D) (2^246+2^244))
    (e : Force.extend f Γ Δ) {q : Fin m} (vq : Pf Δ (Force.valid (w.map f) q) 512)
    (qp : Pf Δ (edge (w.map f) q (f p)) (2^243))
    {j b : Fin m} (hist' : Pf Δ (History (w.map f) q j (f X) (f a)) (2^241))
    (yes : Pf Δ (positive (w.map f) q j (f a) (f y) b
       (f κ) (f X) (f U) (f B) (f T) (f D)) (2^240)) :
    Pf Δ (StepAt (w.map f) q (f i) (f a) (f y) (f U) (f B) (f T) (f D))
      (2^246+2^244+21000) := by
  have s₁ : depth (edge (w.map f) q (f p)) ≤ 640 := by
    unfold edge entry
    simp only [GraphKit.depth_ex,GraphKit.depth_and,depth]
    exact of_decide_eq_true rfl
  have s₂ : depth (StepAt (w.map f) q (f i) (f a) (f y) (f U) (f B) (f T) (f D)) ≤ 640 :=
    (Source.Forcing.Realize.Critical.forceDepth validStep q (f w.carrier) (f w.order)
      (Fin.cases (f y) (prefixArgs (f i) (f a) (f U) (f B) (f T) (f D)))).trans (by decide +kernel)
  refine pad (useFact (e:=2^246+2^244+20000) qp s₁ s₂ ?_) (by decide)
  have k := Force.addContext Δ (edge (w.map f) q (f p))
  have ek := comp e k
  have vh := carryValid k vq
  have low : Pf (edge (w.map f) q (f p) :: Δ) (edge (w.map f) q (f p)) (2^239) :=
    get (.head _)
  have h := refineHistory (C.O.map ek) (carryValid ek vp) vh low (carryHistory ek hist)
  have pr := refinePrefix (C.O.map ek) (carryValid ek vp) vh low (carryPrefix ek good)
  have alt := carryHistory k hist'
  have equal := matchDomain (C.map ek) vh (pad h (by decide)) alt
  exact onPrefix (b:=b) (κ:=f κ) (X:=f X) (C.map ek) vh equal (Order.extra _ yes) (pad pr (by decide))

end Reading

theorem transitionStep (C : Rules Γ w) (vp : Pf Γ (Force.valid w p) 512)
    (table : Table Γ Transition.test (params w κ X U B T D) H r)
    (hist : Pf Γ (History w p i X a) (2^246))
    (link : Pf Γ (Link w p r a y) (2^246))
    (good : Pf Γ (GoodAt w p i a U B T D) (2^246+2^244)) :
    Pf Γ (StepAt w p i a y U B T D) (2^246+2^245) := by
  refine pad (RunProof.proveStep (e:=2^246+2^244+30000) C.O (2^246+2^244+21000) ?_)
    (by decide)
  intro m Δ f k q vq qp no
  have lk := Short.belowLink (C.O.map k) (carryValid k vp) vq (pad qp (by decide))
    (Short.carryLink k link)
  refine pad (Reading.readMove (e:=2^246+2^244+26000) (C.map k) vq (mapTable table k)
    (pad lk (by decide)) ?_) (by decide)
  intro l Ξ g h v j b vv vq' law
  have kh := comp k h
  refine pad (Reading.takePrefix (e:=2^246+2^244+24000) (C.map kh) vv law ?_) (by decide)
  intro o Θ u z t vt tv hj yes
  have all := comp kh z
  have tq := chainJoin (C.O.map all) (carryValid (f:=u ∘ g) (comp h z) vq) (carryValid (f:=u) z vv)
    vt tv (carryEdge (f:=u) z vq')
  have tp := chainJoin (C.O.map all) (carryValid all vp) (carryValid (f:=u ∘ g) (comp h z) vq)
    vt tq (carryEdge (f:=u ∘ g) (comp h z) qp)
  have step := Reading.answer (y:=y) (κ:=κ) C vp hist good all vt (pad tp (by decide)) hj yes
  exact pad (no (comp h z) t vt (pad tq (by decide)) step) (by decide)

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Power.Recode.Common
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSitePowerTransitionRead

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSitePowerRun
section




/-! # The history from dependent choice passes the good-prefix test -/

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

open HeadForcing.Dependent (Previous readIndex openFour)
open HeadForcing.Dependent.Transition (carryHistory refineHistory params mapTable)
open BoundedName (Table)
local notation "transition" => HeadForcing.Dependent.Transition.test

namespace RunProof
variable {H : Fin n}

private theorem smallerIncludes (C : Rules Γ w) (vp : Pf Γ (Force.valid w p) 512)
    (ord : Pf Γ (ordinalFormula i) 128)
    (ci : Pf Γ (checkAt I i) 512) (cj : Pf Γ (checkAt J j) 512)
    (ji : Pf Γ (.mem j i) 24) (prev : Pf Γ (Previous w p a s I) (2^242)) :
    Includes Γ w p J a s := by
  intro l Ξ g b q k z vq qp mem hit
  have R := C.map b
  have o := carry b ord
  rw [Order.Compose.renOrd] at o
  have m := smaller R vq o (carryCheck b ci) (carryCheck b cj) (carry b ji) mem
  have rel := Previous.below R.O (carryValid b vp) vq (pad qp (by decide)) (Previous.map b prev)
  exact pad (Previous.use R.O vq rel m hit) (by decide)

theorem restricted (C : Rules Γ w)
    (vp : Pf Γ (Force.valid w p) 512) (vv : Pf Γ (Force.valid w v) 512)
    (pv : Pf Γ (edge w p v) (2^241))
    (ord : Pf Γ (ordinalFormula i) 128)
    (ci : Pf Γ (checkAt I i) 512)
    (prev : Pf Γ (Previous w p a s I) (2^241))
    (rows : Rows Γ w v i s U B T D 72) :
    Pf Γ (GoodAt w p I a U B T D) (2^246+2^244) := by
  refine pad (Rows.good (d:=level+11000) ?_ C vp ci) (by decide)
  intro l Ξ g b j J ji cj
  refine pad (rowIntro (d:=level+10500) ?_) (by decide)
  intro m Δ f k q y vq qp read
  have bk := comp b k
  have R := C.map bk
  have hp := carryValid bk vp
  have qv := chainJoin R.O (carryValid bk vv) hp vq qp (carryEdge bk pv)
  have o := carry bk ord
  rw [Order.Compose.renOrd] at o
  have rel := Previous.below R.O hp vq (pad qp (by decide)) (Previous.map bk prev)
  have cx := carryCheck bk ci
  have cy := pad (carryCheck k cj) (by decide : 24 ≤ 512)
  have ij := carry k ji
  have sub : Includes Δ (w.map (f ∘ g)) q (f J) (f (g a)) (f (g s)) :=
    smallerIncludes R vq o cx cy ij (pad rel (by decide))
  have mem := checkedMember R vq cx cy (pad ij (by decide))
  have orig := Previous.use R.O vq rel mem read
  have hit := rowApply vq (pad qv (by decide)) (rows bk (f j) (f J) ij (carryCheck k cj)) orig
  exact pad (transferStep sub R vq hit) (by decide)

private theorem wholeIncludes (C : Rules Γ w) (vp : Pf Γ (Force.valid w p) 512)
    (prev : Pf Γ (Previous w p a s I) (2^241))
    (part : Pf Γ (History w p I X a) (2^241))
    (hist : Pf Γ (History w p κ X s) (2^244)) : Includes Γ w p I s a := by
  intro m Δ f k q j z vq qp mem read
  have R := C.map k
  have v := carryValid k vp
  have b := pad qp (by decide : 0 ≤ 2^239)
  have rel := Previous.below R.O v vq b (Previous.map k prev)
  have sub := refineHistory R.O v vq b (carryHistory k part)
  have all := refineHistory R.O v vq b (carryHistory k hist)
  exact pad (Previous.reverse R vq (pad rel (by decide)) (pad sub (by decide))
    (pad all (by decide)) mem read) (by decide)

private theorem resolved (C : Rules Γ w) (vp : Pf Γ (Force.valid w p) 512)
    (vv : Pf Γ (Force.valid w v) 512) (pv : Pf Γ (edge w p v) (2^241))
    (table : Table Γ transition (params w κ X U B T D) H r)
    (ord : Pf Γ (ordinalFormula i) 128) (ci : Pf Γ (checkAt I i) 512)
    (old : Rows Γ w v i s U B T D 72)
    (hist : Pf Γ (History w p κ X s) (2^244))
    (read : Pf Γ (Link w p s I z) (2^244))
    (part : Pf Γ (History w p I X a) (2^241))
    (prev : Pf Γ (Previous w p a s I) (2^241))
    (hit : Pf Γ (Link w p s I y) (2^241))
    (act : Pf Γ (Link w p r a y) 0) :
    Pf Γ (StepAt w p I s z U B T D) (2^246+2^245+11000) := by
  have good := restricted C vp vv pv ord ci prev old
  have yes := transitionStep C vp table (pad part (by decide)) (pad act (by decide)) good
  have out := transferStep (wholeIncludes C vp prev part hist) C vp yes
  have eq := historyUnique C vp (pad hist (by decide)) (pad hit (by decide)) (pad read (by decide))
  exact pad (stepValue C.A vp eq out) (by decide)

private theorem vecMap (f : Fin n → Fin m) :
    f ∘ Fin.cases s (three r X κ) = Fin.cases (f s) (three (f r) (f X) (f κ)) :=
  funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl fun i => i.elim0))))

theorem Rows.map (u : Rows Γ w v i s U B T D d) (b : Force.extend f Γ Δ) :
    Rows Δ (w.map f) (f v) (f i) (f s) (f U) (f B) (f T) (f D) d :=
  fun j => u (comp b j)

attribute [local irreducible] Q5Bounds.Choice.SetForcing.Atomic.translate

private theorem checkedRow (C : Rules Γ w) (vv : Pf Γ (Force.valid w v) 512)
    (table : Table Γ transition (params w κ X U B T D) H r)
    (hist : Pf Γ (History w v κ X s) (2^240))
    (law : Pf Γ (tr v w.carrier w.order (Fin.cases s (three r X κ)) nextLaw) 0)
    (ck : Pf Γ (checkAt κ σ) 512)
    (ord : Pf Γ (ordinalFormula i) 128)
    (ci : Pf Γ (checkAt I i) 512) (hi : Pf Γ (.mem i σ) 0)
    (old : Rows Γ w v i s U B T D 72) :
    Pf Γ (RowAt w v I s U B T D) work := by
  refine pad (rowIntro (d:=2^246+2^245+25000) ?_) (by decide)
  intro m Δ f k p z vp pv read
  refine pad (proveStep (e:=2^246+2^245+24000) (C.O.map k) (2^246+2^245+11000) ?_) (by decide)
  intro l Ξ g b q vq qp no
  have kb := comp k b
  have R := C.map kb
  have hv := carryValid kb vv
  have hp := carryValid b vp
  have pv' := carryEdge b pv
  have qv := chainJoin R.O hv hp vq qp pv'
  have len := checkedMember R vq (carryCheck kb ck) (carryCheck kb ci) (pad (carry kb hi) (by decide))
  have all := refineHistory R.O hv vq (pad qv (by decide)) (carryHistory kb hist)
  have rd := carryLink b read
  have here := belowLink R.O hp vq (pad qp (by decide)) rd
  have nw := carryAt kb law
  rw [vecMap] at nw
  have low := descend (a:=nextLaw) R.O (.every .arrow) (by decide +kernel) hv vq
    (pad qv (by decide)) nw
  refine pad (readIndex (i:=g (f I)) (l:=2^246+2^245+21000) R.O vq low len ?_)
    (by decide +kernel)
  intro n' Λ h c t a y vt tq row
  have v₁ := pad vt (by decide : 0 ≤ 512)
  have S := R.map c
  have sub := refineHistory S.O (carryValid c vq) v₁ tq (carryHistory c all)
  have hit := belowLink S.O (carryValid c vq) v₁ tq (carryLink c here)
  refine pad (openFour (d:=2^246+2^245+18000) S.O v₁ row ?_) (by decide)
  intro m' Θ α e u vu ut seq prev src act
  have ce := comp c e
  have j := comp kb ce
  have L := C.map j
  have ht := carryValid e v₁
  have hu := pad vu (by decide : 0 ≤ 512)
  have hq := carryValid ce vq
  have tq' := carryEdge e tq
  have uq := chainJoin L.O hq ht hu ut tq'
  have uv := chainJoin L.O (carryValid j vv) hq hu uq (carry ce qv)
  have fu := carryHistory e sub
  have lnk := carryLink e hit
  have whole := refineHistory L.O ht hu ut fu
  have read' := belowLink L.O ht hu ut lnk
  have o := carry j ord
  rw [Order.Compose.renOrd] at o
  have ans := resolved L hu (carryValid j vv) (pad uv (by decide)) (mapTable table j)
    o (carryCheck j ci) (old.map j) (pad whole (by decide)) (pad read' (by decide))
    seq prev src act
  exact pad (no ce u hu (pad uq (by decide)) ans) (by decide)

theorem solution (C : Rules Γ w) (vv : Pf Γ (Force.valid w v) 512)
    (ready : GroundRules.Ready Γ [goodRunRule]) (ord : Pf Γ (ordinalFormula σ) 24)
    (ck : Pf Γ (checkAt κ σ) 512)
    (table : Table Γ transition (params w κ X U B T D) H r)
    (hist : Pf Γ (History w v κ X s) (2^240))
    (law : Pf Γ (tr v w.carrier w.order (Fin.cases s (three r X κ)) nextLaw) 0) :
    Pf Γ (GoodAt w v κ s U B T D) (2^247) := by
  refine pad (Rows.good (d:=work+32) (RunProof.induction ready ?_) C vv ck) (by decide)
  intro m Δ f k i I hi ci prev
  have o := carry k ord
  rw [Order.Compose.renOrd] at o
  have l := carryAt k law
  rw [vecMap] at l
  exact checkedRow (C.map k) (carryValid k vv) (mapTable table k) (carryHistory k hist) l
    (carryCheck k ck) (Order.Compose.ordinalDown o hi) (pad ci (by decide)) hi
    (before o hi prev)
end RunProof

theorem goodRun (paid : closedAtInput goodRunRule.sentence ∈ Ω) : GoodRun Ω := by
  intro n Γ α θ H u β M t y σ C R κ p X D U B T h _ v bound r s vv _ tbl hist law
  have basis := h.paid.basis
  have facts : Rules Γ ⟨C,R,α 16⟩ :=
    ⟨h.data,h.order,basis.ords.ground.equality,basis.pair,h.paid.zero,basis.unique,h.paid.checks⟩
  exact RunProof.solution facts vv (BoundedName.receipt h.scope paid) h.ordinal
    (pad h.slice.choice.input (by decide)) tbl hist law

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Power.Recode.Common
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSitePowerRun
