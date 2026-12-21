import Hub.CodeSiteNumericProject
import Hub.CodeSiteNumericBinderRows
import Hub.CodeSetFacts
import Hub.CodeSiteRankPairLive
import Hub.CodeSiteSelectorStageAssignment
import Hub.CodeJointProjectedRank
import Hub.CodeSitePowerShortCandidate
import Hub.CodeSiteRankUnionProjectionRow
import Hub.CodeSiteBuildRows
import Hub.CodeSiteRankOmegaRules
import Hub.CodeInitialHistoryEarlier
import Hub.CodeSiteNumericEmitRules
import Hub.CodeSiteNumericEmitPush
import Hub.CodeRowBinderAlignPush

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericEmitRequests
section



/-! # Arithmetic, comparison and quantifier requests -/

noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison.Index
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic CodeInduction
open YesMetaZFC.Logic FirstOrder
open Item1SchemaChallenge (sig)
open Row.MP.Witness.Reach (Base)
open Row.Rejection
open Trail (Stage)
open Strong (Pf K pad get extra carry)
open GraphKit (depth)
open MatrixEval (P E)
open MatrixEval.Coding (pair)
open MatrixEval.Table (row)
open Source.Forcing.Arithmetic.Test (pairF numeralF)
open DecoderArithmetic.Values (num)
variable {B : SortContext sig} {n m o j k d : Nat} {Γ : List (HF.Formula n)}
  {Δ : List (HF.Formula o)} {g : Fin n → Fin o} {t : Stage B m} {f : Fin m → Fin n}
  {η : Nat → Fin n} {x y z a b c R L M l v H : Fin n} {α β γ : E} {p q : P}
open Probe.Logic.Special
open Root.Proof (entryF)
variable {mode : Bool} {s : Fin n}
open Row.Rejection.Trail (done)
open Root.Proof (entryMap)
open Root.Proof.Scan
namespace Emit
variable {U Y i N : Fin n} {Q : HF.Formula n} {r : Rule}

variable {F J : HF.Formula n} {P : HF.Formula (n+1)} {e : Nat}
open Row.MP.Tag (mapPair mapLit)
open Root.Proof (entrySize)
variable {h j' r' k' u v' i' t' : Fin n}

variable {p' w o' h' i₀ : Fin n}

/-! ## Reading the shift, result index and argument list of a term row -/

section
theorem readApp {op : Nat} (A : Base Γ)
    (mid : Pf Γ (pairF o' a b) 0) (src : Pf Γ (pairF t' b y) 0)
    (keys : Pf Γ (pairF r' z h) 0)
    (head : Value Γ U η (key true) i)
    (code : Value Γ U η (MatrixEval.app op α) c)
    (eq : Pf Γ (.eq i h) (2^228)) (ev : Pf Γ (.eq c y) (2^228))
    (go : ∀ {o} {Δ : List (HF.Formula o)} {g : Fin n → Fin o}, Force.extend g Γ Δ →
      ∀ l, Pf Δ (.eq (g (η 15)) (g r')) (2^229) → Pf Δ (.eq (g (η 20)) (g z)) (2^229) →
      Value Δ (g U) (g ∘ η) α l → Pf Δ (.eq l (g a)) (2^228+2^225+2^225) → Pf Δ .bot d) :
    Pf Γ .bot (d+1188) := by
  refine Value.openBinary (op:=.pair) (α:=.var 15) (β:=.var 20) (d:=d+792) head ?_
  intro m Δ f e t v ht hv p
  have w := projectPair (A.map e) (carry e eq) p (mapPair e keys)
  have r := Order.AtRank.trans (x:=f (η 15)) (y:=t) (by decide) (A.map e).eq ht.val w.1
  have s := Order.AtRank.trans (x:=f (η 20)) (y:=v) (by decide) (A.map e).eq hv.val w.2
  refine Value.openBinary (op:=.pair) (α:=.lit 2) (β:=.bin .pair (.lit op) α)
    (d:=d+396) (code.map e) ?_
  intro o Θ g j _ _ _ next outer
  let l := Force.comp e j
  have a' := projectPair (A.map l) (carry l ev) outer (mapPair l src)
  refine next.openBinary (d:=d) ?_
  intro o' Λ k u _ t _ ht inner
  let m := Force.comp l u
  have b' := projectPair (A.map m) (carry u a'.2) inner (mapPair u (mapPair l mid))
  let q := Force.comp j u
  exact go m t (pad (carry q r) (by decide)) (pad (carry q s) (by decide)) ht b'.2

theorem readFirst (A : Base Γ) (pr : Pf Γ (pairF x w a) 0)
    (args : Value Γ U η (.bin .pair (.var 16) α) c)
    (eq : Pf Γ (.eq c a) (2^228+2^225+2^225))
    (go : ∀ {o} {Δ : List (HF.Formula o)} {g : Fin n → Fin o}, Force.extend g Γ Δ →
      ∀ l, Pf Δ (.eq (g (η 16)) (g x)) (2^229) →
      Value Δ (g U) (g ∘ η) α l → Pf Δ (.eq l (g w)) (2^228+2^225+2^225+2^225) → Pf Δ .bot d) :
    Pf Γ .bot (d+396) := by
  refine args.openBinary (d:=d) ?_
  intro m Δ f e t u ht rest inner
  have ch := projectPair (A.map e) (carry e eq) inner (mapPair e pr)
  have a' := Order.AtRank.trans (x:=f (η 16)) (y:=t) (by decide) (A.map e).eq ht.val ch.1
  exact go e u (pad a' (by decide)) rest ch.2
end

/-! ## Reading both recursive requests in an addition or multiplication emission -/

section
open private MatrixEval.RejectRoot.Numeric.Emit.double
  MatrixEval.RejectRoot.Numeric.Emit.sum MatrixEval.RejectRoot.Numeric.Emit.prod
  from Hub.RootLink
open MatrixEval.RejectRoot.Numeric

def doubleTag (mul : Bool) : Nat := if mul then 3 else 2

def doubleCode (mul : Bool) :=
  MatrixEval.RejectRoot.Numeric.Emit.double (.var 18) (.var 19)
    (if mul then MatrixEval.RejectRoot.Numeric.Emit.prod ArithmeticPath.canonical (.var 20)
     else MatrixEval.RejectRoot.Numeric.Emit.sum ArithmeticPath.canonical (.var 20))

theorem doubleRule (mul : Bool) : selected true [2,doubleTag mul] =
    .demand 0 (childKey 2 1) (.var 16) (.var 18)
      (.demand 0 (childKey 2 0) (.var 17) (.var 19)
        (.output (MatrixEval.binary (doubleTag mul) (.var 16) (.var 17)) (doubleCode mul))) := by
  cases mul <;> rfl

structure DoubleFields (Γ : List (HF.Formula n)) (U H : Fin n) (η : Nat → Fin n)
    (r x y z p r₁ w₁ o₁ h₁ r₂ w₂ o₂ h₂ p' : Fin n) (mul : Bool) : Prop where
  nx : Pf Γ (number (η 18)) 0
  ny : Pf Γ (number (η 19)) 0
  left : ChildFields Γ H r x (η 18) r₁ w₁ o₁ h₁ 2 1
  right : ChildFields Γ H r y (η 19) r₂ w₂ o₂ h₂ 2 0
  target : Pf Γ (.eq (η 20) z) (2^229)
  out : Value Γ U η (doubleCode mul) p'
  eq : Pf Γ (.eq p' p) (2^228)

variable {mul : Bool}

theorem DoubleFields.map {r p r₁ w₁ o₁ h₁ r₂ w₂ o₂ h₂ : Fin n}
    (h : DoubleFields Γ U H η r x y z p r₁ w₁ o₁ h₁ r₂ w₂ o₂ h₂ p' mul)
    (e : Force.extend g Γ Δ) :
    DoubleFields Δ (g U) (g H) (g ∘ η) (g r) (g x) (g y) (g z) (g p)
      (g r₁) (g w₁) (g o₁) (g h₁) (g r₂) (g w₂) (g o₂) (g h₂) (g p') mul :=
  ⟨(num e (h.nx.arithmetic (e:=0))).enlarge (by decide) le_rfl,
    (num e (h.ny.arithmetic (e:=0))).enlarge (by decide) le_rfl,
    h.left.map e,h.right.map e,carry e h.target,h.out.map e,carry e h.eq⟩

def DoubleUse (Γ : List (HF.Formula n)) (U H r x y z p : Fin n) (mul : Bool) (d : Nat) :=
  ∀ {o} {Δ : List (HF.Formula o)} {g : Fin n → Fin o}, Force.extend g Γ Δ →
    ∀ η r₁ w₁ o₁ h₁ r₂ w₂ o₂ h₂ p', DoubleFields Δ (g U) (g H) η (g r) (g x) (g y) (g z) (g p)
      r₁ w₁ o₁ h₁ r₂ w₂ o₂ h₂ p' mul → Pf Δ .bot d

theorem DoubleUse.map {r p : Fin n} (t : DoubleUse Γ U H r x y z p mul d) (e : Force.extend g Γ Δ) :
    DoubleUse Δ (g U) (g H) (g r) (g x) (g y) (g z) (g p) mul d := by
  intro m Θ f j
  have h := t (Force.comp e j)
  simp only [Function.comp_apply] at h
  exact h

theorem doubleRead {r p : Fin n} (A : Base Γ)
    (l : TermDemand Γ U H η 2 1 16 18) (t : TermDemand Γ U H η 2 0 17 19)
    (slots : SlotsAt Γ η x r z) (at17 : Pf Γ (.eq (η 17) y) (2^229))
    (nx : AddSeed.Pf Γ (number (η 18)) 0) (ny : AddSeed.Pf Γ (number (η 19)) 0)
    (out : Value Γ U η (doubleCode mul) p') (eq : Pf Γ (.eq p' p) (2^228))
    (go : DoubleUse Γ U H r x y z p mul d) : Pf Γ .bot (max d (2^230)+1600) := by
  refine pad (l.read (d:=max d (2^230)+800) A slots.shift slots.index ?_) (by omega)
  intro m Δ f e r₁ w₁ o₁ h₁ first
  refine (t.map e).read (x:=f y) (d:=d) (A.map e) (slots.map e).shift (carry e at17) ?_
  intro o Θ g j r₂ w₂ o₂ h₂ second
  let w := Force.comp e j
  exact go w ((g ∘ f) ∘ η) (g r₁) (g w₁) (g o₁) (g h₁) r₂ w₂ o₂ h₂ (g (f p'))
    ⟨(num w nx).enlarge (by decide) le_rfl,(num w ny).enlarge (by decide) le_rfl,
     first.map j,second,(slots.map w).target,out.map w,carry w eq⟩
end

/-! ## Inverting the two arithmetic binary emission clauses -/

section
private theorem readSecond (A : Base Γ) (pr : Pf Γ (pairF y w a) 0)
    (args : Value Γ U η (.bin .pair (.var 17) (.lit 0)) c)
    (eq : Pf Γ (.eq c a) (2^228+2^225+2^225+2^225))
    (go : ∀ {o} {Δ : List (HF.Formula o)} {g : Fin n → Fin o}, Force.extend g Γ Δ →
      Pf Δ (.eq (g (η 17)) (g y)) (2^229) → Pf Δ .bot d) :
    Pf Γ .bot (max d (2^230)+400) := by
  refine args.openBinary (d:=max d (2^230)+4) ?_
  intro m Δ f e t u ht _ inner
  have ch := projectPair (A.map e) (carry e eq) inner (mapPair e pr)
  have a' := Order.AtRank.trans (x:=f (η 17)) (y:=t) (by decide) (A.map e).eq ht.val ch.1
  let j := Force.addContext Δ (.eq (f (η 17)) (f y))
  have no := go (Force.comp e j) (get List.mem_cons_self)
  apply (a'.cut no).enlarge _ (by omega)
  simp only [K,price,depth]; decide

theorem double {p r t : Fin n} (A : Base Γ) (fixed : Least.Fixed Γ operator N U U U H)
    (mul : Bool) (_zero : Pf Γ (numeralF w 0) 0)
    (op : Pf Γ (numeralF o' (doubleTag mul)) 0) (two : Pf Γ (numeralF t' 2) 0)
    (pr1 : Pf Γ (pairF y w t) 0) (pr2 : Pf Γ (pairF x t a) 0)
    (pr3 : Pf Γ (pairF o' a b) 0) (pr4 : Pf Γ (pairF t' b c) 0)
    (rz : Pf Γ (pairF r z h) 0) (row : Pf Γ (entryF 0 H h c p) 0)
    (go : ∀ {o} {Δ : List (HF.Formula o)} {g : Fin n → Fin o}, Force.extend g Γ Δ →
      ∀ η r₁ w₁ o₁ h₁ r₂ w₂ o₂ h₂ p', DoubleFields Δ (g U) (g H) η (g r) (g x) (g y) (g z) (g p)
        r₁ w₁ o₁ h₁ r₂ w₂ o₂ h₂ p' mul → Pf Δ .bot d) :
    Pf Γ .bot (max d (2^230)+70000) := by
  have main : DoubleUse Γ U H r x y z p mul d := go
  have lab : doubleTag mul ≤ 31 := by cases mul <;> decide
  refine pad (inversion (d:=max d (2^230)+3784) A fixed true
    (.node (by decide) two pr4 (.node lab op pr3 (.done _))) (by simp) row ?_) (by omega)
  intro m Δ f e i h' rr v addr η names br
  rw [doubleRule mul,Branch] at br
  have l : TermDemand Δ (f U) (f H) η 2 1 16 18 := br.1
  have next := br.2
  rw [Branch] at next
  have r' : TermDemand Δ (f U) (f H) η 2 0 17 19 := next.1

  refine reveal (d:=max d (2^230)+3584) (A.map e) addr next.2 ?_
  intro o Θ g j _ _ _ key code out eq ev vv
  let w := Force.comp e j
  refine readApp (op:=doubleTag mul) (α:=.bin .pair (.var 16) (.bin .pair (.var 17) (.lit 0)))
    (d:=max d (2^230)+2396) (A.map w) (mapPair w pr3) (mapPair w pr4) (mapPair w rz) key code eq ev ?_
  intro o' Λ k u _ at15 at20 args arg
  let q := Force.comp w u
  refine readFirst (d:=max d (2^230)+2000) (A.map q) (mapPair q pr2) args arg ?_
  intro n' Ψ a b _ at16 rest same
  let t := Force.comp q b
  refine pad (readSecond (d:=max d (2^230)+1600) (A.map t) (mapPair t pr1) rest same ?_) (by omega)
  intro n'' Ξ c p at17
  let bp := Force.comp b p
  let u' := Force.comp u bp
  let s := Force.comp j u'
  let h := Force.comp e s
  have slots : SlotsAt Ξ (((c ∘ a) ∘ k) ∘ g ∘ η)
      (c (a (k (g (f x))))) (c (a (k (g (f r))))) (c (a (k (g (f z))))) :=
    ⟨carry p at16,carry bp at15,carry bp at20⟩
  exact doubleRead (A.map h) (l.map s) (r'.map s) slots at17 (num s names.dstA)
    (num s names.dstB) (out.map u') (carry u' vv) (main.map h)
end

/-! ## The common body projection for comparison and quantifier codes -/

section
open private MatrixEval.RejectRoot.Numeric.Emit.ex
  MatrixEval.RejectRoot.Numeric.Emit.conj from Hub.RootLink
open private shiftEntryZero from Hub.CodeSiteNumericProject
open private argEq from Hub.CodeSiteNumericProject
theorem readBody {op : Nat} (A : Base Γ) (outer : Pf Γ (pairF t' h a) 0)
    (inner : Pf Γ (pairF w u h) 0)
    (code : Value Γ U η (MatrixEval.quant op α) c) (src : Pf Γ (.eq c a) (2^228))
    (go : ∀ {o} {Δ : List (HF.Formula o)} {g : Fin n → Fin o}, Force.extend g Γ Δ →
      ∀ v, Value Δ (g U) (g ∘ η) α v → Pf Δ (.eq v (g u)) (2^228+2^225+2^225) →
      Pf Δ .bot d) : Pf Γ .bot (d+792) := by
  refine Value.openBinary (op:=.pair) (α:=.lit op) (β:=.bin .pair (.lit 0) α)
    (d:=d+396) code ?_
  intro m Δ f e t p _ val pr
  have r := projectPair (A.map e) (carry e src) pr (mapPair e outer)
  refine val.openBinary (d:=d) ?_
  intro o Θ g j _ v _ expr pair
  let l := Force.comp e j
  have ch := projectPair (A.map l) (carry j r.2) pair (mapPair j (mapPair e inner))
  exact go l v expr ch.2

def equalCode := MatrixEval.RejectRoot.Numeric.Emit.ex
  (MatrixEval.RejectRoot.Numeric.Emit.conj (.var 18) (.var 19))

def oneZero := E.bin .pair (.lit 1) (.lit 0)

theorem equalRule : selected false [3] =
    .demand 0 oneZero (.var 16) (.var 18)
      (.demand 0 oneZero (.var 17) (.var 19)
        (.output (MatrixEval.equal (E.var 16) (.var 17)) equalCode)) := rfl

structure AtOne (Γ : List (HF.Formula n)) (H x p o z h : Fin n) : Prop where
  no' : Pf Γ (number o) 0
  nz : Pf Γ (number z) 0
  nh : Pf Γ (number h) 0
  np : Pf Γ (number p) 0
  one : Pf Γ (numeralF o 1) 0
  zero : Pf Γ (numeralF z 0) 0
  pr : Pf Γ (pairF o z h) 0
  row : Pf Γ (entryF 0 H h x p) 0

theorem AtOne.map (s : AtOne Γ H x p' o' z h) (e : Force.extend g Γ Δ) :
    AtOne Δ (g H) (g x) (g p') (g o') (g z) (g h) := by
  have row := carry e s.row
  rw [entryMap] at row
  exact ⟨(num e (s.no'.arithmetic (e:=0))).enlarge (by decide) le_rfl,
    (num e (s.nz.arithmetic (e:=0))).enlarge (by decide) le_rfl,
    (num e (s.nh.arithmetic (e:=0))).enlarge (by decide) le_rfl,
    (num e (s.np.arithmetic (e:=0))).enlarge (by decide) le_rfl,
    mapLit e s.one,mapLit e s.zero,mapPair e s.pr,row⟩

def OneDemand (Γ : List (HF.Formula n)) (U H : Fin n) (η : Nat → Fin n) (j k : Nat) :=
  Observed Γ U η oneZero (.var j) (.var k) (entryF 0 H)

theorem OneDemand.map (h : OneDemand Γ U H η j k) (e : Force.extend g Γ Δ) :
    OneDemand Δ (g U) (g H) (g ∘ η) j k := Observed.demand h e

theorem OneDemand.read (s : OneDemand Γ U H η j k) (A : Base Γ)
    (nk : AddSeed.Pf Γ (number (η k)) 0) (atj : Pf Γ (.eq (η j) x) (2^229))
    (go : ∀ {o} {Δ : List (HF.Formula o)} {g : Fin n → Fin o}, Force.extend g Γ Δ →
      ∀ t z h, AtOne Δ (g H) (g x) (g (η k)) t z h → Pf Δ .bot d) :
    Pf Γ .bot (max d (2^230)+400) := by
  obtain ⟨h,u,v,key,left,right,row⟩ := s
  have l := argEq (a:=η j) (b:=u) A left.val atj
  have z := Order.AtRank.symm (x:=η k) (y:=v) (by decide) A.eq right.val
  have R := shiftEntryZero A row (pad (Order.AtRank.refl (by decide) A.eq h) (by decide))
    (pad l (by decide)) (pad z (by decide))
  refine Value.openBinary (op:=.pair) (α:=.lit 1) (β:=.lit 0)
    (d:=max d (2^230)+4) key ?_
  intro o Δ f e t w a b pair
  have F := carry e R
  rw [entryMap] at F
  let Q := entryF 0 (f H) (f h) (f x) (f (η k))
  let i := Force.addContext Δ Q
  let j := Force.comp e i
  have no := go j t w (f h)
    ⟨(a.map i).num.enlarge (by decide) le_rfl,(b.map i).num.enlarge (by decide) le_rfl,
      (key.map j).num.enlarge (by decide) le_rfl,(num j nk).enlarge (by decide) le_rfl,
      (a.map i).val,(b.map i).val,extra Q pair,get List.mem_cons_self⟩
  have small := entrySize (k:=0) (by decide) (f H) (f h) (f x) (f (η k))
  apply (F.cut no).enlarge _ (by omega)
  simp only [price,K,depth];omega
end

/-! ## Both child requests of an emitted equality at the common shift -/

section
def EqualUse (Γ : List (HF.Formula n)) (U H x y b : Fin n) (d : Nat) :=
  ∀ {o} {Δ : List (HF.Formula o)} {g : Fin n → Fin o}, Force.extend g Γ Δ →
    ∀ (η : Nat → Fin o) v o₁ z₁ h₁ o₂ z₂ h₂,
    AtOne Δ (g H) (g x) (η 18) o₁ z₁ h₁ → AtOne Δ (g H) (g y) (η 19) o₂ z₂ h₂ →
    Value Δ (g U) η equalCode v → Pf Δ (.eq v (g b)) (2^228) → Pf Δ .bot d

theorem EqualUse.map (t : EqualUse Γ U H x y b d) (e : Force.extend g Γ Δ) :
    EqualUse Δ (g U) (g H) (g x) (g y) (g b) d := by
  intro m Θ f j
  have h := t (Force.comp e j)
  simp only [Function.comp_apply] at h
  exact h

private theorem readEqual (A : Base Γ)
    (l : OneDemand Γ U H η 16 18) (r : OneDemand Γ U H η 17 19)
    (nx : AddSeed.Pf Γ (number (η 18)) 0) (ny : AddSeed.Pf Γ (number (η 19)) 0)
    (at16 : Pf Γ (.eq (η 16) x) (2^229)) (at17 : Pf Γ (.eq (η 17) y) (2^229))
    (out : Value Γ U η equalCode v) (eq : Pf Γ (.eq v b) (2^228))
    (go : EqualUse Γ U H x y b d) : Pf Γ .bot (max d (2^230)+800) := by
  refine pad (l.read (d:=max d (2^230)+400) A nx at16 ?_) (by omega)
  intro m Δ f e o₁ z₁ h₁ first
  refine (r.map e).read (d:=d) (x:=f y) (A.map e) (num e ny) (carry e at17) ?_
  intro o Θ g j o₂ z₂ h₂ second
  let w := Force.comp e j
  exact go w ((g ∘ f) ∘ η) (g (f v)) (g o₁) (g z₁) (g h₁) o₂ z₂ h₂
    (first.map j) second (out.map w) (carry w eq)

theorem equal (A : Base Γ) (fixed : Least.Fixed Γ operator N U U U H)
    (tag : Pf Γ (numeralF t' 3) 0) (_zero : Pf Γ (numeralF i₀ 0) 0)
    (outer : Pf Γ (pairF t' w a) 0) (inner : Pf Γ (pairF i₀ u w) 0)
    (args : Pf Γ (pairF x y u) 0) (row : Pf Γ (entryF 1 H z a b) 0)
    (go : ∀ {o} {Δ : List (HF.Formula o)} {g : Fin n → Fin o}, Force.extend g Γ Δ →
      ∀ (η : Nat → Fin o) v o₁ z₁ h₁ o₂ z₂ h₂,
      AtOne Δ (g H) (g x) (η 18) o₁ z₁ h₁ → AtOne Δ (g H) (g y) (η 19) o₂ z₂ h₂ →
      Value Δ (g U) η equalCode v → Pf Δ (.eq v (g b)) (2^228) → Pf Δ .bot d) :
    Pf Γ .bot (max d (2^230)+70000) := by
  have main : EqualUse Γ U H x y b d := go
  refine pad (inversion (d:=max d (2^230)+2188) A fixed false
    (.node (by decide) tag outer (.done _)) (by decide) row ?_) (by omega)
  intro m Δ f e i p r v addr η names br
  rw [equalRule,Branch] at br
  have l : OneDemand Δ (f U) (f H) η 16 18 := br.1
  have next := br.2
  rw [Branch] at next
  have r' : OneDemand Δ (f U) (f H) η 17 19 := next.1
  refine reveal (d:=max d (2^230)+1988) (A.map e) addr next.2 ?_
  intro o Θ g j _ _ _ _ code out _ eq vv
  let h := Force.comp e j
  refine readBody (op:=3) (α:=.bin .pair (.var 16) (.var 17)) (d:=max d (2^230)+1196)
    (A.map h) (mapPair h outer) (mapPair h inner) code eq ?_
  intro m' Λ k q _ p same
  refine p.openBinary (d:=max d (2^230)+800) ?_
  intro o' Ψ a s x' y' atx aty pair
  let t := Force.comp q s
  let i := Force.comp j t
  let w := Force.comp e i
  have B := A.map w
  have ch := projectPair B (carry s same) pair (mapPair s (mapPair q (mapPair h args)))
  have left := Order.AtRank.trans (x:=a (k (g (η 16)))) (y:=x') (by decide) B.eq atx.val ch.1
  have right := Order.AtRank.trans (x:=a (k (g (η 17)))) (y:=y') (by decide) B.eq aty.val ch.2
  exact readEqual B (l.map i) (r'.map i) (num i names.dstA) (num i names.dstB)
    (pad left (by decide)) (pad right (by decide)) (out.map t) (carry t vv) (main.map w)
end

/-! ## Inversion of a recursive successor emission -/

section
private theorem child {p r : Fin n} (A : Base Γ)
    (ch : TermDemand Γ U H η 1 0 16 18) (slots : SlotsAt Γ η x r z)
    (num18 : AddSeed.Pf Γ (number (η 18)) 0)
    (out : Value Γ U η succCode p') (eq : Pf Γ (.eq p' p) (2^228))
    (go : SuccUse Γ U H r x z p d) : Pf Γ .bot (max d (2^230)+800) := by
  refine ch.read (d:=d) A slots.shift slots.index ?_
  intro o Δ g e r' w i h v
  exact go e (g ∘ η) r' w i h (g p') ⟨v.nr,v.nw,v.no',v.nh,
    (num e num18).enlarge (by decide) le_rfl,v.tag,v.slotTag,v.sum,v.key,v.row,
    (slots.map e).target,out.map e,carry e eq⟩

theorem succ {p r : Fin n} (A : Base Γ) (fixed : Least.Fixed Γ operator N U U U H)
    (_zero : Pf Γ (numeralF w 0) 0) (one : Pf Γ (numeralF o' 1) 0) (two : Pf Γ (numeralF t' 2) 0)
    (pr1 : Pf Γ (pairF x w a) 0) (pr2 : Pf Γ (pairF o' a b) 0) (pr3 : Pf Γ (pairF t' b y) 0)
    (rz : Pf Γ (pairF r z h) 0) (row : Pf Γ (entryF 0 H h y p) 0)
    (go : ∀ {o} {Δ : List (HF.Formula o)} {g : Fin n → Fin o}, Force.extend g Γ Δ →
      ∀ η r' w o' h' p', SuccFields Δ (g U) (g H) η (g r) (g x) (g z) (g p) r' w o' h' p' →
      Pf Δ .bot d) :
    Pf Γ .bot (max d (2^230)+70000) := by
  have main : SuccUse Γ U H r x z p d := go
  refine pad (inversion (d:=max d (2^230)+2584) A fixed true
    (.node (by decide) two pr3 (.node (by decide) one pr2 (.done _))) (by decide) row ?_) (by omega)
  intro m Δ f e i h' rr v addr η names br
  rw [succRule,Branch] at br
  have ch : TermDemand Δ (f U) (f H) η 1 0 16 18 := br.1
  refine reveal (d:=max d (2^230)+2384) (A.map e) addr br.2 ?_
  intro o Θ g j _ _ _ key code out eq ev vv
  let w := Force.comp e j
  refine readApp (op:=1) (α:=.bin .pair (.var 16) (.lit 0)) (d:=max d (2^230)+1196)
    (A.map w) (mapPair w pr2) (mapPair w pr3) (mapPair w rz) key code eq ev ?_
  intro o' Λ k u _ at15 at20 args arg
  let q := Force.comp w u
  refine readFirst (d:=max d (2^230)+800) (A.map q) (mapPair q pr1) args arg ?_
  intro n' Ψ l v _ at16 _ _
  let t := Force.comp u v
  let s := Force.comp j t
  let h := Force.comp e s
  have slots : SlotsAt Ψ ((l ∘ k ∘ g) ∘ η) (l (k (g (f x)))) (l (k (g (f r)))) (l (k (g (f z)))) :=
    ⟨at16,carry v at15,carry v at20⟩
  exact child (A.map h) (ch.map s) slots (num s names.dstA) (out.map t) (carry t vv) (main.map h)
end

/-! ## Projection of the guarded binder and its demanded body row -/

section
open private MatrixEval.RejectRoot.Numeric.Emit.conj
  MatrixEval.RejectRoot.Numeric.Emit.ex MatrixEval.RejectRoot.Numeric.Emit.all
  MatrixEval.RejectRoot.Numeric.Emit.dom MatrixEval.RejectRoot.Numeric.Emit.arr
  from Hub.RootLink

def quantTag (all : Bool) := if all then 9 else 10

def domCode := MatrixEval.RejectRoot.Numeric.Emit.dom ArithmeticPath.canonical
def quantCode (all : Bool) :=
  if all then MatrixEval.RejectRoot.Numeric.Emit.all
    (MatrixEval.RejectRoot.Numeric.Emit.arr domCode (.var 18))
  else MatrixEval.RejectRoot.Numeric.Emit.ex
    (MatrixEval.RejectRoot.Numeric.Emit.conj domCode (.var 18))

theorem quantRule (all : Bool) : selected false [quantTag all] =
    .demand 1 (.lit 0) (.var 16) (.var 18)
      (.output (MatrixEval.quant (quantTag all) (E.var 16)) (quantCode all)) := by
  cases all <;> rfl

theorem quant (A : Base Γ) (fixed : Least.Fixed Γ operator N U U U H)
    (all : Bool) (tag : Pf Γ (numeralF t' (quantTag all)) 0) (zero : Pf Γ (numeralF z 0) 0)
    (outer : Pf Γ (pairF t' w a) 0) (inner : Pf Γ (pairF i₀ x w) 0)
    (row : Pf Γ (entryF 1 H z a b) 0)
    (go : ∀ {o} {Δ : List (HF.Formula o)} {g : Fin n → Fin o}, Force.extend g Γ Δ →
      ∀ (η : Nat → Fin o) v, Pf Δ (number (η 18)) 0 →
      Pf Δ (entryF 1 (g H) (g z) (g x) (η 18)) 0 →
      Value Δ (g U) η (quantCode all) v → Pf Δ (.eq v (g b)) (2^228) → Pf Δ .bot d) :
    Pf Γ .bot (max d (2^230)+70000) := by
  have lab : quantTag all ≤ 31 := by cases all <;> decide
  refine pad (inversion (d:=max d (2^230)+996) A fixed false
    (.node lab tag outer (.done _)) (by simp) row ?_) (by omega)
  intro m Δ f e i p r v addr η names br
  rw [quantRule all,Branch] at br
  have l : Demand Δ (f U) (f H) η 16 18 := br.1
  refine reveal (d:=max d (2^230)+796) (A.map e) addr br.2 ?_
  intro o Θ g j _ _ y _ code out _ eq vv
  let h := Force.comp e j
  refine readBody (op:=quantTag all) (α:=.var 16) (d:=max d (2^230)+4)
    (A.map h) (mapPair h outer) (mapPair h inner) code eq ?_
  intro m' Λ k q y' p same
  let t := Force.comp j q
  let w := Force.comp e t
  let B := A.map w
  have x' := Order.AtRank.trans (x:=k (g (η 16))) (y:=y') (by decide) B.eq p.val same
  have n' := Order.AtRank.refl (k:=K) (by decide) B.eq (k (g (η 18)))
  refine (l.map t).read (d:=d) (y:=k (g (η 18))) B (mapLit w zero)
    (pad x' (by decide)) (pad n' (by decide)) ?_
  intro Ψ u hit
  let j' := Force.comp q u
  exact go (Force.comp w u) ((k ∘ g) ∘ η) (k y)
    ((num (Force.comp t u) names.dstA).enlarge (by decide) le_rfl) hit
    (out.map j') (carry j' vv)
end

end Emit
end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Index
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericEmitRequests

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteWindowLabel
section




/-! # The selector labels and their two level bounds

A label belongs to the family level and is a name in the final order.
The family level sits below both the listed universe and the stage of
the selector. Assignment agreement uses the same stage and coordinate.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Transversal
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename)
open GraphKit (depth depth_and depth_ex depth_rename)
open Order.Compose (Hit Goal done small)
open Force (Pf Site get ap pad carry comp edge carryEdge carryValid)
open Decide
open Prepared.Bearing.HeadSite (expanded)
open Measure.Pinned (targetSite)
open Atoms.EqLogic (memAt carryActive)
open Foundation (carryMem)
open Power.Recode
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {B U W M δ K σ c J S : Fin n} {f : Fin n → Fin m} {w : Site n}
    {p h u v r i y z X q t : Fin n} {α : Fin 19 → Fin n} {Ω : List (HF.Formula 1)}

private theorem partsOfLabel (a : Window Γ α B δ K σ c J S)
    (ys : Pf Γ (.mem y S) 512) :
    Pf Γ (.mem y K) 537 ∧ Pf Γ (Force.named (targetSite α) y) 537 := by
  have j := (((Hit.mk a.labels (of_decide_eq_true rfl)).atSlot y).left.ap ys)
  exact ⟨j.left.pf,j.right.pf⟩

theorem Window.ofLabel (a : Window Γ α B δ K σ c J S)
    (un : Universe Γ α U W M) (ys : Pf Γ (.mem y S) 512) :
    Inside Γ (targetSite α) (α 12) y (2^243) := by
  obtain ⟨l,v⟩ := partsOfLabel a ys
  have j := Joint.Head.levelIn un.data.low a.family.small a.family.low
  exact ⟨pad (Greatest.Permutation.Diagonal.down un.data.low j l) (by decide),
    pad v (by decide)⟩

theorem Window.agreement (a : Window Γ α B δ K σ c J S)
    (e : Force.extend α (expanded (target (site Ω))) Γ) (un : Universe Γ α U W M) :
    Common.Agreement Γ (targetSite α) σ := by
  obtain ⟨region,law⟩ := Common.registered e a.stage.low un.data.high a.stage.order a.stage.below
  exact region.agreement law a.upper a.coord

theorem Window.labelLow (a : Window Γ α B δ K σ c J S)
    (ys : Pf Γ (.mem y S) 512) : Pf Γ (.mem y J) (2^121) := by
  let L := HF.Formula.mem δ c
  have i := Force.addContext Γ L
  have lt := Order.Compose.trans (Order.Compose.ordOfReg a.stage.low.reg) a.upper a.lower
  have j := Joint.Head.levelIn (a.stage.low.map i) (c:=δ)
    (get List.mem_cons_self) (a.family.low.map i)
  have l := Greatest.Permutation.Diagonal.down (a.stage.low.map i) j
    (Order.extra L (partsOfLabel a ys).1)
  exact pad (l.inlineProof lt) (by decide)

theorem Window.putLabel (a : Window Γ α B δ K σ c J S)
    (l : Pf Γ (.mem y K) d) (v : Pf Γ (Force.named (targetSite α) y) d) :
    Pf Γ (.mem y S) (d+52) := by
  have j := ((Hit.mk a.labels (of_decide_eq_true rfl)).atSlot y).right
  exact pad (ap j.pf (l.andI v (of_decide_eq_true rfl))) (by omega)

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Transversal
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteWindowLabel

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteWindowDense
section




/-! # Density in a selector window

Project the two active labels to the low stage. A single assignment
then supplies a possible hit, and separation selects the least such
index. Project the winning condition again, retaining the chosen row,
then lift it to a common extension of the original condition.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Transversal
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename)
open GraphKit (depth depth_and depth_ex depth_rename)
open Order.Compose (Hit Goal done small)
open Force (Pf Site get ap pad carry comp edge carryEdge carryValid)
open Decide
open Prepared.Bearing.HeadSite (expanded)
open Measure.Pinned (targetSite)
open Atoms.EqLogic (memAt carryActive)
open Foundation (carryMem)
open Power.Recode
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {B U W M δ K σ c J S : Fin n} {f : Fin n → Fin m} {w : Site n}
    {p h u v r i y z X q t : Fin n} {α : Fin 19 → Fin n} {Ω : List (HF.Formula 1)}

open private Listing.lower Listing.basis from Hub.CodeSiteBuildRows
open private Union.opening from Hub.CodeSiteRankUnionProjectionRow
open Source.Forcing.Realize.Selector (possibleF hitF)
private theorem jointSize (w : Site n) (p r : Fin n) :
    depth (Measure.Pinned.joint w p r) ≤ 430 := of_decide_eq_true rfl

private theorem memberSize (w : Site n) (r y X : Fin n) :
    depth (memAt w r y X) ≤ 86 := Atoms.Mem.memDepth w r y X

attribute [local irreducible] row possibleF Atoms.EqLogic.active memAt assigned hitF Force.valid edge

/-- The density continuation in original coordinates. -/
def Accept (Γ : List (HF.Formula n)) (α : Fin 19 → Fin n) (B J S σ p X : Fin n)
    (d : Nat) : Prop :=
  ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ q y r, Pf Δ (Force.valid (targetSite (f ∘ α)) q) 512 →
    Pf Δ (edge (targetSite (f ∘ α)) q (f p)) 512 →
    Inside Δ (targetSite (f ∘ α)) (f (α 12)) y (2^243) →
    Pf Δ (memAt (targetSite (f ∘ α)) q y (f X)) (2^246) →
    Pf Δ (.mem y (f J)) 0 → Pf Δ (.mem r (f J)) 0 →
    Pf Δ (Force.valid (targetSite (f ∘ α)) r) 512 →
    Pf Δ (edge (targetSite (f ∘ α)) q r) (2^239) →
    Pf Δ (row (f ∘ selectionSlots B S σ (α 14) (α 15)) y r) (2^247) → Pf Δ .bot d

theorem Accept.map (h : Accept Γ α B J S σ p X d) (i : Force.extend f Γ Δ) :
    Accept Δ (f ∘ α) (f B) (f J) (f S) (f σ) (f p) (f X) d := by
  intro k Θ g u q y r vq qp l yx ly lr vr qr row'
  apply h (comp i u) q y r vq qp l yx ly lr vr qr
  rw [selectionMap]
  rw [selectionMap] at row'
  exact row'

private theorem acceptAt (a : Window Γ α B δ K σ c J S)
    (e : Force.extend α (expanded (target (site Ω))) Γ) (un : Universe Γ α U W M)
    (go : Accept Γ α B J S σ p X d)
    (vq : Pf Γ (Force.valid (targetSite α) q) 512) (qp : Pf Γ (edge (targetSite α) q p) 512)
    (qr : Pf Γ (edge (targetSite α) q r) 512)
    (vr : Pf Γ (Force.valid (targetSite α) r) 512) (lr : Pf Γ (.mem r J) (2^108))
    (ys : Pf Γ (.mem y S) 72) (yx : Pf Γ (memAt (targetSite α) r y X) 0)
    (source : Pf Γ (row (selectionSlots B S σ (α 14) (α 15)) y r) (2^246)) :
    Pf Γ .bot (d + 2^122) := by
  let L := HF.Formula.mem y J
  let R := HF.Formula.mem r J
  have i : Force.extend id Γ (L :: R :: Γ) :=
    Atoms.EqLogic.keep fun _ h => .tail _ (.tail _ h)
  have l := a.ofLabel un (pad ys (by decide))
  have u := Listing.lower (Listing.basis e) vr vq qr yx
  have s := carry i source
  rw [rowMap] at s
  have out := go i q y r (carryValid i vq) (carryEdge i qp) (l.map i)
    (pad (carryMem i u) (by decide)) (get List.mem_cons_self)
    (get (.tail _ List.mem_cons_self)) (carryValid i vr) (pad (carryEdge i qr) (by decide))
    (pad s (by decide))
  exact pad ((out.inlineProof (Order.extra R (a.labelLow (pad ys (by decide))))).inlineProof lr)
    (by omega)

/-- A common extension of p and r suffices. We retain r itself as
the condition in the row and descend the membership test to q. -/
theorem Window.deliver (a : Window Γ α B δ K σ c J S)
    (e : Force.extend α (expanded (target (site Ω))) Γ) (un : Universe Γ α U W M)
    (go : Accept Γ α B J S σ p X d)
    (vp : Pf Γ (Force.valid (targetSite α) p) 512) (cut : LowTag.Cut Γ p c J u)
    (vr : Pf Γ (Force.valid (targetSite α) r) 512) (lr : Pf Γ (.mem r J) (2^108))
    (ru : Pf Γ (edge (targetSite α) r u) (2^239))
    (ys : Pf Γ (.mem y S) 72) (yx : Pf Γ (memAt (targetSite α) r y X) 0)
    (source : Pf Γ (row (selectionSlots B S σ (α 14) (α 15)) y r) (2^246)) :
    Pf Γ .bot (d+2^240) := by
  obtain ⟨region,law⟩ := Common.registered e a.stage.low un.data.high a.stage.order a.stage.below
  let L := HF.Formula.mem r J
  let R := edge (targetSite α) r u
  let Ξ := R :: L :: Γ
  have i : Force.extend id Γ Ξ := Atoms.EqLogic.keep fun _ h => .tail _ (.tail _ h)
  have joint := (region.map i).lift (a:=r) (Greatest.Permutation.Mixed.carryLaw i law)
    (carryValid i vp) (cut.map i).desc (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
  have answer := (joint.inlineProof (Order.extra L ru)).inlineProof lr
  have h := Hit.mk answer (jointSize ..)
  unfold Measure.Pinned.joint at h
  have k := Union.opening h
  have x := h.opened
  unfold Measure.Pinned.together at x
  have w := carry k source
  rw [rowMap,selectionMap] at w
  have out := acceptAt (q:=0) (r:=r.succ) (y:=y.succ)
    (a.map k) (comp e k) (un.map k) (go.map k)
    (pad x.left.pf (by decide)) (pad x.right.left.pf (by decide)) (pad x.right.right.pf (by decide))
    (carryValid k vr) (carry k lr) (carry k ys) (carryMem k yx) w
  exact pad (h.elim (p:=.bot) (e:=d+2^122) (done out) (of_decide_eq_true rfl)) (by omega)

/-- The only atomic reflection used for a winning hit. Both arguments
are labels from the fixed family level. -/
def Reflects (Ω : List (HF.Formula 1)) : Prop :=
  ∀ {n} {Γ : List (HF.Formula n)} {α : Fin 19 → Fin n}
    {B δ K σ c J S U W M h r y X : Fin n},
    Window Γ α B δ K σ c J S → Force.extend α (expanded (target (site Ω))) Γ →
    Universe Γ α U W M → LowTag.Cut Γ h c J r →
    Pf Γ (Force.valid (targetSite α) h) 512 → Pf Γ (Force.valid (targetSite α) r) 512 →
    Pf Γ (.mem y S) 512 → Pf Γ (.mem X S) 512 → Pf Γ (memAt (targetSite α) h y X) 96 →
    Pf Γ (memAt (targetSite α) r y X) (2^247)

private theorem winner (a : Window Γ α B δ K σ c J S)
    (e : Force.extend α (expanded (target (site Ω))) Γ) (un : Universe Γ α U W M)
    (D : Reflects Ω) (go : Accept Γ α B J S σ p X d)
    (vp : Pf Γ (Force.valid (targetSite α) p) 512) (cut : LowTag.Cut Γ p c J u)
    (vu : Pf Γ (Force.valid (targetSite α) u) 512) (lu : Pf Γ (.mem u J) 512)
    (xb : Pf Γ (memAt (targetSite α) u X B) (2^245)) (xs : Pf Γ (.mem X S) 512)
    (vh : Pf Γ (Force.valid (targetSite α) h) 512) (hu : Pf Γ (edge (targetSite α) h u) 512)
    (ys : Pf Γ (.mem y S) 72) (ix : Pf Γ (.mem i σ) 51)
    (hit : Hit Γ (hitF (α 14) (α 15) σ h i y X) 72)
    (first : Pf Γ (firstAt (α 14) (α 15) σ S u X i) 256)
    (win : LowTag.Cut Γ h c J r)
    (vr : Pf Γ (Force.valid (targetSite α) r) 512) (lr : Pf Γ (.mem r J) (2^108)) :
    Pf Γ .bot (max d (2^247)+2^241) := by
  have rel : Activity.Compare Γ (targetSite α) J h r :=
    win.compare (w:=targetSite α) un.data.high a.stage.below a.stage.order a.stage.pair
  have ru := rel (Force.sameContext Γ) u vu lu hu
  have yx := D a e un win vh vr (pad ys (by decide)) xs (hitParts (w:=targetSite α) hit).1
  let P := memAt (targetSite α) r y X
  have k := Force.addContext Γ P
  have src := (a.map k).lowRow (comp e k) (un.map k).data.high (win.map k)
    (Order.extra P vu) (Order.extra P lu) (Order.extra P vh) (Order.extra P hu)
    (Order.extra P vr) (Order.extra P ys) (Order.extra P xs) (Order.extra P ix)
    (Order.extra P xb) (hit.under P) (Order.extra P first) (fun _ => get List.mem_cons_self)
  have out := (a.map k).deliver (comp e k) (un.map k) (go.map k) (Order.extra P vp)
    (cut.map k) (Order.extra P vr) (Order.extra P lr) (Order.extra P ru)
    (Order.extra P ys) (get List.mem_cons_self) src
  apply (yx.cut out).enlarge _ (by omega)
  have b : depth P ≤ 86 := memberSize (targetSite α) r y X
  simp only [Force.K,price,depth]
  unfold P at b
  omega

theorem Window.choose (a : Window Γ α B δ K σ c J S)
    (e : Force.extend α (expanded (target (site Ω))) Γ) (un : Universe Γ α U W M)
    (D : Reflects Ω) (paid : closedAtInput possible.rule.sentence ∈ Ω)
    (least : closedAtInput firstRule.sentence ∈ Ω) (go : Accept Γ α B J S σ p X d)
    (vp : Pf Γ (Force.valid (targetSite α) p) 512) (cut : LowTag.Cut Γ p c J u)
    (vu : Pf Γ (Force.valid (targetSite α) u) 512) (lu : Pf Γ (.mem u J) 512)
    (xb : Pf Γ (memAt (targetSite α) u X B) (2^245)) (xs : Pf Γ (.mem X S) 512)
    (ix : Pf Γ (.mem i σ) (2^246))
    (found : Pf Γ (possibleF (α 14) (α 15) σ S u X i) (2^246)) :
    Pf Γ .bot (max d (2^247)+2^242) := by
  refine pad (withLeast (d:=max d (2^247)+2^241+2^112) e paid least a.coord ix found ?_) (by omega)
  intro m Δ f j v lo ready first
  refine pad (possibleOpen (w:=targetSite (f ∘ α)) (d:=max d (2^247)+2^241+2^111)
    (Q:=.bot) (of_decide_eq_true rfl) ready ?_) (by omega)
  intro l Ξ g k h y vh hu ys hit
  have b := (a.map (comp j k)).stage
  refine pad (LowTag.withProjection (w:=targetSite (g ∘ f ∘ α)) (d:=max d (2^247)+2^241)
    (X:=.bot) b.low (un.map (comp j k)).data.high b.below b.order b.pair b.law
    (pad vh (by decide)) (of_decide_eq_true rfl) ?_) (by omega)
  intro z Λ t s r win lr vr _
  have f' := carry (comp k s) first
  rw [firstAtMap] at f'
  have t' := hit.map s
  rw [hitMap] at t'
  have w := comp j (comp k s)
  exact winner (a.map w) (comp e w) (un.map w) D (go.map w)
    (carryValid w vp) (cut.map w) (carryValid w vu) (carry w lu) (carryMem w xb) (carry w xs)
    (pad (carryValid s vh) (by decide)) (pad (carryEdge s hu) (by decide)) (carry s ys)
    (carry (comp k s) lo) t' f' win vr lr

open private Listing.live from Hub.CodeSiteBuildRows


theorem Window.below (a : Window Γ α B δ K σ c J S)
    (ys : Pf Γ (.mem y S) 48) :
    Pf Γ (GraphKit.Orders.inLevelF y σ) (2^200) := by
  have yl := Order.Compose.inOfMem a.family.low.lev (partsOfLabel a (pad ys (by decide))).1
  have l := a.stage.low.below (pad a.upper (by decide))
  exact pad (Order.Compose.mono l.ground l.ordinal l.existsLevel a.lower yl) (by decide)

private theorem bothLabels (a : Window Γ α B δ K σ c J S) (un : Universe Γ α U W M)
    (xb : Pf Γ (Atoms.EqLogic.active (targetSite α) p X B) 512)
    (tx : Pf Γ (Atoms.EqLogic.active (targetSite α) p t X) 512) :
    Pf Γ (.mem X S) (2^112) ∧ Pf Γ (.mem t S) (2^112) := by
  have xk := Activity.child a.family.low a.family.inside xb
  have nx := Listing.live un.data a.family.live xb
  let P := HF.Formula.mem X K
  have j := Force.addContext Γ P
  have small : Pf (P :: Γ) P 512 := get List.mem_cons_self
  have tk := (Activity.child (a.family.low.map j) small (Order.extra P tx)).inlineProof xk
  have nt := Listing.live un.data nx tx
  exact ⟨pad (a.putLabel xk (pad nx (by decide))) (by decide),
    pad (a.putLabel tk (pad nt (by decide))) (by decide)⟩

private theorem twoSteps (a : Window Γ α B δ K σ c J S)
    (e : Force.extend α (expanded (target (site Ω))) Γ) (un : Universe Γ α U W M)
    (cut : LowTag.Cut Γ p c J u) (vu : Pf Γ (Force.valid (targetSite α) u) 512)
    (xb : Pf Γ (Atoms.EqLogic.active (targetSite α) p X B) 512)
    (tx : Pf Γ (Atoms.EqLogic.active (targetSite α) p t X) 512) :
    Pf Γ (memAt (targetSite α) u X B) (2^245) ∧
    Pf Γ (memAt (targetSite α) u t X) (2^245) := by
  have rel : Activity.Compare Γ (targetSite α) J p u :=
    cut.compare (w:=targetSite α) un.data.high a.stage.below a.stage.order a.stage.pair
  have upper := Activity.project a.stage.low rel vu a.stage.inside xb
  have mid := Activity.child a.stage.low a.stage.inside xb
  let P := HF.Formula.mem X J
  have j := Force.addContext Γ P
  have small : Pf (P :: Γ) P 512 := get List.mem_cons_self
  have lower := (Activity.project (a.stage.low.map j) (rel.map j)
    (Order.extra P vu) small (Order.extra P tx)).inlineProof mid
  exact ⟨pad (Decide.childMember (Listing.basis e) vu upper) (by decide),
    pad (Decide.childMember (Listing.basis e) vu lower) (by decide)⟩

attribute [local semireducible] hitF assigned memAt Force.valid edge
private theorem initialHit (e : Force.extend α (expanded (target (site Ω))) Γ)
    (vu : Pf Γ (Force.valid (targetSite α) u) 512)
    (tx : Pf Γ (memAt (targetSite α) u t X) (2^245)) (ts : Pf Γ (.mem t S) 48)
    (vh : Pf Γ (Force.valid (targetSite α) h) 512)
    (hu : Pf Γ (edge (targetSite α) h u) 512)
    (entry : Pf Γ (assigned (targetSite α) σ h i t) 512) :
    Pf Γ (possibleF (α 14) (α 15) σ S u X i) (2^246) := by
  have move := Listing.lower (Listing.basis e) vu vh hu tx
  have hit : Pf Γ (hitF (α 14) (α 15) σ h i t X) (2^245+32) := by
    change Pf Γ (andF (memAt (targetSite α) h t X) (assigned (targetSite α) σ h i t)) (2^245+32)
    have b : depth (memAt (targetSite α) h t X) ≤ 86 := Atoms.Mem.memDepth ..
    have c := assignedSize (targetSite α) σ h i t
    exact pad (move.andI entry (by rw [price,depth_and]; unfold Force.K; omega)) (by decide)
  exact pad (possibleIntro (w:=targetSite α) (σ:=σ) (S:=S) (X:=X) (i:=i) (d:=2^245+32)
    (pad vh (by decide)) (pad hu (by decide)) (pad ts (by decide)) hit) (by decide)

attribute [local irreducible] hitF assigned memAt Force.valid edge
private theorem project (a : Window Γ α B δ K σ c J S)
    (e : Force.extend α (expanded (target (site Ω))) Γ) (un : Universe Γ α U W M)
    (D : Reflects Ω) (paid : closedAtInput possible.rule.sentence ∈ Ω)
    (least : closedAtInput firstRule.sentence ∈ Ω)
    (R : Common.Roster Γ (targetSite α) S J σ) (go : Accept Γ α B J S σ p X d)
    (vp : Pf Γ (Force.valid (targetSite α) p) 512)
    (xb : Pf Γ (Atoms.EqLogic.active (targetSite α) p X B) 512)
    (tx : Pf Γ (Atoms.EqLogic.active (targetSite α) p t X) 512) :
    Pf Γ .bot (max d (2^247)+2^244) := by
  obtain ⟨xs,ts⟩ := bothLabels a un xb tx
  refine pad (LowTag.withProjection (w:=targetSite α) (d:=max d (2^247)+2^243)
    (X:=.bot) a.stage.low un.data.high a.stage.below a.stage.order a.stage.pair a.stage.law
    vp (of_decide_eq_true rfl) ?_) (by omega)
  intro m Δ f j u cut lu vu _
  obtain ⟨upper,lower⟩ := twoSteps (a.map j) (comp e j) (un.map j) cut vu
    (carryActive j xb) (carryActive j tx)
  let Ξ := [HF.Formula.mem (f X) (f S), .mem (f t) (f S), .mem u (f J)] ++ Δ
  have k : Force.extend id Δ Ξ := Atoms.EqLogic.keep fun _ h => List.mem_append_right _ h
  have v : Force.extend f Γ Ξ := comp (f:=f) (g:=id) j k
  have l : Pf Ξ (.mem (f X) (f S)) 512 := get List.mem_cons_self
  have r : Pf Ξ (.mem (f t) (f S)) 48 := get (.tail _ List.mem_cons_self)
  have s : Pf Ξ (.mem u (f J)) 512 := get (.tail _ (.tail _ List.mem_cons_self))
  have out : Pf Ξ .bot (max (max d (2^247)+2^242) (2^246)+2^241) := by
    refine R (d:=max d (2^247)+2^242) v (f t) u r (pad s (by decide)) (carryValid k vu) ?_
    intro l' Λ g w h i ix _ vh hu assigned'
    have path := comp v w
    have ext := comp k w
    have e' := comp e path
    have hit := initialHit (α:=g ∘ f ∘ α) e' (carryValid ext vu)
      (carryMem ext lower) (carry w r) vh hu assigned'
    exact (a.map path).choose e' (un.map path) D paid least (go.map path) (carryValid path vp)
      (cut.map ext) (carryValid ext vu) (carry w s) (carryMem ext upper) (carry w l)
      (pad ix (by decide)) hit
  refine pad (out.supplyAll le_rfl (e:=2^112) ?_) (by omega)
  intro F h
  simp only [Ξ, List.cons_append, List.nil_append, List.mem_cons] at h
  rcases h with rfl | rfl | rfl | h
  · exact carry j xs
  · exact carry j ts
  · exact pad lu (by decide)
  · exact get h

theorem Window.dense (a : Window Γ α B δ K σ c J S)
    (e : Force.extend α (expanded (target (site Ω))) Γ) (un : Universe Γ α U W M)
    (D : Reflects Ω) (paid : closedAtInput possible.rule.sentence ∈ Ω)
    (least : closedAtInput firstRule.sentence ∈ Ω)
    (R : Common.Roster Γ (targetSite α) S J σ) (go : Accept Γ α B J S σ p X d)
    (vp : Pf Γ (Force.valid (targetSite α) p) 512)
    (xb : Pf Γ (Atoms.EqLogic.active (targetSite α) p X B) (2^246))
    (tx : Pf Γ (Atoms.EqLogic.active (targetSite α) p t X) 512) :
    Pf Γ .bot (d+2^248) := by
  let P := Atoms.EqLogic.active (targetSite α) p X B
  have j := Force.addContext Γ P
  have R' : Common.Roster (P :: Γ) (targetSite α) S J σ :=
    fun k => R (comp j k)
  have out := project (a.map j) (comp e j) (un.map j) D paid least R' (go.map j)
    (Order.extra P vp) (get List.mem_cons_self) (Order.extra P tx)
  apply (xb.cut out).enlarge _ (by omega)
  have b := Atoms.EqLogic.activeDepth (targetSite α) p X B
  simp only [Force.K,price,depth]
  omega

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Transversal
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteWindowDense

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteWindowAgree
section


/-! # A common forced member makes the two winning indices equal

Disjointness identifies each competing set with the original family
member at p. The first hit from either row is therefore possible below
the other row at its original index, witnessed at p itself. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Transversal
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename)
open GraphKit (depth depth_and depth_ex depth_rename)
open Order.Compose (Hit Goal done small)
open Force (Pf Site get ap pad carry comp edge carryEdge carryValid)
open Decide
open Prepared.Bearing.HeadSite (expanded)
open Measure.Pinned (targetSite)
open Atoms.EqLogic (memAt eqAt carryActive carryEq)
open Foundation (carryMem)
open Power.Recode
open private Line.rename_and Line.rename_ex Line.rename_comp
  from Hub.ClassCost
open private Union.single from Hub.CodeSiteRankPowerEntry
open private Listing.lower Listing.basis from Hub.CodeSiteBuildRows
open Source.Forcing.Realize.Selector (hitF possibleF)
open Q5Bounds.Choice.SetForcing.Atomic (mapFive)
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {B U W M δ K σ c J S : Fin n} {f : Fin n → Fin m} {w : Site n}
    {p h u v r i j y z X Y Z x s : Fin n} {α : Fin 19 → Fin n} {Ω : List (HF.Formula 1)}
    {Q : HF.Formula n}

structure Winner (Γ : List (HF.Formula n)) (w : Site n) (B S σ y r i Y : Fin n) : Prop where
  valid : Pf Γ (Force.valid w r) 512
  point : Pf Γ (.mem y S) 512
  index : Pf Γ (.mem i σ) 48
  member : Pf Γ (.mem Y S) 512
  family : Pf Γ (memAt w r Y B) 512
  found : Pf Γ (memAt w r y Y) 512
  holds : Pf Γ (assigned w σ r i y) 512
  first : Pf Γ (firstAt w.carrier w.order σ S r Y i) 512

theorem Winner.map (h : Winner Γ w B S σ y r i Y) (e : Force.extend f Γ Δ) :
    Winner Δ (w.map f) (f B) (f S) (f σ) (f y) (f r) (f i) (f Y) := by
  have a := carry e h.holds
  have b := carry e h.first
  rw [assignedMap] at a
  rw [firstAtMap] at b
  exact ⟨carryValid e h.valid,carry e h.point,carry e h.index,carry e h.member,
    carryMem e h.family,carryMem e h.found,a,b⟩

theorem openWinner (h : Hit Γ (row (selectionSlots B S σ w.carrier w.order) y r) 8192)
    (sq : depth Q ≤ 430)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ i Y, Winner Δ (w.map f) (f B) (f S) (f σ) (f y) (f r) i Y →
      Pf Δ (rename f Q) d) : Pf Γ Q (d+8400) := by
  let A := row (selectionSlots B S σ w.carrier w.order) y r
  have j := Force.addContext Γ A
  have u : Hit (A::Γ) (row (selectionSlots B S σ w.carrier w.order) y r) 0 :=
    ⟨get List.mem_cons_self,h.size⟩
  have t : Pf (A::Γ) Q (d+150) := by
    unfold row criteria at u
    rw [Line.rename_and,Line.rename_and,Line.rename_ex,Line.rename_ex] at u
    have vr : Pf (A::Γ) (Force.valid w r) 24 := u.left.pf
    have ys : Pf (A::Γ) (.mem y S) 48 := u.right.left.pf
    refine pad (Union.single (d:=d+48) u.right.right (Order.room sq) ?_) (by omega)
    intro Δ e t' s'
    refine pad (Union.single (d:=d) t' s' ?_) (by omega)
    intro Ξ k t _
    rw [Line.rename_comp]
    simp only [Line.rename_and,Line.rename_comp,mapFive,hitMap,possibleMap,rename] at t
    have i := comp e k
    have ext := comp (f:=id) (g:=Fin.succ ∘ Fin.succ) j i
    exact go (f:=(Fin.succ ∘ Fin.succ) ∘ id) ext 1 0
      ⟨pad (carryValid i vr) (by decide),pad (carry i ys) (by decide),
      pad t.left.pf (by decide),pad t.right.left.pf (by decide),pad t.right.right.left.pf (by decide),
      pad t.right.right.right.left.left.pf (by decide),pad t.right.right.right.left.right.pf (by decide),
      pad t.right.right.right.right.pf (by decide)⟩
  exact pad (t.inlineProof h.pf) (by omega)

private theorem notEarlier (D : Foundation.Data Γ w) (vp : Pf Γ (Force.valid w p) 512)
    (v : Winner Γ w B S σ z s j Z) (ps : Pf Γ (edge w p s) 4144)
    (ys : Pf Γ (.mem y S) 512) (mark : Pf Γ (assigned w σ p i y) (2^245+512))
    (yx : Pf Γ (memAt w p y x) (2^247)) (xz : Pf Γ (eqAt w p x Z) (2^248)) :
    Pf Γ (Force.N (.mem i j)) (2^248+2000) := by
  have yy := ap (D.here.refl p y) vp
  have yz := Decide.transport D vp yy xz yx
  have hit : Pf Γ (hitF w.carrier w.order σ p i y Z) (2^248+700) := by
    have t := (done yz).leftRight (done mark)
    have d : depth (memAt w p y Z) ≤ 86 := Atoms.Mem.memDepth w p y Z
    have a := assignedSize w σ p i y
    change Pf Γ (andF (memAt w p y Z) (assigned w σ p i y)) (2^248+700)
    exact pad (t (by rw [depth_and]; omega)) (by decide)
  have ok := possibleIntro (w:=w) (d:=2^248+700) (S:=S) (σ:=σ) (i:=i) (X:=Z)
    (pad vp (by decide)) (pad ps (by decide)) (pad ys (by decide)) hit
  have h := (Hit.mk v.first (small (firstAtSize ..))).atSlot i
  simp only [rename,possibleMap] at h
  let P := HF.Formula.mem i j
  have ij : Pf (P :: Γ) (.mem i j) 0 := get List.mem_cons_self
  have bad := ap (ap (Order.extra P h.pf) ij) (Order.extra P ok)
  exact pad ((done bad).imp (of_decide_eq_true rfl)) (by decide)

attribute [local irreducible] memAt eqAt Force.valid Force.edge Atoms.EqLogic.active

private theorem identifySet (a : Window Γ α B δ K σ c J S)
    (D : Foundation.Data Γ (targetSite α)) (un : Universe Γ α U W M)
    (vp : Pf Γ (Force.valid (targetSite α) p) 512)
    (sep : Separate Γ (targetSite α) (α 12) B p)
    (xb : Pf Γ (Atoms.EqLogic.active (targetSite α) p x B) 512)
    (zx : Pf Γ (memAt (targetSite α) p z x) (2^247))
    (ps : Pf Γ (edge (targetSite α) p s) 4144)
    (v : Winner Γ (targetSite α) B S σ z s j Z) :
    Pf Γ (eqAt (targetSite α) p x Z) (2^248) := by
  have l := Joint.Head.levelIn un.data.low a.family.small a.family.low
  have ib : Inside Γ (targetSite α) (α 12) B (2^125) :=
    ⟨pad (Greatest.Permutation.Diagonal.down un.data.low l a.family.inside) (by decide),
      pad a.family.live (by decide)⟩
  have ix := ib.child un.data xb
  exact sep (Force.sameContext Γ) x Z z ⟨pad ix.low (by decide),pad ix.live (by decide)⟩
    (a.ofLabel un v.member) (a.ofLabel un v.point)
    (pad (Decide.childMember D vp xb) (by decide))
    (pad (Listing.lower D v.valid vp ps v.family) (by decide))
    zx (pad (Listing.lower D v.valid vp ps v.found) (by decide))

private theorem sameLabel (E : Order.EqEnv Γ) (D : Foundation.Data Γ w)
    (agree : Common.Agreement Γ w σ) (vp : Pf Γ (Force.valid w p) 512)
    (jr : Pf Γ (.mem j σ) 48)
    (a : Pf Γ (assigned w σ p i y) (2^245+512))
    (b : Pf Γ (assigned w σ p j z) (2^245+512))
    (ij : Pf Γ (.eq i j) (2^248+2200)) :
    Pf Γ (eqAt w p z y) (2^248+8000) := by
  let P := assigned (w.map Fin.succ) σ.succ p.succ 0 y.succ
  let ρ : Fin (n+1) → Fin n := Fin.cases i id
  let τ : Fin (n+1) → Fin n := Fin.cases j id
  have sz : depth P ≤ 96 := assignedSize ..
  have k : ∀ t, Pf Γ (.eq (ρ t) (τ t)) (2^248+2200) :=
    Fin.cases ij fun t => pad (E.refl t) (by decide)
  have m := E.substitute P (sz.trans (by decide)) ρ τ k
  simp only [P,assignedMap] at m
  have m' : Pf Γ ((assigned w σ p i y).imp (assigned w σ p j y))
      (2^248+2200+69+12*depth P) := m
  have same : Pf Γ (.eq z y) (2^248+4200) := by
    let R := assigned w σ p j y
    have e := Force.addContext Γ R
    have q := agree e (i:=j) (r:=p) (j:=z) (k:=y)
      (Order.extra R vp) (Order.extra R jr) (Order.extra R b) (get List.mem_cons_self)
    have d := (done q).imp (by
      change depth (HF.Formula.imp (assigned w σ p j y) (.eq z y)) ≤ 430
      have := assignedSize w σ p j y
      simp only [depth]
      omega)
    exact pad (ap d (ap m' a)) (by omega)
  let T := eqAt (w.map Fin.succ) p.succ z.succ 0
  let μ : Fin (n+1) → Fin n := Fin.cases z id
  let ν : Fin (n+1) → Fin n := Fin.cases y id
  have st : depth T ≤ 86 := Atoms.EqLogic.eqDepth ..
  have h : ∀ t, Pf Γ (.eq (μ t) (ν t)) (2^248+4200) :=
    Fin.cases same fun t => pad (E.refl t) (by decide)
  have l := E.substitute T (st.trans (by decide)) μ ν h
  simp only [T,Atoms.EqLogic.renEq] at l
  have l' : Pf Γ ((eqAt w p z z).imp (eqAt w p z y))
      (2^248+4200+69+12*depth T) := l
  exact pad (ap l' (ap (D.here.refl p z) vp)) (by simp only [Force.T]; omega)

theorem Window.winners (a : Window Γ α B δ K σ c J S)
    (e : Force.extend α (expanded (target (site Ω))) Γ) (un : Universe Γ α U W M)
    (vp : Pf Γ (Force.valid (targetSite α) p) 512)
    (sep : Separate Γ (targetSite α) (α 12) B p)
    (xb : Pf Γ (Atoms.EqLogic.active (targetSite α) p x B) 512)
    (yx : Pf Γ (memAt (targetSite α) p y x) (2^247))
    (pr : Pf Γ (edge (targetSite α) p r) 4144)
    (l : Winner Γ (targetSite α) B S σ y r i Y)
    (zx : Pf Γ (memAt (targetSite α) p z x) (2^247))
    (ps : Pf Γ (edge (targetSite α) p s) 4144)
    (v : Winner Γ (targetSite α) B S σ z s j Z) :
    Pf Γ (eqAt (targetSite α) p z y) (2^248+8000) := by
  have D := Listing.basis e
  have o := Union.preorderAt e
  have aa := Common.downIndex o l.valid vp (pad pr (by decide)) l.holds
  have bb := Common.downIndex o v.valid vp (pad ps (by decide)) v.holds
  have xz := identifySet a D un vp sep xb zx ps v
  have xy := identifySet a D un vp sep xb yx pr l
  have ij := notEarlier D vp v ps l.point aa yx xz
  have ji := notEarlier D vp l pr v.point bb zx xy
  have ord := Order.Compose.ordOfReg (Order.Compose.regularAt a.coord)
  obtain ⟨region,_⟩ := Common.registered e a.stage.low un.data.high a.stage.order a.stage.below
  have trich := region.env.compare
    (pad (Order.Compose.ordinalDown ord l.index) (by decide))
    (pad (Order.Compose.ordinalDown ord v.index) (by decide))
  exact sameLabel a.stage.low.ground.equality D (a.agreement e un) vp v.index aa bb
    (pad (ap (ap trich ij) ji) (by decide))

private theorem underRows (a : Window Γ α B δ K σ c J S)
    (e : Force.extend α (expanded (target (site Ω))) Γ) (un : Universe Γ α U W M)
    (vp : Pf Γ (Force.valid (targetSite α) p) 512)
    (sep : Separate Γ (targetSite α) (α 12) B p)
    (xb : Pf Γ (Atoms.EqLogic.active (targetSite α) p x B) 512)
    (yx : Pf Γ (memAt (targetSite α) p y x) (2^247))
    (pr : Pf Γ (edge (targetSite α) p r) 4144)
    (l : Hit Γ (row (selectionSlots B S σ (α 14) (α 15)) y r) 8192)
    (zx : Pf Γ (memAt (targetSite α) p z x) (2^247))
    (ps : Pf Γ (edge (targetSite α) p s) 4144)
    (v : Hit Γ (row (selectionSlots B S σ (α 14) (α 15)) z s) 8192) :
    Pf Γ (eqAt (targetSite α) p z y) (2^248+26000) := by
  refine pad (openWinner (w:=targetSite α) (Q:=eqAt (targetSite α) p z y)
    (d:=2^248+16400) l (small (Atoms.EqLogic.eqDepth ..)) ?_) (by decide)
  intro m Δ f h i Y L
  rw [Atoms.EqLogic.renEq]
  have t := v.map h
  rw [rowMap,selectionMap] at t
  refine openWinner (w:=targetSite (f ∘ α)) (d:=2^248+8000)
    (Q:=eqAt (targetSite (f ∘ α)) (f p) (f z) (f y)) t
    (small (Atoms.EqLogic.eqDepth ..)) ?_
  intro k Ξ g h' j Z R
  rw [Atoms.EqLogic.renEq]
  have ext := comp h h'
  exact (a.map ext).winners (comp e ext) (un.map ext) (carryValid ext vp)
    (sep.map ext) (carryActive ext xb) (carryMem ext yx) (carryEdge ext pr)
    (L.map h') (carryMem ext zx) (carryEdge ext ps) R

theorem Window.agree (a : Window Γ α B δ K σ c J S)
    (e : Force.extend α (expanded (target (site Ω))) Γ) (un : Universe Γ α U W M)
    (p x y z r s : Fin n)
    (vp : Pf Γ (Force.valid (targetSite α) p) 512)
    (sep : Separate Γ (targetSite α) (α 12) B p)
    (xb : Pf Γ (Atoms.EqLogic.active (targetSite α) p x B) (2^247))
    (yx : Pf Γ (memAt (targetSite α) p y x) (2^247))
    (pr : Pf Γ (edge (targetSite α) p r) 4144)
    (l : Hit Γ (row (selectionSlots B S σ (α 14) (α 15)) y r) 8192)
    (zx : Pf Γ (memAt (targetSite α) p z x) (2^247))
    (ps : Pf Γ (edge (targetSite α) p s) 4144)
    (v : Hit Γ (row (selectionSlots B S σ (α 14) (α 15)) z s) 8192) :
    Pf Γ (eqAt (targetSite α) p z y) agreementHeight := by
  let X := Atoms.EqLogic.active (targetSite α) p x B
  have i := Force.addContext Γ X
  have t := underRows (x:=x) (p:=p) (z:=z) (y:=y) (r:=r) (s:=s)
    (a.map i) (comp e i) (un.map i) (Order.extra X vp) (sep.map i)
    (get List.mem_cons_self) (Order.extra X yx) (Order.extra X pr) (l.under X)
    (Order.extra X zx) (Order.extra X ps) (v.under X)
  have g : Pf Γ (X.imp (eqAt (targetSite α) p z y)) (2^248+26002) :=
    (done t).imp (by
      change depth (X.imp (eqAt (targetSite α) p z y)) ≤ 430
      have h : depth X ≤ 86 := Atoms.EqLogic.activeDepth ..
      have k := Atoms.EqLogic.eqDepth (targetSite α) p z y
      rw [depth]
      omega)
  exact pad (ap g xb) (by decide)
end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Transversal
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteWindowAgree

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteWindowChecks
section



/-! # The two selector checks at the same window -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Transversal
open Q5Bounds.Q5.Lower
open LaverWA0
open CodeInduction CodeInduction.ForcedFinish
open Force (comp)
open Prepared.Bearing.HeadSite (expanded)
open Measure.Pinned (targetSite)
open Atoms.EqLogic (memAt)
open Power.Recode
variable {Ω : List (HF.Formula 1)}

attribute [local irreducible] row Atoms.EqLogic.active memAt

/-- The assignment property is needed only on the labels chosen for
the selector. Its rank restriction follows from the family stage. -/
def SuppliesRoster (Ω : List (HF.Formula 1)) : Prop :=
  ∀ {n} {Γ : List (HF.Formula n)} {α : Fin 19 → Fin n}
    {B δ K σ c J S U W M : Fin n},
    Window Γ α B δ K σ c J S → Force.extend α (expanded (target (site Ω))) Γ →
    Universe Γ α U W M → Common.Roster Γ (targetSite α) S J σ

theorem WindowChecks.ofRoster (D : Reflects Ω) (R : SuppliesRoster Ω)
    (paid : closedAtInput possible.rule.sentence ∈ Ω)
    (least : closedAtInput firstRule.sentence ∈ Ω) : WindowChecks Ω := by
  intro n Γ α e U W M un B δ K σ c J S a support
  refine ⟨support,?_,?_⟩
  · intro m Δ f j p X t vp xb tx d go
    have b := a.map j
    have k := comp e j
    refine b.dense (d:=d) k (un.map j) D paid least (R b k (un.map j)) ?_ vp xb tx
    intro l Ξ g i q y r vq qp inside yx ly lr vr qr source
    apply go i q y r vq qp inside yx ly lr vr qr
    rw [selectionMap]
    exact source
  · intro m Δ f j p x y z r s vp sep xb yx pr l zx ps v
    rw [selectionMap] at l v
    exact (a.map j).agree (comp e j) (un.map j) p x y z r s vp sep xb yx pr l zx ps v

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Transversal
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteWindowChecks

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteWindowDescent
section









/-! # Synchronizing low cuts and full refinements

A refinement of a projected condition first projects below the same
condition. It therefore has a low part compatible with the original
full condition. We use this twice, on opposite sides of a membership
test, with a single choice of cutoff throughout. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Transversal
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename three)
open GraphKit (depth depth_and depth_ex depth_rename)
open GraphKit.Orders (cutF dep_cut)
open Order.Compose (Hit Goal done small)
open Force (Pf Site get ap pad carry comp edge carryEdge carryValid)
open Atoms.EqLogic (eqAt memAt carryEq carryActive)
open Foundation (carryMem)
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {B U W M δ K σ c J S : Fin n} {f : Fin n → Fin m} {w : Site n}
    {p h u v r i x y z X q t b : Fin n} {α : Fin 19 → Fin n} {Ω : List (HF.Formula 1)}

open Measure.Pinned (joint together)
open Power.Recode
open Decide
open private Listing.lower from Hub.CodeSiteBuildRows
namespace Descent

structure World (Γ : List (HF.Formula n)) (w : Site n) (c J b M : Fin n) : Prop where
  area : Common.Region Γ w c J b M
  change : Order.closed n Order.Change.law ∈ Γ
  project : Order.closed n LowTag.law ∈ Γ
  data : Foundation.Data Γ w
  pre : Force.Preorder Γ w

theorem World.map (a : World Γ w c J b M) (i : Force.extend f Γ Δ) :
    World Δ (w.map f) (f c) (f J) (f b) (f M) :=
  ⟨a.area.map i,Greatest.Permutation.Mixed.carryLaw i a.change,
    DecoderArithmetic.Values.closedMap i a.project,a.data.map i,a.pre.map i⟩

theorem World.compare (a : World Γ w c J b M) (cut : LowTag.Cut Γ p c J r) :
    Activity.Compare Γ w J p r :=
  cut.compare (w:=w) a.area.hi a.area.lt a.area.table a.area.pair

private theorem lowEdge (a : World Γ w c J b M)
    (cut : LowTag.Cut Γ p c J r) (second : LowTag.Cut Γ t c J q)
    (vp : Pf Γ (Force.valid w p) 512) (vr : Pf Γ (Force.valid w r) 512)
    (tr : Pf Γ (edge w t r) 512) : Pf Γ (edge w q r) (2^240) := by
  have low := (cut.projects (w:=w) a.area.hi a.area.lt a.area.table a.area.pair vp).1
  have i := Force.addContext Γ (HF.Formula.mem r J)
  have l := a.compare second i r (carryValid i vr) (get List.mem_cons_self) (carryEdge i tr)
  exact pad (l.inlineProof low) (by decide)

private theorem joined (a : World Γ w c J b M)
    (cut : LowTag.Cut Γ p c J r) (second : LowTag.Cut Γ t c J q)
    (vp : Pf Γ (Force.valid w p) 512) (vr : Pf Γ (Force.valid w r) 512)
    (tr : Pf Γ (edge w t r) 512) (low : Pf Γ (.mem q J) (2^108)) :
    Hit Γ (joint w p q) (2^241) := by
  let P := HF.Formula.mem q J
  let E := edge w q r
  have i := Force.addContext Γ P
  have j := Force.addContext (P :: Γ) E
  have l := comp i j
  have g := (a.map l).area.lift (r:=p) (p:=r) (a:=q) (a.map l).change
    (carryValid l vp) (cut.map l).desc (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
  have e := lowEdge a cut second vp vr tr
  exact ⟨pad ((g.inlineProof (Order.extra P e)).inlineProof low) (by decide),of_decide_eq_true rfl⟩

theorem World.fork (a : World Γ w c J b M)
    (cut : LowTag.Cut Γ p c J r) (vp : Pf Γ (Force.valid w p) 512)
    (vr : Pf Γ (Force.valid w r) 512) (vt : Pf Γ (Force.valid w t) 512)
    (tr : Pf Γ (edge w t r) 512)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ q u, LowTag.Cut Δ (f t) (f c) (f J) q → Pf Δ (Force.valid (w.map f) q) 512 →
        Pf Δ (Force.valid (w.map f) u) 512 → Pf Δ (edge (w.map f) u (f p)) 512 →
        Pf Δ (edge (w.map f) u q) 512 → Pf Δ .bot d) : Pf Γ .bot (max d (2^241)+2^109) := by
  refine pad (LowTag.withProjection (w:=w) (X:=.bot) (d:=max d (2^241)+48)
    a.area.lo a.area.hi a.area.lt a.area.table a.area.pair a.project vt
    (of_decide_eq_true rfl) ?_) (by omega)
  intro m Δ f i q second low vq _
  have h := joined (a.map i) (cut.map i) second (carryValid i vp) (carryValid i vr)
    (carryEdge i tr) low
  let R := together ((w.map f).map Fin.succ) 0 (f p).succ q.succ
  have j := Order.added R Δ
  have vq' := carryValid j vq
  have g := go (comp i j) q.succ 0 (second.map j) vq'
    (pad h.opened.left.pf (by decide)) (pad h.opened.right.left.pf (by decide))
    (pad h.opened.right.right.pf (by decide))
  exact pad (h.elim (p:=.bot) (e:=d) (done g) (of_decide_eq_true rfl)) (by omega)

/-- The second child can depend on a refinement of the original condition. -/
def Matches (Γ : List (HF.Formula n)) (w : Site n) (c J x y : Fin n) : Prop :=
  ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ z r v, LowTag.Cut Δ z (f c) (f J) r →
    Pf Δ (Force.valid (w.map f) z) 512 → Pf Δ (Force.valid (w.map f) r) 512 →
    Pf Δ (Atoms.EqLogic.active (w.map f) z v (f y)) 512 → Pf Δ (eqAt (w.map f) z (f x) v) 512 →
    Pf Δ (eqAt (w.map f) r (f x) v) (2^246+2^245)

theorem Matches.map (h : Matches Γ w c J x y) (i : Force.extend f Γ Δ) :
    Matches Δ (w.map f) (f c) (f J) (f x) (f y) := fun j => h (comp i j)

/-- After the first lift the common refinement forces the membership in question. -/
def Fetch (Γ : List (HF.Formula n)) (w : Site n) (c J p t x y : Fin n) : Prop :=
  ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ q u, LowTag.Cut Δ (f t) (f c) (f J) q → Pf Δ (Force.valid (w.map f) q) 512 →
      Pf Δ (Force.valid (w.map f) u) 512 → Pf Δ (edge (w.map f) u (f p)) 512 →
      Pf Δ (edge (w.map f) u q) 512 → Pf Δ (memAt (w.map f) u (f x) (f y)) (2^245)

private theorem returnHit (a : World Γ w c J b M) (h : Matches Γ w c J x y)
    (cut : LowTag.Cut Γ t c J q) (vt : Pf Γ (Force.valid w t) 512)
    (vq : Pf Γ (Force.valid w q) 512) (vz : Pf Γ (Force.valid w z) 512)
    (zq : Pf Γ (edge w z q) (Force.T+5)) (low : Pf Γ (.mem y J) 512)
    (obs : Pf Γ (Atoms.EqLogic.active w z v y) 512) (eq : Pf Γ (eqAt w z x v) 512)
    (no : Pf Γ (notMem w t x y) 512) : Pf Γ .bot (2^246+2^245+2^241) := by
  let P := edge w z q
  have j := Force.addContext Γ P
  have g : Pf (P :: Γ) .bot (2^246+2^245+2^110) := by
    refine pad ((a.map j).fork (d:=2^246+2^245+1000) (t:=z) (cut.map j)
      (carryValid j vt) (carryValid j vq) (carryValid j vz) (get List.mem_cons_self) ?_) (by decide)
    intro k Ξ f i r u second vr vu ut ur
    have l := comp j i
    have D := a.map l
    have e := h l (f z) r (f v) second (carryValid l vz) vr (carryActive l obs) (carryEq l eq)
    have onRow := Activity.project D.area.lo (D.compare second) vr (carry l low) (carryActive l obs)
    have m := assignChild D.data vr (pad onRow (by decide)) e
    have answer := Listing.lower D.data vr vu ur m
    exact pad (denyMem vu ut (carryNotMem l no) answer) (by decide)
  apply (zq.cut g).enlarge _ (by decide)
  exact of_decide_eq_true rfl

theorem clash (a : World Γ w c J b M)
    (cut : LowTag.Cut Γ p c J r) (vp : Pf Γ (Force.valid w p) 512)
    (vr : Pf Γ (Force.valid w r) 512) (vt : Pf Γ (Force.valid w t) 512)
    (tr : Pf Γ (edge w t r) 512) (low : Pf Γ (.mem y J) 512)
    (h : Matches Γ w c J x y) (g : Fetch Γ w c J p t x y)
    (no : Pf Γ (notMem w t x y) 512) : Pf Γ .bot (2^246+2^245+2^242) := by
  refine pad (a.fork (d:=2^246+2^245+2^241+160) cut vp vr vt tr ?_) (by decide)
  intro k Ξ f i q u second vq vu up uq
  have yes := g i q u second vq vu up uq
  have self := Force.self (a.map i).data.order (pad vu (by decide))
  refine pad (Foundation.witness (k:=2^246+2^245+2^241) yes (pad vu (by decide)) self ?_) (by decide)
  intro s Θ l j z v vz zu obs eq
  have D := a.map (comp i j)
  have vq' := carryValid j vq
  have vu' := carryValid j vu
  have zq := Foundation.chain D.data (pad vq' (by decide)) (pad vu' (by decide))
    (pad vz (by decide)) zu (carryEdge j uq)
  have vt' := carryValid (comp i j) vt
  have no' := carryNotMem (comp i j) no
  exact returnHit D (h.map (comp i j)) (second.map j) vt'
    vq' vz zq (carry (comp i j) low) obs eq no'

open private Common.follow from Hub.CodeSiteRankPairLive

private theorem fromChild (a : World Γ w c J b M)
    (vp : Pf Γ (Force.valid w p) 512) (low : Pf Γ (.mem X J) 512)
    (eq : Pf Γ (eqAt w p X y) Force.T) (obs : Pf Γ (Atoms.EqLogic.active w t x X) 512) :
    Fetch Γ w c J p t x y := by
  intro m Δ f i q u second vq vu up uq
  have D := a.map i
  have projected := Activity.project D.area.lo (D.compare second) vq (carry i low) (carryActive i obs)
  have live := Common.follow D.pre vq vu uq projected
  let P := Atoms.EqLogic.active (w.map f) u (f x) (f X)
  let Q := eqAt (w.map f) (f p) (f X) (f y)
  have j := comp (Force.addContext Δ P) (Force.addContext (P :: Δ) Q)
  have v := carryValid i vp
  have g : Pf (Q :: P :: Δ) (memAt (w.map f) u (f x) (f y)) (Force.T+7) :=
    Foundation.includeChild (w:=w.map f) (p:=f p) (x:=f X) (y:=f y) (z:=f x) (D.data.map j)
    (Order.extra Q (Order.extra P v)) (Order.extra Q (Order.extra P vu))
    (Order.extra Q (Order.extra P up))
    (get List.mem_cons_self) (get (.tail _ List.mem_cons_self))
  apply ((g.impI.impI.mp live).mp (carryEq i eq)).enlarge _ (by decide)
  have h := Atoms.EqLogic.activeDepth (w.map f) u (f x) (f X)
  have s := Atoms.EqLogic.eqDepth (w.map f) (f p) (f X) (f y)
  have l : depth (memAt (w.map f) u (f x) (f y)) ≤ 86 := Atoms.Mem.memDepth ..
  simp only [P,Q,price,depth,Force.K]
  omega

def ChildMatches (Γ : List (HF.Formula n)) (w : Site n) (c J X y : Fin n) : Prop :=
  ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ s x, Pf Δ (Atoms.EqLogic.active (w.map f) s x (f X)) 512 →
      Matches Δ (w.map f) (f c) (f J) x (f y)

set_option maxHeartbeats 700000 in
private theorem atChild {s : Fin n} (a : World Γ w c J b M)
    (cut : LowTag.Cut Γ p c J r) (vp : Pf Γ (Force.valid w p) 512)
    (vr : Pf Γ (Force.valid w r) 512) (vs : Pf Γ (Force.valid w s) 512)
    (sr : Pf Γ (edge w s r) 512)
    (low : Pf Γ (.mem X J) 512) (other : Pf Γ (.mem y J) 512)
    (eq : Pf Γ (eqAt w p X y) Force.T) (obs : Pf Γ (Atoms.EqLogic.active w s x X) 512)
    (matchRows : Matches Γ w c J x y) :
    Pf Γ (memAt w s x y) (2^246+2^245+2^243) := by
  refine pad (Decide.regular (σ:=SetArithmetic.two x y) (d:=2^246+2^245+2^242+12)
    a.data vs (.mem 0 1) (by decide) ?_) (by decide)
  intro m Δ f i t vt ts no
  rw [SetArithmetic.two_map] at no
  have D := a.map i
  have tr := Foundation.chain D.data (pad (carryValid i vr) (by decide))
    (pad (carryValid i vs) (by decide)) (pad vt (by decide)) ts (carryEdge i sr)
  let L := edge (w.map f) t (f r)
  let P := Atoms.EqLogic.active (w.map f) t (f x) (f X)
  have live : Pf Δ P (2^240) :=
    Force.active_down (x:=f x) (y:=f X) D.pre (carryValid i vs) vt (pad ts (by decide)) (carryActive i obs)
  have j := comp (Force.addContext Δ L) (Force.addContext (L :: Δ) P)
  have k := comp i j
  have stage : World (P :: L :: Δ) (w.map f) (f c) (f J) (f b) (f M) := a.map k
  have vp' := carryValid k vp
  have vr' := carryValid k vr
  have eq' := carryEq k eq
  have g : Fetch (P :: L :: Δ) (w.map f) (f c) (f J) (f p) t (f x) (f y) :=
    fun j => fromChild (x:=f x) (t:=t) stage vp' (carry k low)
      eq' (get List.mem_cons_self) j
  have denial := carryNotMem (w:=w.map f) (p:=t) (x:=f x) (y:=f y) j no
  have vt' := carryValid j vt
  have bad := clash stage (cut.map k) vp' vr' vt'
    (get (.tail _ List.mem_cons_self)) (carry k other) (matchRows.map k) g denial
  apply ((bad.impI.impI.mp tr).mp live).enlarge _ (by decide)
  have l := Atoms.EqLogic.edgeDepth (w.map f) t (f r)
  have h := Atoms.EqLogic.activeDepth (w.map f) t (f x) (f X)
  simp only [P,L,price,depth,Force.K]
  omega

open Atoms.EqLogic (included)
open HeadForcing.Normal (includeVia)

theorem side (a : World Γ w c J b M)
    (cut : LowTag.Cut Γ p c J r) (vp : Pf Γ (Force.valid w p) 512)
    (vr : Pf Γ (Force.valid w r) 512) (low : Pf Γ (.mem X J) 512) (other : Pf Γ (.mem y J) 512)
    (eq : Pf Γ (eqAt w p X y) Force.T) (test : ChildMatches Γ w c J X y) :
    Pf Γ (included w r X y) (2^246+2^245+2^243+14) := by
  apply includeVia
  intro m Δ f i s x vs sr obs
  exact atChild (a.map i) (cut.map i) (carryValid i vp) (carryValid i vr) vs sr
    (carry i low) (carry i other) (carryEq i eq) obs (test i s x obs)

theorem equality (a : World Γ w c J b M) (cut : LowTag.Cut Γ p c J r)
    (vp : Pf Γ (Force.valid w p) 512) (vr : Pf Γ (Force.valid w r) 512)
    (low : Pf Γ (.mem x J) 512) (other : Pf Γ (.mem y J) 512)
    (eq : Pf Γ (eqAt w p x y) 512) (left : ChildMatches Γ w c J x y)
    (right : ChildMatches Γ w c J y x) :
    Pf Γ (eqAt w r x y) (2^246+2^245+2^243+24) := by
  have l := side a cut vp vr low other (pad eq (by decide)) left
  have h := side a cut vp vr other low (a.data.symmetry vp eq) right
  let Δ := included w r y x :: included w r x y :: Γ
  have i : Force.extend id Γ Δ := Atoms.EqLogic.keep (fun _ h => .tail _ (.tail _ h))
  have e : Pf Δ (eqAt w r x y) (2^241+30) := Atoms.EqLogic.merge
    (p:=r) (x:=x) (y:=y) (w:=w) (a.data.map i).expand (carryValid i vr)
      (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
  apply ((e.impI.impI.mp l).mp h).enlarge _ (by decide)
  have h := Atoms.EqLogic.inclDepth w r x y
  have k := Atoms.EqLogic.inclDepth w r y x
  have s := Atoms.EqLogic.eqDepth w r x y
  simp only [price,depth,Force.K]
  omega

/- The induction is on the first name. For the reverse inclusion, use
   the hypothesis on the child supplied by the membership witness. -/
def hypothesis (w : Site n) (c J x : Fin n) :=
  let s := (w.map Fin.succ).map Fin.succ
  HF.Formula.all (.all (.imp (Atoms.EqLogic.active s 0 1 x.succ.succ)
    (claim s c.succ.succ J.succ.succ 1)))

theorem matrixMap (f : Fin n → Fin m) :
    rename f (matrix w c J x y p q) =
      matrix (w.map f) (f c) (f J) (f x) (f y) (f p) (f q) := by
  simp only [matrix,Force.valid,rename,Order.Compose.renCut,Atoms.EqLogic.renEq]
  rfl

theorem claimMap (f : Fin n → Fin m) :
    rename f (claim w c J x) = claim (w.map f) (f c) (f J) (f x) := by
  simp only [claim,rename,matrixMap]
  rfl

theorem hypothesisSize (w : Site n) (c J x : Fin n) :
    depth (hypothesis w c J x) ≤ 98 := by
  let s := (w.map Fin.succ).map Fin.succ
  have h := Atoms.EqLogic.activeDepth s 0 1 x.succ.succ
  have l := claimSize s c.succ.succ J.succ.succ 1
  simp only [hypothesis,depth]
  unfold s at h l
  omega

theorem hypothesisMap (f : Fin n → Fin m) :
    rename f (hypothesis w c J x) = hypothesis (w.map f) (f c) (f J) (f x) := by
  simp only [hypothesis,rename,claimMap]
  rfl

private theorem childClaim (ih : Pf Γ (hypothesis w c J x) 0)
    (obs : Pf Γ (Atoms.EqLogic.active w p v x) 512) : Pf Γ (claim w c J v) 513 := by
  have h := (Hit.mk ih (small (hypothesisSize ..))).atSlot v
  rw [rename,rename,claimMap] at h
  have g := h.atSlot p
  rw [rename,claimMap] at g
  exact (g.ap obs).pf

private theorem specialize (a : Pf Γ (claim w c J x) d) (y p q : Fin n) :
    Hit Γ (matrix w c J x y p q) (d+6) := by
  have h := (Hit.mk a (small (claimSize ..))).atSlot y
  rw [rename,rename,matrixMap] at h
  have g := h.atSlot p
  rw [rename,matrixMap] at g
  have l := g.atSlot q
  rw [matrixMap] at l
  exact l

private theorem useClaim (a : Pf Γ (claim w c J x) 513)
    (cut : LowTag.Cut Γ p c J q) (vp : Pf Γ (Force.valid w p) 512) (vq : Pf Γ (Force.valid w q) 512)
    (low : Pf Γ (.mem x J) (2^102)) (other : Pf Γ (.mem y J) (2^102))
    (eq : Pf Γ (eqAt w p x y) Force.T) : Pf Γ (eqAt w q x y) (Force.T+1) := by
  have g := specialize a y p q
  exact ((((((g.ap low).ap other).ap vp).ap vq).ap cut.desc.pf).ap eq).pf

theorem withClaim (a : World Γ w c J b M) (test : Pf Γ (claim w c J x) 513)
    (low : Pf Γ (.mem x J) (2^102)) (other : Pf Γ (.mem y J) 512) :
    Matches Γ w c J x y := by
  intro m Δ f i z r v cut vz vr obs eq
  have h := carry i test
  rw [claimMap] at h
  have l := Activity.child (a.map i).area.lo (carry i other) obs
  exact pad (useClaim h cut vz vr (carry i low) l (pad eq (by decide))) (by decide)

private theorem symm (A : Foundation.Data Γ w) (v : Pf Γ (Force.valid w p) 512)
    (e : Pf Γ (eqAt w p x y) (Force.T+1)) : Pf Γ (eqAt w p y x) (2^245+1) := by
  have j := Force.addContext Γ (eqAt w p x y)
  have h := (A.map j).symmetry (x:=x) (y:=y) (carryValid j v) (get List.mem_cons_self)
  exact h.inlineProof e

theorem matchesBoth (a : World Γ w c J b M)
    (ih : Pf Γ (hypothesis w c J x) 0) (low : Pf Γ (.mem x J) 512)
    (other : Pf Γ (.mem y J) 512) :
    ChildMatches Γ w c J x y ∧ ChildMatches Γ w c J y x := by
  constructor
  · intro m Δ f i s u obs
    have h := carry i ih
    rw [hypothesisMap] at h
    have l := Activity.child (a.map i).area.lo (carry i low) obs
    intro m₁ Θ g j
    exact withClaim (a.map i) (childClaim h obs) l (carry i other) j
  · intro m Δ f i s u obs k Ξ g j z r v cut vz vr live eq
    have h := carry (comp i j) ih
    rw [hypothesisMap] at h
    have l := Activity.child (a.map i).area.lo (carry i other) obs
    have D := a.map (comp i j)
    have t := Activity.child D.area.lo (carry (comp i j) low) live
    have e := useClaim (childClaim h live) cut vz vr t (carry j l) (D.data.symmetry vz eq)
    exact pad (symm D.data vr e) (by decide)

private theorem proveMatrix (a : World Γ w c J b M) (ih : Pf Γ (hypothesis w c J x) 0)
    (y p q : Fin n) : Goal Γ (matrix w c J x y p q) (2^246+2^245+2^243+36) := by
  let Δ := eqAt w p x y :: cutF p c q :: Force.valid w q :: Force.valid w p ::
    HF.Formula.mem y J :: HF.Formula.mem x J :: Γ
  have i : Force.extend id Γ Δ := Atoms.EqLogic.keep fun _ h =>
    .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ h)))))
  have D : World Δ w c J b M := a.map i
  have p₁ : Pf Δ (Force.valid w p) 512 := get (.tail _ (.tail _ (.tail _ List.mem_cons_self)))
  have p₂ : Pf Δ (Force.valid w q) 512 := get (.tail _ (.tail _ List.mem_cons_self))
  have h : LowTag.Cut Δ p c J q := ⟨D.area.lo,⟨get (.tail _ List.mem_cons_self),
    small (dep_cut ..)⟩,LowTag.proveAll D.area.lo.ground D.project⟩
  have low : Pf Δ (.mem x J) 512 :=
    get (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self)))))
  have other : Pf Δ (.mem y J) 512 :=
    get (.tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self))))
  have ih' : Pf Δ (hypothesis w c J x) 0 := ih.weaken (fun _ h =>
    .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ h))))))
  obtain ⟨l,r⟩ := matchesBoth D ih' low other
  have u := equality D h p₁ p₂ low other (get List.mem_cons_self) l r
  exact (done u).imp.imp.imp.imp.imp.imp

private theorem step (a : World Γ w c J b M) (ih : Pf Γ (hypothesis w c J x) 0) :
    Pf Γ (claim w c J x) (2^246+2^245+2^243+48) := by
  have i : Force.extend Fin.succ Γ (Γ.map (rename Fin.succ)) :=
    fun _ h => List.mem_map_of_mem h
  have j : Force.extend Fin.succ (Γ.map (rename Fin.succ))
      ((Γ.map (rename Fin.succ)).map (rename Fin.succ)) :=
    fun _ h => List.mem_map_of_mem h
  have k : Force.extend Fin.succ ((Γ.map (rename Fin.succ)).map (rename Fin.succ))
      (((Γ.map (rename Fin.succ)).map (rename Fin.succ)).map (rename Fin.succ)) :=
    fun _ h => List.mem_map_of_mem h
  have l := comp (comp i j) k
  have t := carry l ih
  rw [hypothesisMap] at t
  have g : Goal Γ (claim w c J x) (2^246+2^245+2^243+48) :=
    (proveMatrix (a.map l) t 2 1 0).all.all.all
  exact g (small (claimSize ..))

open Foundation.Chain (box activeProgress ofOrdinary)
open Line.Ground (inductionF progressiveF beforeF)
open private Line.rename_and from Hub.ClassCost

private theorem progress (a : World Γ w c J b M) :
    Pf Γ (activeProgress w (test w c J)) (2^246+2^245+2^243+54) := by
  have h : Foundation.Chain.children w (test w c J) = hypothesis (w.map Fin.succ) c.succ J.succ 0 := by
    rw [Foundation.Chain.children,Foundation.Chain.eval,test,claimMap]
    rfl
  rw [activeProgress,h]
  let P := hypothesis (w.map Fin.succ) c.succ J.succ 0
  have i := Order.added P Γ
  have g := step (x:=0) (a.map i) (get List.mem_cons_self)
  have u := hypothesisSize (w.map Fin.succ) c.succ J.succ 0
  have v := testSize w c J
  have z : Goal Γ (.all (.imp P (test w c J))) (2^246+2^245+2^243+54) :=
    (done g).imp.all
  exact z (by simp only [P,depth]; omega)

private theorem ordinary (h : GroundRules.Ready Γ [descentRule]) (w : Site n) (c J : Fin n) :
    Pf Γ (inductionF (box (box (test w c J)))) 10 := by
  let σ : Fin 5 → Fin n := Fin.cases w.carrier (Fin.cases w.order (three w.names c J))
  have u := h.induct (P:=box (box (test (n:=5) ⟨0,1,2⟩ 3 4)))
    (a:=by decide) (s:=boxSize ..) List.mem_cons_self σ
  simp only [inductionF,progressiveF,beforeF,box,test,Line.rename_and,rename,claimMap] at u ⊢
  exact u

theorem proofAt (a : World Γ w c J b M) (h : GroundRules.Ready Γ [descentRule]) (x : Fin n) :
    Pf Γ (claim w c J x) (2^246+2^245+2^243+57) := by
  have k := ofOrdinary (s:=w) a.area.lo.ground.equality ((testSize w c J).trans (by decide))
    (ordinary h w c J)
  have t := ap k (progress a)
  have s : depth (.all (test w c J)) ≤ 430 := by
    rw [depth]; have := testSize w c J; omega
  have g := (Hit.mk t s).atSlot x
  rw [test,claimMap] at g
  exact g.pf

private theorem membership (a : World Γ w c J b M)
    (cut : LowTag.Cut Γ p c J r) (vp : Pf Γ (Force.valid w p) 512) (vr : Pf Γ (Force.valid w r) 512)
    (test : Pf Γ (claim w c J x) 513)
    (low : Pf Γ (.mem x J) 512) (other : Pf Γ (.mem y J) 512)
    (yes : Pf Γ (memAt w p x y) 96) :
    Pf Γ (memAt w r x y) (2^246+2^245+2^242+16) := by
  have g : Matches Γ w c J x y := withClaim a test (pad low (by decide)) other
  refine pad (Decide.regular (σ:=SetArithmetic.two x y) (d:=2^246+2^245+2^242)
    a.data vr (.mem 0 1) (by decide) ?_) (by decide)
  intro m Δ f i t vt tr no
  rw [SetArithmetic.two_map] at no
  refine clash (a.map i) (cut.map i) (carryValid i vp) (carryValid i vr) vt tr
    (carry i other) (g.map i) ?_ no
  intro k Ξ l j q u _ _ vu up _
  have z := comp i j
  have vp' := carryValid z vp
  have yes' := carryMem z yes
  exact pad (Listing.lower (a.data.map z) vp' vu up yes') (by decide)

theorem projectMember (a : World Γ w c J b M) (paid : GroundRules.Ready Γ [descentRule])
    (cut : LowTag.Cut Γ p c J r) (vp : Pf Γ (Force.valid w p) 512) (vr : Pf Γ (Force.valid w r) 512)
    (low : Pf Γ (.mem x J) (2^121)) (other : Pf Γ (.mem y J) (2^121))
    (yes : Pf Γ (memAt w p x y) 96) :
    Pf Γ (memAt w r x y) (2^247) := by
  let Δ := claim w c J x :: HF.Formula.mem x J :: HF.Formula.mem y J :: Γ
  have i : Force.extend id Γ Δ := Atoms.EqLogic.keep fun _ h => .tail _ (.tail _ (.tail _ h))
  have t := proofAt a paid x
  have b : Pf Δ (memAt w r x y) (2^246+2^245+2^242+16) :=
    membership (x:=x) (y:=y) (a.map i) (cut.map i) (carryValid i vp) (carryValid i vr)
    (get List.mem_cons_self) (get (.tail _ List.mem_cons_self))
    (get (.tail _ (.tail _ List.mem_cons_self))) (carryMem i yes)
  apply (((b.impI.impI.impI.mp other).mp low).mp t).enlarge _ (by decide)
  have u := claimSize w c J x
  have h : depth (memAt w r x y) ≤ 86 := Atoms.Mem.memDepth ..
  simp only [price,depth,Force.K]
  omega

end Descent

open Prepared.Bearing.HeadSite (expanded)
open Measure.Pinned (targetSite)
open private Listing.basis from Hub.CodeSiteBuildRows

/-- Atomic membership of labels only needs the part of a condition
below the window cutoff. -/
theorem Window.reflect (a : Window Γ α B δ K σ c J S)
    (e : Force.extend α (expanded (target (site Ω))) Γ)
    (un : Universe Γ α U W M) (cut : LowTag.Cut Γ h c J r)
    (vh : Pf Γ (Force.valid (targetSite α) h) 512) (vr : Pf Γ (Force.valid (targetSite α) r) 512)
    (ys : Pf Γ (.mem y S) 512) (xs : Pf Γ (.mem X S) 512)
    (yx : Pf Γ (memAt (targetSite α) h y X) 96)
    (paid : closedAtInput descentRule.sentence ∈ Ω) :
    Pf Γ (memAt (targetSite α) r y X) (2^247) := by
  obtain ⟨area,change⟩ := Common.registered e a.stage.low un.data.high a.stage.order a.stage.below
  have D : Descent.World Γ (targetSite α) c J (α 11) M :=
    ⟨area,change,a.stage.law,Listing.basis e,Union.preorderAt e⟩
  exact Descent.projectMember D (BoundedName.receipt e paid) cut vh vr
    (a.labelLow ys) (a.labelLow xs) yx

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Transversal
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteWindowDescent

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteWindowFunded
section




/-! # Registered descent and least-index selection at the same site -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Transversal
open Q5Bounds.Q5.Lower
open LaverWA0
open CodeInduction CodeInduction.ForcedFinish
variable {Ω : List (HF.Formula 1)}

theorem reflected (paid : closedAtInput descentRule.sentence ∈ Ω) : Reflects Ω := by
  intro n Γ α B δ K σ c J S U W M h r y X a e un cut vh vr ys xs yx
  exact a.reflect e un cut vh vr ys xs yx paid

theorem windowsWithRoster {ps : List (HF.Formula 5)}
    (R : SuppliesRoster (Funded.inputs ps)) : WindowChecks (Funded.inputs ps) :=
  WindowChecks.ofRoster (reflected Funded.windowDescent) R
    Funded.possiblePaid Funded.firstPossible

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Transversal
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteWindowFunded

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteWindow
section



/-! # Choice at the funded site

The assignment extension uses only labels from the fixed family
stage. The descent induction is registered with the two least-index
rules, so the two selector checks work for every predicate list.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Transversal
open Q5Bounds.Q5.Lower
open LaverWA0
open CodeInduction CodeInduction.ForcedFinish
open Power.Recode
variable {Ω : List (HF.Formula 1)}

theorem roster : SuppliesRoster Ω := by
  intro n Γ α B δ K σ c J S U W M a e un
  have region := (Common.registered e a.stage.low un.data.high a.stage.order a.stage.below).1
  intro m d Δ f i
  exact region.roster (u:=S) a.coord a.upper a.stage.zero
    (fun k _ mem => (a.map k).below mem) (d:=d) i

theorem windows {ps : List (HF.Formula 5)} : WindowChecks (Funded.inputs ps) :=
  windowsWithRoster roster

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Transversal
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteWindow

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericPureBase
section





/-! # Alignment of emitted indices with objects on the assignment stack -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Truth
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic CodeInduction
open SetArithmetic (rename three)
open Strong (Pf K pad carry ap get extra fit room)
open Source.Forcing.Arithmetic.Test (pairF numeralF)
open GraphKit (depth depth_rename depth_and depth_ex)
open Search.Reflection.Operation.Forward.Joint (adjoinF)
open Row.MP.Witness.Reach (Base)
open Row.MP (sat satDepth satMap)
open Row.Rejection.Trail (Fits done)
open HistoryAgreement.Graph (Ground)
open private Line.rename_number Line.rename_num Line.rename_pair
  from Hub.ClassCost
variable {n m d k : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {g : Fin n → Fin m} {N H U D a b u v w t i j x y z o p q σ : Fin n}
  {G : HF.Formula 1} {s : Fin 6 → Fin n} {Λ : List (HF.Formula 0)}

open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open Source.Forcing.Arithmetic.Test (tagged)
open GuardRewrite (Bi)
open Row.MP.Tag (mapPair mapTag mapLit)
open Row.Rejection.Term (tripleMap)
open Least (someIn)
variable {τ T h c l r R Y Z : Fin n}

open MatrixEval (E)
open Index.Emit (Value)
open Q5Bounds.Choice.Relativize (rel)
open private MatrixEval.RejectRoot.Numeric.Emit.pure
  MatrixEval.RejectRoot.Numeric.Emit.shift
  from Hub.RootLink
variable {η : Nat → Fin n} {ρ : Fin k → E} {μ : Fin k → Fin n}
  {α β : E} {e : Nat}

def Aligned (Γ : List (HF.Formula n)) (U T τ : Fin n)
    (η : Nat → Fin n) (ρ : Fin k → E) (μ : Fin k → Fin n) (d : Nat) :=
  ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ i j, Value Δ (f U) (f ∘ η) (ρ i) j →
    Pf Δ (variableValue (f U) (f T) (f τ) j (f (μ i))) d

theorem Aligned.map (a : Aligned Γ U T τ η ρ μ d) (e : Force.extend g Γ Δ) :
    Aligned Δ (g U) (g T) (g τ) (g ∘ η) ρ (g ∘ μ) d :=
  fun i => a (Force.comp e i)

theorem Aligned.raise (a : Aligned Γ U T τ η ρ μ d) (h : d ≤ e) :
    Aligned Γ U T τ η ρ μ e := fun r i j v => pad (a r i j v) h

open private Least.liveNum from Hub.CodeSiteNumericEmitRules

theorem valueOfTriple (B : Tag.Supplied Γ G s Λ)
    (nc : Pf Γ (number c) 0) (tag : Pf Γ (tagged 0 c i) 0)
    (t : Pf Γ (tripleF (s 4) c τ y) d) :
    Pf Γ (variableValue (s 2) (s 4) τ i y) (d+3200) := by
  let P := tripleF (s 4) c τ y
  have out := valueIntro (pad (extra P (Least.liveNum B.ground nc)) (by decide))
    (pad (extra P nc) (by decide)) (pad (extra P tag) (by decide))
    (pad (get (Γ:=P::Γ) (d:=0) List.mem_cons_self) (by decide))
  exact out.inlineProof t

end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Truth
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericPureBase
