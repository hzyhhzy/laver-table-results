import Hub.CodeRowUnaryCounter29
import Hub.CodeSiteComparisonDeny
import Hub.CodeSiteNumericLeastBase
import Hub.CodeSitePositiveNumeric
import Hub.CodeRowLogicSpecialDiv
import Hub.CodeDecoderMonotoneRows
import Hub.CodeRowDecoderWitness
import Hub.CodeRowUnaryLookupTag
import Hub.CodeRowUnaryLookupBase
import Hub.CodeSiteTagReport
import Hub.CodeRowFlagLow
import Hub.CodeRowReportRequest
import Hub.CodeRowLogicVacuous
import Hub.CodeRowBinderAlignPush
import Hub.CodeDecoderReachOpen

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericEmitRules
section




/-! # Positive closure obligations for the translation table

A demand assumes a positive row, while an output supplies one. Only the
scanner surrounds outputs by a size guard. The positive rules use the
witnesses for the arithmetic expressions, without referring to scanner
stages, table limits or residue selectors. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison.Index
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic CodeInduction
open YesMetaZFC.Logic FirstOrder
open Item1SchemaChallenge (sig)
open SetArithmetic (rename)
open Row.MP.Witness.Reach (Base)
open Row.Rejection
open Row.Rejection.Probe.Calc (Tree avoids)
open Trail (Fits Stage Small)
open Row.Rejection.Flag (Register)
open Strong (Pf K pad get ap extra carry)
open GraphKit (depth depth_rename)
open MatrixEval (P E)
open MatrixEval.Coding (pair)
open MatrixEval.Table (row)
open Source.Forcing.Arithmetic.Test (pairF numeralF)
open DecoderArithmetic.Values (num)
open private Line.rename_plus Line.rename_num Line.rename_pair Line.rename_comp
  from Hub.ClassCost
variable {B : SortContext sig} {n m o j k d : Nat} {Γ : List (HF.Formula n)}
  {Δ : List (HF.Formula o)} {g : Fin n → Fin o} {t : Stage B m} {f : Fin m → Fin n}
  {η : Nat → Fin n} {x y z a b c R L M l v H : Fin n} {α β γ : E} {p q : P}
open Probe.Logic.Special
open Root.Proof (entryF)
variable {mode : Bool} {s : Fin n}

namespace Emit
inductive Rule
  | both (l r : Rule)
  | demand (j : Nat) (h a b : E) (rest : Rule)
  | output (a b : E)

def width (term : Bool) := if term then 20 else 19
def key (term : Bool) : E := if term then pair (E.var 15) (.var 20) else .lit 0
def prefixAt (term : Bool) : E := if term then .var 15 else .lit 0
def tag (term : Bool) := if term then 0 else 1

def test (m : Bool) : Rule → P
  | .both l r => .both (test m l) (test m r)
  | .demand j h a b rest => .imp (MatrixEval.Table.row j h a b) (test m rest)
  | .output a b => .imp (.lt (MatrixEval.Table.plus (MatrixEval.Table.plus (prefixAt m) a) b)
      (.var 14)) (MatrixEval.Table.row (tag m) (key m) a b)

def cost : Rule → Nat
  | .both l r => max (cost l) (cost r) + 24
  | .demand _ _ _ _ rest => max (cost rest) (2^239+24000) + 6 + 3*2^225
  | .output _ _ => 2^239+2^231

def checkedAt (m : Bool) : Rule → Bool
  | .both l r => checkedAt m l && checkedAt m r
  | .demand j h a b rest => decide (j ≤ 1 ∧ Cheap (width m) h ∧ Cheap (width m) a ∧
      Cheap (width m) b) && checkedAt m rest
  | .output a b => decide (Cheap (width m) a ∧ Cheap (width m) b)

def Closed : {n : Nat} → List (HF.Formula n) → Fin n → (Nat → Fin n) → Bool → Rule → Prop
  | _, Γ, H, η, m, .both l r => Closed Γ H η m l ∧ Closed Γ H η m r
  | n, Γ, H, η, m, .demand j h a b rest =>
    ∀ {o} {Δ : List (HF.Formula o)} {g : Fin n → Fin o}, Force.extend g Γ Δ →
      ∀ x y z, Eval Δ (g ∘ η) h x → Eval Δ (g ∘ η) a y → Eval Δ (g ∘ η) b z →
        Pf Δ (entryF j (g H) x y z) 0 → Closed Δ (g H) (g ∘ η) m rest
  | n, Γ, H, η, m, .output a b =>
    ∀ {o} {Δ : List (HF.Formula o)} {g : Fin n → Fin o}, Force.extend g Γ Δ →
      ∀ x y z, Eval Δ (g ∘ η) (key m) x → Eval Δ (g ∘ η) a y → Eval Δ (g ∘ η) b z →
        Pf Δ (entryF (tag m) (g H) x y z) (2^239)

open private MatrixEval.RejectRoot.Numeric.Emit.low
  MatrixEval.RejectRoot.Numeric.Emit.arr
  MatrixEval.RejectRoot.Numeric.Emit.neg
  MatrixEval.RejectRoot.Numeric.Emit.conj
  MatrixEval.RejectRoot.Numeric.Emit.all
  MatrixEval.RejectRoot.Numeric.Emit.ex
  MatrixEval.RejectRoot.Numeric.Emit.eq
  MatrixEval.RejectRoot.Numeric.Emit.bi
  MatrixEval.RejectRoot.Numeric.Emit.double
  MatrixEval.RejectRoot.Numeric.Emit.dom
  MatrixEval.RejectRoot.Numeric.Emit.base
  MatrixEval.RejectRoot.Numeric.Emit.sum
  MatrixEval.RejectRoot.Numeric.Emit.prod
  MatrixEval.RejectRoot.Numeric.Emit.unary
  from Hub.RootLink
open MatrixEval.RejectRoot.Numeric
open MatrixEval (bvar op quant equal binary)

def terms : Rule :=
  let S := ArithmeticPath.canonical
  let d := E.var 15
  let x := E.var 16
  let y := E.var 17
  let a := E.var 18
  let b := E.var 19
  let z := E.var 20
  let k := E.lit 0
  let i := E.lit 1
  let j := E.lit 2
  .both (.output (bvar x) (MatrixEval.RejectRoot.Numeric.Emit.eq z (MatrixEval.Table.plus x d))) <|
  .both (.output (MatrixEval.zero E) (MatrixEval.RejectRoot.Numeric.Emit.base S z)) <|
  .both (.demand 0 (pair (MatrixEval.Table.plus d i) k) x a
    (.output (MatrixEval.succ x) (MatrixEval.RejectRoot.Numeric.Emit.unary S z a))) <|
  .demand 0 (pair (MatrixEval.Table.plus d j) i) x a <|
  .demand 0 (pair (MatrixEval.Table.plus d j) k) y b <|
  .both (.output (binary 2 x y) (MatrixEval.RejectRoot.Numeric.Emit.double a b (MatrixEval.RejectRoot.Numeric.Emit.sum S z)))
    (.output (binary 3 x y) (MatrixEval.RejectRoot.Numeric.Emit.double a b (MatrixEval.RejectRoot.Numeric.Emit.prod S z)))

def formulas : Rule :=
  let S := ArithmeticPath.canonical
  let x := E.var 16
  let y := E.var 17
  let a := E.var 18
  let b := E.var 19
  let k := E.lit 0
  let i := E.lit 1
  let ex' := MatrixEval.RejectRoot.Numeric.Emit.ex
  let all' := MatrixEval.RejectRoot.Numeric.Emit.all
  .both (.output (pair k k) MatrixEval.RejectRoot.Numeric.Emit.low) <|
  .both (.output (pair i k) (MatrixEval.RejectRoot.Numeric.Emit.arr MatrixEval.RejectRoot.Numeric.Emit.low MatrixEval.RejectRoot.Numeric.Emit.low)) <|
  .both (.demand 0 (pair i k) x a (.demand 0 (pair i k) y b
    (.output (equal x y) (ex' (MatrixEval.RejectRoot.Numeric.Emit.conj a b))))) <|
  .both (.demand 1 k x a (.output (pair (E.lit 4) x) (MatrixEval.RejectRoot.Numeric.Emit.neg a))) <|
  .both (.demand 1 k x a <| .demand 1 k y b <|
    .both (.output (op 5 x y) (MatrixEval.RejectRoot.Numeric.Emit.bi 5 a b)) <|
    .both (.output (op 6 x y) (MatrixEval.RejectRoot.Numeric.Emit.bi 6 a b)) <|
    .both (.output (op 7 x y) (MatrixEval.RejectRoot.Numeric.Emit.bi 7 a b)) (.output (op 8 x y) (MatrixEval.RejectRoot.Numeric.Emit.bi 8 a b))) <|
  .demand 1 k x a <|
  .both (.output (quant 9 x) (all' (MatrixEval.RejectRoot.Numeric.Emit.arr (MatrixEval.RejectRoot.Numeric.Emit.dom S) a)))
    (.output (quant 10 x) (ex' (MatrixEval.RejectRoot.Numeric.Emit.conj (MatrixEval.RejectRoot.Numeric.Emit.dom S) a)))

def conditions := P.lt (.var 20) (.lit 2)
def termCheck := P.all 20 (.imp conditions (test true terms))
theorem shape : compat = P.all 15 (Stage.loop4 (.both termCheck (test false formulas))) := rfl

set_option maxHeartbeats 960000 in
theorem termsChecked : checkedAt true terms = true ∧ cost terms ≤ 2^240 := by decide +kernel
set_option maxHeartbeats 960000 in
theorem formulasChecked : checkedAt false formulas = true ∧ cost formulas ≤ 2^240 := by decide +kernel

end Emit

def EmissionClosed (Γ : List (HF.Formula n)) (H : Fin n) : Prop :=
  ∀ {m} {Δ : List (HF.Formula m)} {g : Fin n → Fin m}, Force.extend g Γ Δ →
    ∀ (η : Nat → Fin m) (mode : Bool),
      (∀ j, 15 ≤ j → j ≤ Emit.width mode → AddSeed.Pf Δ (number (η j)) 0) →
      (mode = true → ∃ t, AddSeed.Pf Δ (numeralF t 2) 0 ∧ AddSeed.Pf Δ (.mem (η 20) t) 0) →
      Emit.Closed Δ (g H) η mode (if mode then Emit.terms else Emit.formulas)

end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Index
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericEmitRules

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericEmitFrame
section


/-! # The radius of a translated row

For a term the first argument of the row is a pair. The scan tests only
the depth against the inner radius R. The second component is below two,
so strict growth on both sides puts the pair below the actual radius
J(R,2). For formulas the first argument is zero. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison.Index
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic CodeInduction
open YesMetaZFC.Logic FirstOrder
open Item1SchemaChallenge (sig)
open SetArithmetic (rename)
open Row.MP.Witness.Reach (Base)
open Row.Rejection
open Row.Rejection.Probe.Calc (Tree avoids)
open Trail (Fits Stage Small)
open Row.Rejection.Flag (Register)
open Strong (Pf K pad get ap extra carry)
open GraphKit (depth depth_rename)
open MatrixEval (P E)
open MatrixEval.Coding (pair)
open MatrixEval.Table (row)
open Source.Forcing.Arithmetic.Test (pairF numeralF)
open DecoderArithmetic.Values (num)
open private Line.rename_plus Line.rename_num Line.rename_pair Line.rename_comp
  from Hub.ClassCost
variable {B : SortContext sig} {n m o j k d : Nat} {Γ : List (HF.Formula n)}
  {Δ : List (HF.Formula o)} {g : Fin n → Fin o} {t : Stage B m} {f : Fin m → Fin n}
  {η : Nat → Fin n} {x y z a b c R L M l v H : Fin n} {α β γ : E} {p q : P}
open Probe.Logic.Special
open Root.Proof (entryF)
variable {mode : Bool} {s : Fin n}
namespace Emit
variable {T : Fin n}

structure Data (Γ : List (HF.Formula n)) (H : Fin n) (t : Stage B m) (f : Fin m → Fin n)
    (L R T s l M c v : Fin n) : Prop where
  A : Base Γ
  sheet : Sheet Γ Root.member (fun _ => H) T l M c v
  window : Window Γ L T l M c
  limit : t.Limit f L
  radius : Register t f 14 R
  len : Register t f 2 l
  value : Register t f 3 c
  factor : Register t f 4 M
  nr : AddSeed.Pf Γ (number R) 0
  ns : AddSeed.Pf Γ (number s) 0
  two : AddSeed.Pf Γ (numeralF s 2) 0
  pair : AddSeed.Pf Γ (pairF R s T) 0
  lt : AddSeed.Pf Γ (.mem R T) 0

theorem Data.map (h : Data Γ H t f L R T s l M c v) (e : Force.extend g Γ Δ) :
    Data Δ (g H) t (g ∘ f) (g L) (g R) (g T) (g s) (g l) (g M) (g c) (g v) := by
  have p := DecoderArithmetic.Values.carry e h.pair
  rw [Line.rename_pair] at p
  exact ⟨h.A.map e,h.sheet.map e,h.window.map e,h.limit.map g,h.radius.map g,
    h.len.map g,h.value.map g,h.factor.map g,num e h.nr,num e h.ns,liftNum e h.two,
    p,DecoderArithmetic.Values.carry e h.lt⟩

theorem Data.push (h : Data Γ H t f L R T s l M c v) (j : Nat) (hj : 15 ≤ j) (x : Fin n) :
    Data Γ H (t.push j) (Fin.cases x f) L R T s l M c v :=
  ⟨h.A,h.sheet,h.window,h.limit.push x j,h.radius.push x (by omega),h.len.push x (by omega),
    h.value.push x (by omega),h.factor.push x (by omega),h.nr,h.ns,h.two,h.pair,h.lt⟩

structure Frame (Γ : List (HF.Formula n)) (H : Fin n) (t : Stage B m) (f : Fin m → Fin n)
    (η : Nat → Fin n) (mode : Bool) (L R T s l M c v : Fin n) : Prop where
  data : Data Γ H t f L R T s l M c v
  regs : Regs Γ t f η (width mode)
  target : mode = true → AddSeed.Pf Γ (.mem (η 20) s) 0

theorem Frame.map (h : Frame Γ H t f η mode L R T s l M c v) (e : Force.extend g Γ Δ) :
    Frame Δ (g H) t (g ∘ f) (g ∘ η) mode (g L) (g R) (g T) (g s) (g l) (g M) (g c) (g v) :=
  ⟨h.data.map e,h.regs.map e,fun p => DecoderArithmetic.Values.carry e (h.target p)⟩

private theorem withTriple (h : Frame Γ H t f η mode L R T s l M c v)
    (ok : Cheap (width mode) α) (oa : Cheap (width mode) β) (ob : Cheap (width mode) γ)
    (go : ∀ {o} {Δ : List (HF.Formula o)} {g : Fin n → Fin o},
      Force.extend g Γ Δ → ∀ x a b, Eval Δ (g ∘ η) α x → Eval Δ (g ∘ η) β a → Eval Δ (g ∘ η) γ b →
      Tree Δ t.slots (g ∘ f) t.reg α x 312 → Tree Δ t.slots (g ∘ f) t.reg β a 312 →
      Tree Δ t.slots (g ∘ f) t.reg γ b 312 → Fits Δ (t.view (g ∘ f) q) d) :
    Fits Γ (t.view f q) (d+2^225+2^225+2^225) := by
  refine withValue (d:=d+2^225+2^225) h.data.A h.regs ok ?_
  intro o Δ g i x nx tx
  refine withValue (d:=d+2^225) (h.data.A.map i) (h.regs.map i) oa ?_
  intro o' Θ g' j a na ta
  let z := Force.comp i j
  refine withValue (d:=d) (h.data.A.map z) (h.regs.map z) ob ?_
  intro o'' Φ g'' r b nb tb
  let z' := Force.comp j r
  exact go (Force.comp z r) (g'' (g' x)) (g'' a) b (nx.map z') (na.map r)
    nb (tx.map z') (ta.map r) tb

private theorem Data.widen (h : Data Γ H t f L R T s l M c v) (u : Pf Γ (.mem x R) (2^225)) :
    Pf Γ (.mem x T) (2^227) := by
  let U := HF.Formula.mem x R
  let e := Force.addContext Γ U
  have A := h.A.map e
  have p := DecoderArithmetic.Difference.trans A.facts.data A.facts.difference
    (AddSeed.pad (num e h.nr) (by decide)) (AddSeed.pad (num e h.sheet.nr) (by decide))
    (AddSeed.pad (AddSeed.get (p:=U) (d:=0) List.mem_cons_self) (by decide))
    (AddSeed.pad (AddSeed.extra U h.lt) (by decide))
  exact pad ((p.enlarge (show AddSeed.K ≤ Strong.K by decide) le_rfl).inlineProof u) (by decide)

private theorem prefixTree (h : Frame Γ H t f η mode L R T s l M c v)
    (keyEval : Eval Γ η (key mode) x) (keyTree : Tree Γ t.slots f t.reg (key mode) x 312) :
    ∃ w, Tree Γ t.slots f t.reg (prefixAt mode) w 312 ∧
      ∀ {o} {Δ : List (HF.Formula o)} {g : Fin n → Fin o}, Force.extend g Γ Δ →
        Pf Δ (.mem (g w) (g R)) (2^225) → Pf Δ (.mem (g x) (g T)) (2^227) := by
  cases mode with
  | false => exact ⟨x,keyTree,fun e p => (h.data.map e).widen p⟩
  | true =>
    have a := h.regs 15 le_rfl (by decide)
    refine ⟨η 15,.reg a.1 (AddSeed.pad a.2 (by decide)),?_⟩
    change Eval Γ η (.bin .pair (.var 15) (.var 20)) x at keyEval
    cases keyEval with
    | pair l r _ p =>
      cases l
      cases r
      intro o Δ g e lt
      have z := DecoderArithmetic.Values.carry e p
      rw [Line.rename_pair] at z
      have k := h.map e
      exact pad (Counter.insidePair k.data.A (z.enlarge (by decide) (by decide)) k.data.pair
        lt ((k.target rfl).enlarge (by decide) le_rfl)) (by decide)

theorem execute (r : Rule) (h : Frame Γ H t f η mode L R T s l M c v)
    (ok : checkedAt mode r = true) (valid : Closed Γ H η mode r) :
    Fits Γ (t.view f (test mode r)) (cost r) := by
  induction r generalizing n with
  | both a b left right =>
    rw [Closed] at valid
    rw [checkedAt,Bool.and_eq_true] at ok
    rw [test,cost]
    exact Stage.both (u:=t) (f:=f) (left h ok.1 valid.1) (right h ok.2 valid.2)
  | demand j α β γ rest ih =>
    simp only [checkedAt,Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨⟨hk,hx,ha,hb⟩,tail⟩ := ok
    rw [Closed] at valid
    rw [test,cost]
    refine Fits.pad (withTriple (d:=max (cost rest) (2^239+24000)+6) h hx ha hb ?_) (by omega)
    intro o Δ g i x a b ex ea eb tx ta tb
    have y := (h.map i).data
    refine y.sheet.requireEntry320 (d:=cost rest) y.A y.len y.value y.factor hk
      (tx.raise (by decide)) (ta.raise (by decide)) (tb.raise (by decide))
      hx.avoids ha.avoids hb.avoids ?_
    intro Θ e hit
    have w := Force.comp i e
    exact ih (h.map w) tail
      (valid w x a b (ex.map e) (ea.map e) (eb.map e) hit)
  | output α β =>
    rw [checkedAt,decide_eq_true_eq] at ok
    have hx : Cheap (width mode) (key mode) := by cases mode <;> decide
    have hk : tag mode ≤ 1 := by cases mode <;> decide
    rw [Closed] at valid
    rw [test,cost]
    refine Fits.pad (withTriple (d:=2^239+2^229+50000) h hx ok.1 ok.2 ?_) (by decide)
    intro o Δ g i x a b ex ea eb tx ta tb
    have y := (h.map i).data
    obtain ⟨z,tz,inside⟩ := prefixTree (h.map i) ex tx
    have tr : Tree Δ t.slots (g ∘ f) t.reg (.var 14) (g R) 312 :=
      .reg y.radius (AddSeed.pad y.nr (by decide))
    refine Fits.pad (Stage.guard320 (d:=2^239+2^229) y.A tr tz ta tb ?_) (by decide)
    intro m Θ k j lz la lb
    have w := y.map j
    exact w.sheet.writeEntry320 w.A w.window w.limit w.len w.value w.factor hk
      (tx.map j) (ta.map j) (tb.map j) hx.avoids ok.1.avoids ok.2.avoids
      (inside j lz) (w.widen la) (w.widen lb)
      (valid (Force.comp i j) (k x) (k a) (k b) (ex.map j) (ea.map j) (eb.map j))

end Emit
end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Index
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericEmitFrame

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericEmit
section


/-! # Running the entire emission test

Only the term side asks for a sixth register. It uses the same numeral
two as the size estimate for the table key. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison.Index
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic CodeInduction
open YesMetaZFC.Logic FirstOrder
open Item1SchemaChallenge (sig)
open SetArithmetic (rename)
open Row.MP.Witness.Reach (Base)
open Row.Rejection
open Row.Rejection.Probe.Calc (Tree avoids)
open Trail (Fits Stage Small)
open Row.Rejection.Flag (Register)
open Strong (Pf K pad get ap extra carry)
open GraphKit (depth depth_rename)
open MatrixEval (P E)
open MatrixEval.Coding (pair)
open MatrixEval.Table (row)
open Source.Forcing.Arithmetic.Test (pairF numeralF)
open DecoderArithmetic.Values (num)
open private Line.rename_plus Line.rename_num Line.rename_pair Line.rename_comp
  from Hub.ClassCost
variable {B : SortContext sig} {n m o j k d : Nat} {Γ : List (HF.Formula n)}
  {Δ : List (HF.Formula o)} {g : Fin n → Fin o} {t : Stage B m} {f : Fin m → Fin n}
  {η : Nat → Fin n} {x y z a b c R L M l v H : Fin n} {α β γ : E} {p q : P}
open Probe.Logic.Special
open Root.Proof (entryF)
variable {mode : Bool} {s : Fin n}

theorem EmissionClosed.map (h : EmissionClosed Γ H) (e : Force.extend g Γ Δ) :
    EmissionClosed Δ (g H) :=
  fun u => h (Force.comp e u)

namespace Emit
variable {T : Fin n}

/-- A block after filling the registers from 15 through k. -/
private def Run (k : Nat) (p : P) (d : Nat) : Prop :=
  ∀ {n m} {B : SortContext sig} {t : Stage B m} {f : Fin m → Fin n}
    {Γ : List (HF.Formula n)} {H L R T s l M c v : Fin n} {η : Nat → Fin n},
    EmissionClosed Γ H → Data Γ H t f L R T s l M c v → Regs Γ t f η k →
      Fits Γ (t.view f p) d

private theorem bind {i : Nat} (lo : 15 ≤ i) (hi : i = k+1) (go : Run i p d) :
    Run k (.all i p) (d+8) := by
  intro n m B t f Γ H L R T s l M c v η h a r
  refine Stage.bounded a.limit ?_
  intro o Δ g e x sm
  let σ : Nat → Fin o := fun j => if j = i then x else g (η j)
  apply go (η:=σ) (h.map e) ((a.map e).push i lo x)
  intro j left right
  by_cases same : j = i
  · subst j
    simp only [σ,if_true]
    exact ⟨⟨.here,by simp [Stage.push,MatrixEval.Limited.assign,MatrixEval.Limited.top],rfl⟩,sm.num.arithmetic⟩
  · simp only [σ,if_neg same]
    have old := r.map e j left (by omega)
    exact ⟨old.1.push x same,old.2⟩

private theorem termBody : Run 20 (.imp conditions (test true terms)) (2^240+12) := by
  intro n m B t f Γ H L R T s l M c v η h a r
  let C := t.view f conditions
  let W := t.view f (test true terms)
  let L₀ := HF.Formula.mem (η 20) s
  let e := Force.addContext Γ L₀
  have w := Frame.mk (mode:=true) (a.map e) (r.map e)
    (fun _ => AddSeed.get List.mem_cons_self)
  have body : Fits (L₀::Γ) W (2^240) := by
    refine Fits.pad (execute terms w termsChecked.1 ?_) termsChecked.2
    exact h e η true (fun j lo hi => (r.map e j lo hi).2)
      (fun _ => ⟨s,(a.map e).two,AddSeed.get List.mem_cons_self⟩)
  have p := Force.addContext Γ C
  have last := r 20 (by decide) le_rfl
  have tx : Tree Γ t.slots f t.reg (.var 20) (η 20) 312 :=
    .reg last.1 (AddSeed.pad last.2 (by decide))
  have ty : Tree Γ t.slots f t.reg (.lit 2) s 312 :=
    .lit (AddSeed.pad a.ns (by decide)) (by decide) (AddSeed.pad a.two (by decide))
  intro sm
  change depth (.imp C W) ≤ 2^245 at sm
  rw [depth] at sm
  have lt : Pf (C::Γ) L₀ (2^237) := Tree.readLt320 (t:=t) (f:=f) (a.A.map p)
    (tx.map p) (ty.map p) (get List.mem_cons_self) (by change depth C ≤ _;omega)
      (by decide) (by decide)
  have u := body.imp (by rw [depth]; unfold L₀; rw [depth]; omega)
  exact (ap (extra C u) lt).impI.enlarge (max_le le_rfl
    (by simp only [price,Strong.K,depth]; omega)) (by omega)

private theorem bothBlocks : Run 19 (.both termCheck (test false formulas)) (2^240+44) := by
  intro n m B t f Γ H L R T s l M c v η h a r
  have w := Frame.mk (mode:=false) a r (by simp)
  have out := execute formulas w formulasChecked.1
    (h (Force.sameContext Γ) η false (fun j lo hi => (r j lo hi).2) (by simp))
  have term := bind (k:=19) (by decide) rfl termBody h a r
  exact Fits.pad (Stage.both (u:=t) (f:=f) term out) (by have := formulasChecked.2; omega)

private theorem allBlocks : Run 14 compat (2^240+84) := by
  rw [shape]
  exact bind (by decide) rfl (bind (by decide) rfl (bind (by decide) rfl
    (bind (by decide) rfl (bind (by decide) rfl bothBlocks))))

end Emit

theorem emission {X u w : Fin n} (A : Base Γ) (closed : EmissionClosed Γ H) :
    Emission Γ Root.member (fun _ => H) X x b u w := by
  intro o Δ g e R T s l M c v L nr ns two pr lt _ sheet win
  let f := link (g X) (g x) (g b) (g u) (g w) L R l c M
  have lim : matched.Limit f L :=
    (((((((Trail.start L (g w) (g X)).push (g x) 9).push (g b) 10).push (g u) 11).push R 14).push l 2).push c 3).push M 4
  have data : Emit.Data Δ (g H) matched f L R T s l M c v :=
    ⟨A.map e,sheet,win,lim,⟨.there (.there (.there .here)),rfl,rfl⟩,
      ⟨.there (.there .here),rfl,rfl⟩,⟨.there .here,rfl,rfl⟩,⟨.here,rfl,rfl⟩,nr,ns,two,pr,lt⟩
  have r : Regs Δ matched f (fun _ => s) 14 := by intro j lo hi; omega
  exact (Emit.allBlocks (closed.map e) data r).pad (by decide)

end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Index
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericEmit

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericTables
section






/-! # Construct the two comparison sets in one scope

Separate the least set of emissions, then use that very set as the
first parameter of the grammar criterion. The formula part of this
criterion supplies the numerical answer. No extra soundness assumption
on either scanner is used.
-/

noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan
open Q5Bounds.Q5.Lower
open LaverWA0 CodeInduction
open GraphKit (depth)
open Strong (Pf pad)
open Source.Forcing.Decoder (four four_map)
open Row.MP.Witness.Reach (Base)
open HistoryAgreement.Graph (Ground)
variable {n : Nat} {Γ : List (HF.Formula n)} {s : Fin 6 → Fin n}
    {Λ : List (HF.Formula 0)} {G good : HF.Formula 1} {O R : HF.Formula 5}

/-- The three Separation instances used to construct the answer sets. -/
structure Filters (Λ : List (HF.Formula 0)) (good : HF.Formula 1) (O R : HF.Formula 5) : Prop where
  small : depth O ≤ 8400
  term : depth R ≤ 3000
  positive : Greatest.check true 1 O = true
  meet : RawSeparate.sepF (Least.family O) ∈ Λ
  step : RawSeparate.sepF O ∈ Λ
  grammar : RawSeparate.sepF (Truth.test good R) ∈ Λ

/-- The two closure proofs are local to their respective sets. They see
the full equations even after the second separation. -/
def EmissionRules (O : HF.Formula 5) : Prop :=
  ∀ {n} {Γ : List (HF.Formula n)} {U A H},
    Base Γ → Ground Γ U → Least.Domain Γ U A → Least.Fixed Γ O A U U U H →
    Index.EmissionClosed Γ H

def SyntaxRules (Λ : List (HF.Formula 0)) (G good : HF.Formula 1) (O R : HF.Formula 5) : Prop :=
  ∀ {n} {Γ : List (HF.Formula n)} {s : Fin 6 → Fin n} {A H S : Fin n},
    Tag.Supplied Γ G s Λ → Least.Domain Γ (s 2) A → Least.Fixed Γ O A (s 2) (s 2) (s 2) H →
    Pf Γ (Strong.law (Truth.test good R) A S (four H (s 2) (s 4) (s 3))) 0 →
    Index.Grammar.Closed Γ S

open private Line.rename_ex from Hub.ClassCost

/-- Instantiate a registered Separation axiom at the domain and four
parameters of this stage. -/
private theorem separate {P : HF.Formula 5}
    (site : Tag.Supplied Γ G s Λ) (paid : RawSeparate.sepF P ∈ Λ)
    (size : depth P ≤ 9000) (X : Fin n) (σ : Fin 4 → Fin n) :
    Pf Γ (Strong.subset P X σ) 10 := by
  have a := site.laws _ paid
  rw [Strong.sepShape] at a
  have room : price (Strong.subset P 0 (Fin.succ : Fin 4 → Fin 5)) + 20 ≤ Strong.K := by
    rw [price,Least.setDepth]
    unfold Strong.K
    omega
  have t := Iteration.applyFive (p:=Strong.subset P 0 Fin.succ) (k:=Strong.K) a room (Fin.cases X σ)
  rw [Strong.subset,Line.rename_ex,Strong.renameLaw] at t
  exact t

theorem tables (sg : depth good ≤ 1000) (f : Filters Λ good O R)
    (emit : EmissionRules O) (syntaxRules : SyntaxRules Λ G good O R) :
    ScanTables Λ G good := by
  intro n Γ s site x b u w _ _ _ _ _ _ go
  have so := f.small
  have sr := Truth.size sg f.term
  refine pad (Least.withDomain (d:=2^244+2^238+10000) site (Q:=.bot)
    (of_decide_eq_true rfl) ?_) (by decide)
  intro m Δ g eg A dom
  have h := site.map eg
  have meet := separate h f.meet (by rw [Least.familyDepth]; omega) A
    (four A (g (s 2)) (g (s 2)) (g (s 2)))
  refine pad (Least.withLeast (d:=2^244+2^238+1000) (Q:=.bot) h (so.trans (by decide))
    (Least.ofPositive (so.trans (by decide)) f.positive) dom.live meet ?_ (of_decide_eq_true rfl) ?_) (by decide)
  · intro l Θ i ei H _
    exact separate (h.map ei) f.step (so.trans (by decide)) (i A)
      (four H (i (g (s 2))) (i (g (s 2))) (i (g (s 2))))
  intro l Θ i ei H fixed
  have j := h.map ei
  have sep := separate j f.grammar (sr.trans (by decide)) (i A)
    (four H (i (g (s 2))) (i (g (s 4))) (i (g (s 3))))
  refine pad (Least.openSet (d:=2^244+2^238) (Q:=.bot) j (sr.trans (by decide))
    (dom.map ei).live sep (of_decide_eq_true rfl) ?_) (by decide)
  intro z Ξ k ek S _ law
  rw [four_map] at law
  have a := j.map ek
  have d := (dom.map ei).map ek
  have e := fixed.map ek
  have E : Index.EmissionClosed Ξ (k H) := emit a.basis a.ground d e
  have L : Index.Grammar.Closed Ξ S := syntaxRules a d e law
  exact go (Force.comp (Force.comp eg ei) ek) (k H) S (Index.emission a.basis E)
    (Index.Grammar.checked a.basis L _ _ _ _) (Truth.formulaAnswer sg f.term a.ground law)

end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericTables

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericTrack
section



/-! # One numerical result for all stacks and all emissions of a term

The grammar depth w and the emission shift r are independent. At index i
the intermediate position j is i+w and the position k on the translated
stack is j+r. Both variable queries have the same live value v. A
candidate result must work for every numerical stack realizing the
source assignment, including dummy heads chosen after the result.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan
open Q5Bounds.Q5.Lower
open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open LaverWA0 VonNeumannArithmetic CodeInduction
open Source.Forcing.Arithmetic.Test (pairF numeralF tagged)
open Source.Forcing.Decoder (four)
open SetArithmetic (rename)
open GraphKit (depth depth_ex depth_and)
open HistoryAgreement.Graph (Ground)
open Row.Rejection.Term (tripleMap)
open Row.Rejection.Probe.Logic.Special.Alignment (index indexMap indexSize)
open Row.MP (sat satMap)
open private Line.rename_number Line.rename_num Line.rename_pair Line.rename_plus
  Line.rename_and Line.rename_ex from Hub.ClassCost
variable {n m d k j : Nat} {Γ : List (HF.Formula n)} {ρ : Fin k → Fin n}
   {U T D H σ τ x y i z a N h p b w r u v : Fin n} {good : HF.Formula 1}

namespace Truth
open Least (someIn)

def variableValue (U T τ i v : Fin n) :=
  someIn U (andF (number 0) (andF (tagged 0 0 i.succ) (tripleF T.succ 0 τ.succ v.succ)))

def trackAt (U T σ τ i w r j k v : Fin n) :=
  andF (number j) <| andF (number k) <| andF (plus i w j) <| andF (plus j r k) <|
    andF (variableValue U T σ i v) (variableValue U T τ k v)

def Tracks (U T σ τ N w r : Fin n) :=
  let f := shiftSlots n 4
  each U <| .imp (.mem 0 N.succ) <| someIn U.succ <| someIn U.succ.succ <|
    someIn U.succ.succ.succ <| trackAt (f U) (f T) (f σ) (f τ) 3 (f w) (f r) 2 1 0

def agreement (U T D p τ z u : Fin n) :=
  let s := sat U D p τ
  let v := variableValue U T τ z u
  andF (s.imp v) (v.imp s)

def graphCase (H U T D σ N w x u τ r z p h : Fin n) :=
  (number r).imp <| (number z).imp <| (number p).imp <| (number h).imp <|
    (pairF r z h).imp <| (entryF 0 H h x p).imp <|
      (Tracks U T σ τ N w r).imp <| agreement U T D p τ z u

def emission (H U T D σ N w x u : Fin n) :=
  let f := shiftSlots n 5
  each U <| each U.succ <| each U.succ.succ <| each U.succ.succ.succ <|
    each U.succ.succ.succ.succ <|
      graphCase (f H) (f U) (f T) (f D) (f σ) (f N) (f w) (f x) (f u) 4 3 2 1 0

def total (good : HF.Formula 1) (U T σ N w x u : Fin n) :=
  each U <| (number 0).imp <|
    (Assigned good T.succ σ.succ N.succ w.succ 0).imp (CanHit good 0 x.succ 0 u.succ)

def output (good : HF.Formula 1) (H U T D σ N w x u : Fin n) :=
  andF (number u) <| andF (total good U T σ N w x u) (emission H U T D σ N w x u)

def termClause (good : HF.Formula 1) (i H U T D N w x σ a : Fin n) :=
  (index 0 i N w x).imp <| (number N).imp <| (number w).imp <| (number x).imp <|
    (number a).imp <| (Assigned good T σ N w a).imp <|
      someIn U <| output good H.succ U.succ T.succ D.succ σ.succ N.succ w.succ x.succ 0

def term (good : HF.Formula 1) : HF.Formula 5 :=
  each 2 <| each 3 <| each 4 <| each 5 <| each 6 <|
    termClause good 5 6 7 8 9 4 3 2 1 0

theorem eachDepth (x : Fin n) (p : HF.Formula (n+1)) :
    depth (each x p) = depth p + 2 := by
  simp only [each,depth,Nat.zero_max]

theorem someDepth (x : Fin n) (p : HF.Formula (n+1)) :
    depth (someIn x p) = depth p + 6 := by
  simp only [someIn,depth_ex,depth_and,depth,Nat.zero_max]

theorem valueSize (U T τ i v : Fin n) : depth (variableValue U T τ i v) = 158 := by
  simp only [variableValue,someDepth,depth_and,AddAdvance.numDepth,tagged,depth_ex,
    Row.MP.Tag.size,GuardRewrite.Lookup.tripleDepth,numeralF]
  rfl

theorem tracksSize (U T σ τ N w r : Fin n) : depth (Tracks U T σ τ N w r) ≤ 250 := by
  have ad (i j k : Fin (n+4)) : depth (plus i j k) = 77 := AddAdvance.graphDepth i j k
  simp only [Tracks,trackAt,eachDepth,someDepth,depth,depth_and,AddAdvance.numDepth,
    ad,valueSize]
  decide

theorem graphSize (H U T D σ N w x u τ r z p h : Fin n) :
    depth (graphCase H U T D σ N w x u τ r z p h) ≤ 300 := by
  have t := entrySize (k:=0) (by decide) H h x p
  have s := tracksSize U T σ τ N w r
  simp only [graphCase,agreement,depth,depth_and,Row.MP.satDepth,valueSize,Row.MP.Tag.size,
    AddAdvance.numDepth]
  omega

theorem emissionSize (H U T D σ N w x u : Fin n) :
    depth (emission H U T D σ N w x u) ≤ 310 := by
  simp only [emission,eachDepth]
  exact Nat.add_le_add_right (graphSize ..) 10

theorem totalSize (sg : depth good ≤ 1000) (U T σ N w x u : Fin n) :
    depth (total good U T σ N w x u) ≤ 1200 := by
  have := assignedSize sg T.succ σ.succ N.succ w.succ 0
  have := canHitSize sg (k:=0) (by decide) x.succ 0 u.succ
  simp only [total,eachDepth,depth,AddAdvance.numDepth]
  omega

theorem outputSize (sg : depth good ≤ 1000) (H U T D σ N w x u : Fin n) :
    depth (output good H U T D σ N w x u) ≤ 1220 := by
  have := totalSize sg U T σ N w x u
  have := emissionSize H U T D σ N w x u
  simp only [output,depth_and,AddAdvance.numDepth]
  omega

theorem termClauseSize (sg : depth good ≤ 1000) (i H U T D N w x σ a : Fin n) :
    depth (termClause good i H U T D N w x σ a) ≤ 1250 := by
  have := indexSize (j:=0) (by decide) i N w x
  have := assignedSize sg T σ N w a
  have := outputSize sg H.succ U.succ T.succ D.succ σ.succ N.succ w.succ x.succ 0
  simp only [termClause,depth,AddAdvance.numDepth,someDepth]
  omega

theorem termSize (sg : depth good ≤ 1000) : depth (term good) ≤ 3000 := by
  have := termClauseSize (n:=10) sg 5 6 7 8 9 4 3 2 1 0
  simp only [term,eachDepth]
  omega

end Truth
end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericTrack

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericTrackMap
section


/-! # Transporting term witnesses and the two stack equations -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan
open Q5Bounds.Q5.Lower
open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open LaverWA0 VonNeumannArithmetic CodeInduction
open Source.Forcing.Arithmetic.Test (pairF numeralF tagged)
open Source.Forcing.Decoder (four)
open SetArithmetic (rename)
open GraphKit (depth depth_ex depth_and)
open HistoryAgreement.Graph (Ground)
open Row.Rejection.Term (tripleMap)
open Row.Rejection.Probe.Logic.Special.Alignment (index indexMap indexSize)
open Row.MP (sat satMap)
open private Line.rename_number Line.rename_num Line.rename_pair Line.rename_plus
  Line.rename_and Line.rename_ex from Hub.ClassCost
variable {n m d k j : Nat} {Γ : List (HF.Formula n)} {ρ : Fin k → Fin n}
   {U T D H σ τ x y i z a N h p b w r u v : Fin n} {good : HF.Formula 1}

namespace Truth
open Least (someIn)

theorem valueMap (g : Fin n → Fin m) :
    rename g (variableValue U T τ i v) =
    variableValue (g U) (g T) (g τ) (g i) (g v) := by
  simp only [variableValue,someIn,Line.rename_ex,Line.rename_and,Line.rename_number,tagged,Line.rename_num,Line.rename_pair,tripleMap,rename]
  rfl

theorem trackAtMap (g : Fin n → Fin m) {j k : Fin n} :
    rename g (trackAt U T σ τ i w r j k v) =
    trackAt (g U) (g T) (g σ) (g τ) (g i) (g w) (g r) (g j) (g k) (g v) := by
  simp only [trackAt,Line.rename_and,Line.rename_number,Line.rename_plus,valueMap]

theorem tracksMap (g : Fin n → Fin m) :
    rename g (Tracks U T σ τ N w r) =
    Tracks (g U) (g T) (g σ) (g τ) (g N) (g w) (g r) := by
  simp only [Tracks,each,someIn,Line.rename_ex,Line.rename_and,trackAtMap,rename]
  rfl

theorem agreementMap (g : Fin n → Fin m) :
    rename g (agreement U T D p τ z u) =
    agreement (g U) (g T) (g D) (g p) (g τ) (g z) (g u) := by
  simp only [agreement,Line.rename_and,satMap,valueMap,rename]

theorem graphCaseMap (g : Fin n → Fin m) :
    rename g (graphCase H U T D σ N w x u τ r z p h) =
    graphCase (g H) (g U) (g T) (g D) (g σ) (g N) (g w) (g x) (g u) (g τ) (g r) (g z) (g p) (g h) := by
  simp only [graphCase,Line.rename_number,Line.rename_pair,entryMap,tracksMap,agreementMap,rename]

theorem emissionMap (g : Fin n → Fin m) :
    rename g (emission H U T D σ N w x u) =
    emission (g H) (g U) (g T) (g D) (g σ) (g N) (g w) (g x) (g u) := by
  simp only [emission,each,graphCaseMap,rename]
  rfl

theorem totalMap (g : Fin n → Fin m) :
    rename g (total good U T σ N w x u) =
    total good (g U) (g T) (g σ) (g N) (g w) (g x) (g u) := by
  simp only [total,each,Line.rename_number,assignedMap,canHitMap,rename]
  rfl

theorem outputMap (g : Fin n → Fin m) :
    rename g (output good H U T D σ N w x u) =
    output good (g H) (g U) (g T) (g D) (g σ) (g N) (g w) (g x) (g u) := by
  simp only [output,Line.rename_and,Line.rename_number,totalMap,emissionMap]

theorem termClauseMap (g : Fin n → Fin m) :
    rename g (termClause good i H U T D N w x σ a) =
    termClause good (g i) (g H) (g U) (g T) (g D) (g N) (g w) (g x) (g σ) (g a) := by
  simp only [termClause,indexMap,Line.rename_number,assignedMap,someIn,Line.rename_ex,Line.rename_and,outputMap,rename]
  rfl

end Truth
end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericTrackMap

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericLeastGuardDrop
section






/-! # Domain guards supplied by the assignment row -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Least
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic CodeInduction
open SetArithmetic (rename)
open GraphKit (depth depth_and depth_ex depth_rename)
open Strong (Pf K pad ap carry get extra test part law row)
open Source.Forcing.Decoder (four four_map)
open Superhuge (subset)
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {U N H X Y i a b : Fin n} {O : HF.Formula 5}
  {s : Fin 6 → Fin n} {G : HF.Formula 1} {Λ : List (HF.Formula 0)}
  {T σ r x y j u w : Fin n} {good : HF.Formula 1} {Q : HF.Formula n}

open HistoryAgreement.Graph (Ground)
open GuardRewrite (lift)
open Strong (fit room)
open private Line.rename_and Line.rename_ex from Hub.ClassCost

theorem projectExist {p : HF.Formula (n+1)} (sz : depth p ≤ 1500)
    (w : Pf (p::lift Γ) (.mem x.succ U.succ) d) :
    Pf (ex p::Γ) (.mem x U) (d+48) := by
  have v : Pf (ex p::Γ) (ex p) 0 := get List.mem_cons_self
  have r : Pf (p :: lift (ex p::Γ)) (.mem x.succ U.succ) d := by
    apply w.weaken
    intro u hu
    rcases List.mem_cons.mp hu with rfl | a
    · exact List.mem_cons_self
    · exact .tail _ (.tail _ a)
  exact pad (v.exE (q:=.mem x U) r (room (by rw [depth_ex]; omega))
    (of_decide_eq_true rfl)) (by omega)

open Source.Forcing.Arithmetic.Test (tagged pairF)

private theorem tagNum (h : Pf Γ (tagged 0 x i) d) :
    Pf Γ (number x) (max d 2100+48) := by
  refine Row.MP.Tag.openTag (p:=number x) (e:=2100) (by decide) h
    (of_decide_eq_true rfl) ?_
  intro m Δ g j t _ q
  have k := Row.MP.Witness.Reach.Grow.outputGuard (Γ:=pairF t (g i) (g x) :: Δ)
    (x:=t) (y:=g i) (z:=g x) (AddSeed.get List.mem_cons_self)
  exact pad ((k.enlarge (show AddSeed.K ≤ Strong.K by decide) le_rfl).inlineProof q) (by decide)

private theorem liveNum (g : Ground Γ U) (h : Pf Γ (number x) d) :
    Pf Γ (.mem x U) (d+513) := by
  have p := Force.addContext Γ (number x)
  have v := Row.Rejection.Term.inRegion (g.map p) (i:=x) (get List.mem_cons_self)
  exact v.inlineProof h

private theorem cutHead {p q : HF.Formula n} (v : Pf Γ (andF p q) d)
    (s : depth (andF p q) ≤ 1150) :
    Pf Γ p (d+24) ∧ Pf Γ q (d+24) ∧ depth q ≤ 1150 := by
  have k := fit (s.trans (by decide))
  exact ⟨v.left k,v.right k, by rw [depth_and] at s; omega⟩

theorem rowLive (g : Ground Γ U) (sg : depth good ≤ 1000)
    (v : Pf Γ (assignRow good T σ r a i u x y j) 0) :
    Pf Γ (.mem u U) 3000 ∧ Pf Γ (.mem x U) 3000 ∧
    Pf Γ (.mem y U) 3000 ∧ Pf Γ (.mem j U) 3000 := by
  obtain ⟨nu,h,r₁⟩ := cutHead v (assignRowSize sg ..)
  obtain ⟨nj,h,r₂⟩ := cutHead h r₁
  obtain ⟨_,h,r₃⟩ := cutHead h r₂
  obtain ⟨tx,h,r₄⟩ := cutHead h r₃
  obtain ⟨_,h,r₅⟩ := cutHead h r₄
  obtain ⟨ty,_⟩ := cutHead h r₅
  exact ⟨pad (liveNum g nu) (by decide),pad (liveNum g (tagNum tx)) (by decide),
    pad (liveNum g (tagNum ty)) (by decide),pad (liveNum g nj) (by decide)⟩
end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Least
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericLeastGuardDrop

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericVariableBase
section





/-! # Lookup at an arbitrary internal variable index

The code and the returned value may both be chosen by the assignment.
Opening a lookup keeps the tag and the table triple on that very code.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Truth
open Q5Bounds.Q5.Lower
open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open LaverWA0 VonNeumannArithmetic CodeInduction
open Source.Forcing.Arithmetic.Test (tagged)
open Source.Forcing.Decoder (four)
open SetArithmetic (rename two three)
open GraphKit (depth depth_ex depth_and depth_rename)
open HistoryAgreement.Graph (Ground)
open Row.Rejection.Term (tripleMap)
open Row.MP.Witness.Reach (Base)
open Row.Rejection.Trail (Fits done)
open Strong (Pf K carry pad get ap extra room fit)
open Least (someIn)
open private Line.rename_number Line.rename_comp Line.rename_num Line.rename_pair Line.rename_plus
  Line.rename_and Line.rename_ex from Hub.ClassCost
open private Row.MP.parts from Hub.CodeRowMPContext
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {U T D H σ τ x y i j k z a N h p b w r u v : Fin n}
  {good : HF.Formula 1} {Q : HF.Formula n}

structure Env (Γ : List (HF.Formula n)) (U T σ : Fin n) : Prop where
  base : Base Γ
  ground : Ground Γ U
  terms : Pf Γ (rename (two U T) Line.termsF) 8192
  live : Pf Γ (.mem σ U) 8192

theorem Env.map (C : Env Γ U T σ) (e : Force.extend f Γ Δ) :
    Env Δ (f U) (f T) (f σ) := by
  have a := carry e C.terms
  rw [Line.rename_comp, SetArithmetic.two_map] at a
  exact ⟨C.base.map e,C.ground.map e,a,carry e C.live⟩

theorem valueIntro (lx : Pf Γ (.mem x U) 3000) (nx : Pf Γ (number x) 3000)
    (tag : Pf Γ (tagged 0 x i) 3000) (t : Pf Γ (tripleF T x σ u) 3000) :
    Pf Γ (variableValue U T σ i u) 3200 := by
  have p : Fits Γ (variableValue U T σ i u) 3200 := by
    unfold variableValue someIn
    apply Fits.some x
    simp only [Line.rename_and,Line.rename_number,tagged,Line.rename_ex,Line.rename_num,
      Line.rename_pair,tripleMap,rename]
    exact ((done lx).and ((done nx).and ((done tag).and (done t)))).pad (by decide)
  exact p (by rw [valueSize];decide)

theorem withValue (v₀ : Pf Γ (variableValue U T σ i u) e) (sz : depth Q ≤ 2000)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ x, Pf Δ (number x) 512 → Pf Δ (tagged 0 x (f i)) 0 →
        Pf Δ (tripleF (f T) x (f σ) (f u)) 0 → Pf Δ (rename f Q) d) :
    Pf Γ Q (max d e+800) := by
  let tag := tagged 0 (0 : Fin (n+1)) i.succ
  let t := tripleF T.succ 0 σ.succ u.succ
  let P := andF (.mem 0 U.succ) (andF (number 0) (andF tag t))
  let Δ := P :: Γ.map (rename Fin.succ)
  have szP : depth P ≤ 2000 := by
    have a : depth (ex P) = 158 := valueSize U T σ i u
    rw [depth_ex] at a
    omega
  obtain ⟨_,r,_,sr⟩ := Row.MP.parts (get (Γ:=Δ) (d:=0) List.mem_cons_self) szP
  obtain ⟨nx,s,_,ss⟩ := Row.MP.parts r sr
  obtain ⟨h,w,_⟩ := Row.MP.parts s ss
  have a := Force.comp (Force.addContext Δ tag) (Force.addContext (tag::Δ) t)
  have z := go (Force.comp (Strong.bind Γ P) a) 0 (extra t (extra tag (pad nx (by decide))))
    (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
  have y := (z.inlineProof (extra tag w)).inlineProof h
  exact pad (v₀.exE (p:=P) (q:=Q) y (room (by rw [depth_ex]; omega))
    (room (by omega))) (by omega)

end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Truth
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericVariableBase

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericVariableStack
section





/-! # Shifting a lookup past one newly bound head

The old position can be any internal number. Its successor is decoded
from the arithmetic sum appearing in the emission rule.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Truth
open Q5Bounds.Q5.Lower
open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open LaverWA0 VonNeumannArithmetic CodeInduction
open Source.Forcing.Arithmetic.Test (tagged)
open Source.Forcing.Decoder (four)
open SetArithmetic (rename two three)
open GraphKit (depth depth_ex depth_and depth_rename)
open HistoryAgreement.Graph (Ground)
open Row.Rejection.Term (tripleMap)
open Row.MP.Witness.Reach (Base)
open Row.Rejection.Trail (Fits done)
open Strong (Pf K carry pad get ap extra room fit)
open Least (someIn)
open private Line.rename_number Line.rename_comp Line.rename_num Line.rename_pair Line.rename_plus
  Line.rename_and Line.rename_ex from Hub.ClassCost
open private Row.MP.parts from Hub.CodeRowMPContext
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {U T D H σ τ x y i j k z a N h p b w r u v : Fin n}
  {good : HF.Formula 1} {Q : HF.Formula n}

open Source.Forcing.Arithmetic.Test (numeralF)
open Search.Reflection.Operation.Forward.Joint (adjoinF)
open Row.Unary.Alignment (readAgree equalUse)

variable {G : HF.Formula 1} {Λ : List (HF.Formula 0)}
  {s : Fin 6 → Fin n} {c : Fin n}

theorem newestValue (B : Tag.Supplied Γ G s Λ) (add : adjoinF ∈ Λ)
    (_live : Pf Γ (.mem τ (s 2)) 0) (arg : Pf Γ (.mem a (s 2)) 0)
    (ord : Pf Γ (ordered a τ σ) 0) (live' : Pf Γ (.mem σ (s 2)) 0)
    (zero : Pf Γ (numeralF z 0) 0) (tag : Pf Γ (tagged 0 x z) 0) :
    Pf Γ (tripleF (s 4) x σ a) (2^234) := by
  rw [numeralF] at zero
  let P := number x
  let C := B.map (Force.addContext Γ P)
  have h := Row.Unary.Lookup.top C.basis C.ground (C.laws _ add)
    (pad C.terms (by decide)) (extra P (pad live' (by decide))) (extra P arg)
    (extra P ord) (get List.mem_cons_self) (extra P tag) (extra P zero)
  exact pad (h.inlineProof (Least.tagNum tag)) (by decide)

theorem olderValue (B : Tag.Supplied Γ G s Λ) (add : adjoinF ∈ Λ)
    (live : Pf Γ (.mem τ (s 2)) 0) (ord : Pf Γ (ordered a τ σ) 0)
    (live' : Pf Γ (.mem σ (s 2)) 0) (nz : Pf Γ (number z) 0)
    (step : Pf Γ (successor z c) 0) (tag : Pf Γ (tagged 0 x c) 0)
    (v : Pf Γ (variableValue (s 2) (s 4) τ z u) 0) :
    Pf Γ (tripleF (s 4) x σ u) (2^232+806) := by
  refine withValue (d:=2^232+6) v (by rw [GuardRewrite.Lookup.tripleDepth (s 4) x σ u];decide) ?_
  intro o Θ g e y _ ty t
  let C := B.map e
  have q := carry e ord
  rw [Order.renameOrdered] at q
  have current := Row.MP.Tag.mapTag e tag
  have paths : Row.Rejection.Term.SameLookup Θ (g σ) (g τ) (g x) y :=
    Row.Unary.Lookup.boundTail C.basis C.ground (pad q (by decide))
    (C.laws _ add) (Row.MP.numMap e nz) (j:=g c) (carry e step) current ty
  have eq := readAgree C.basis C.ground (pad C.terms (by decide))
    (pad (carry e live) (by decide)) (pad (carry e live') (by decide)) (by decide)
    ty current (fun i b => (paths i b).symm)
  rw [tripleMap]
  exact equalUse eq t

theorem shiftedValue (B : Tag.Supplied Γ G s Λ) (add : adjoinF ∈ Λ)
    (live : Pf Γ (.mem τ (s 2)) 0) (_arg : Pf Γ (.mem a (s 2)) 0)
    (ord : Pf Γ (ordered a τ σ) 0) (live' : Pf Γ (.mem σ (s 2)) 0)
    (nz : Pf Γ (number z) 0) (one : Pf Γ (numeralF b 1) 0)
    (sum : Pf Γ (plus z b c) 0) (tag : Pf Γ (tagged 0 x c) 0)
    (v : Pf Γ (variableValue (s 2) (s 4) τ z u) 0) :
    Pf Γ (tripleF (s 4) x σ u) (2^234) := by
  have step := Row.Rejection.Probe.Calc.readSucc B.basis sum (pad one (by decide))
  let P := successor z c
  let C := B.map (Force.addContext Γ P)
  have h := olderValue C add (extra P live) (extra P ord) (extra P live') (extra P nz)
    (get List.mem_cons_self) (extra P tag) (extra P v)
  exact pad (h.inlineProof step) (by decide)

end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Truth
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericVariableStack

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericVariableUnique
section



/-! # Functional lookup for codes chosen independently at the same slot -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Truth
open Q5Bounds.Q5.Lower
open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open LaverWA0 VonNeumannArithmetic CodeInduction
open Source.Forcing.Arithmetic.Test (tagged)
open Source.Forcing.Decoder (four)
open SetArithmetic (rename two three)
open GraphKit (depth depth_ex depth_and depth_rename)
open HistoryAgreement.Graph (Ground)
open Row.Rejection.Term (tripleMap)
open Row.MP.Witness.Reach (Base)
open Row.Rejection.Trail (Fits done)
open Strong (Pf K carry pad get ap extra room fit)
open Least (someIn)
open private Line.rename_number Line.rename_comp Line.rename_num Line.rename_pair Line.rename_plus
  Line.rename_and Line.rename_ex from Hub.ClassCost
open private Row.MP.parts from Hub.CodeRowMPContext
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {U T D H σ τ x y i j k z a N h p b w r u v : Fin n}
  {good : HF.Formula 1} {Q : HF.Formula n}

open private Row.Rejection.Probe.Logic.Special.Counter.identify
  from Hub.CodeRowLogicVacuous

private theorem alignTriple (A : Base Γ) (r : Pf Γ (.eq x y) 510000)
    (t : Pf Γ (tripleF T x σ u) 0) :
    Pf Γ (tripleF T y σ u) 520000 := by
  have l (z : Fin n) := Order.AtRank.refl (k:=K) (by decide) A.eq z
  have z : Order.AtRank.Agree K Γ (four T x σ u) (four T y σ u) 510010 := by
    refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ fun i => i.elim0)))
    · exact ⟨pad (l T) (by decide),pad (l T) (by decide)⟩
    · exact ⟨pad r (by decide),pad (Order.AtRank.symm (by decide) A.eq r) (by decide)⟩
    · exact ⟨pad (l σ) (by decide),pad (l σ) (by decide)⟩
    · exact ⟨pad (l u) (by decide),pad (l u) (by decide)⟩
  have h := Order.AtRank.congr A.eq (tripleF 0 1 2 3)
    (by rw [GuardRewrite.Lookup.tripleDepth];decide) _ _ z (by decide)
  rw [tripleMap,tripleMap,GuardRewrite.Lookup.tripleDepth] at h
  exact pad (ap h t) (by decide)

theorem sameLookup (C : Env Γ U T σ) (nx : Pf Γ (number x) 512)
    (tx : Pf Γ (tagged 0 x i) 0) (ty : Pf Γ (tagged 0 y i) 0)
    (h : Pf Γ (tripleF T x σ u) 0) (v₀ : Pf Γ (tripleF T y σ v) 0) :
    Pf Γ (.eq u v) (2^231+520000) := by
  have l := Row.Unary.Lookup.boundCodeSame C.base ty (pad tx (by decide))
    (Order.AtRank.refl (by decide) C.base.eq i)
  have t := alignTriple C.base (pad l (by decide)) v₀
  let P := tripleF T x σ v
  have A := C.map (Force.addContext Γ P)
  have z := Row.Rejection.Term.variableUnique A.base A.ground A.terms A.live
    (extra P nx) (extra P tx) (by decide) (extra P h) (x:=v) (get List.mem_cons_self)
  exact z.inlineProof t

theorem uniqueValue (C : Env Γ U T σ)
    (h : Pf Γ (variableValue U T σ i u) 3200)
    (l : Pf Γ (variableValue U T σ i v) 3200) :
    Pf Γ (.eq u v) (2^231+530000) := by
  refine pad (withValue (Q:=.eq u v) (d:=2^231+525000) h (of_decide_eq_true rfl) ?_)
    (by decide)
  intro m Δ f e x nx tx t
  have w := carry e l
  rw [valueMap] at w
  refine pad (withValue (Q:=.eq (f u) (f v)) (d:=2^231+520000) w (of_decide_eq_true rfl) ?_)
    (by decide)
  intro o Θ g j y _ ty q
  have t' := carry j t
  rw [tripleMap] at t'
  exact sameLookup (C.map (Force.comp e j)) (Row.MP.numMap j nx) (Row.MP.Tag.mapTag j tx)
    ty t' q

theorem preserveHit (A : Base Γ) (sg : depth good ≤ 1000)
    (yy : Pf Γ (.eq y x) 1000000) (uv : Pf Γ (.eq u v) (2^231+530000))
    (h : Pf Γ (CanHit good 0 y a u) 3200) :
    Pf Γ (CanHit good 0 x a v) (2^231+600000) := by
  have l := Order.AtRank.refl (k:=K) (by decide) A.eq a
  have q : Order.AtRank.Agree K Γ (three y a u) (three x a v) (2^231+530010) := by
    refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ fun i => i.elim0))
    · exact ⟨pad yy (by decide),pad (Order.AtRank.symm (by decide) A.eq yy) (by decide)⟩
    · exact ⟨pad l (by decide),pad l (by decide)⟩
    · exact ⟨pad uv (by decide),pad (Order.AtRank.symm (by decide) A.eq uv) (by decide)⟩
  have s := canHitSize (n:=3) sg (k:=0) (by decide) 0 1 2
  have p := Order.AtRank.congr A.eq (CanHit good 0 0 1 2)
    (by unfold K;omega) _ _ q (by decide)
  rw [canHitMap,canHitMap] at p
  exact pad (ap p h) (by omega)

theorem sameSource (A : Base Γ) (tag : Pf Γ (tagged 0 x j) 0)
    (sum : Pf Γ (plus i w j) 24) (h : Pf Γ (tagged 0 y k) 3200)
    (s : Pf Γ (plus i w k) 3200) : Pf Γ (.eq y x) 1000000 := by
  let P := tagged 0 y k
  have f := Force.addContext Γ P
  have r := Row.Rejection.Probe.Logic.Special.Counter.identify A s sum
  have t := Row.Unary.Lookup.boundCodeSame (a:=y) (b:=x) (i:=k)
    (A.map f) (get List.mem_cons_self) (pad (extra P tag) (by decide)) (extra P r)
  exact pad (t.inlineProof h) (by decide)

end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Truth
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericVariableUnique

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericVariableMove
section


/-! # Moving a variable lookup between the two assignments

The source and destination positions from the tracking relation are
uniquely determined by the two sums. The common value is uniquely
determined by the lookup on the original assignment alone.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Truth
open Q5Bounds.Q5.Lower
open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open LaverWA0 VonNeumannArithmetic CodeInduction
open Source.Forcing.Arithmetic.Test (tagged)
open Source.Forcing.Decoder (four)
open SetArithmetic (rename two three)
open GraphKit (depth depth_ex depth_and depth_rename)
open HistoryAgreement.Graph (Ground)
open Row.Rejection.Term (tripleMap)
open Row.MP.Witness.Reach (Base)
open Row.Rejection.Trail (Fits done)
open Strong (Pf K carry pad get ap extra room fit)
open Least (someIn)
open private Line.rename_number Line.rename_comp Line.rename_num Line.rename_pair Line.rename_plus
  Line.rename_and Line.rename_ex from Hub.ClassCost
open private Row.MP.parts from Hub.CodeRowMPContext
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {U T D H σ τ x y i j k z a N h p b w r u v : Fin n}
  {good : HF.Formula 1} {Q : HF.Formula n}

open Row.Rejection.Probe.Logic.Special.Counter
open private Row.Rejection.Probe.Logic.Special.Counter.identify
  Row.Rejection.Probe.Logic.Special.Counter.shiftSum
  from Hub.CodeRowLogicVacuous

theorem trackAtSize (U T σ τ i w r j k v : Fin n) :
    depth (trackAt U T σ τ i w r j k v) ≤ 200 := by
  have h (x y z : Fin n) : depth (plus x y z) = 77 := AddAdvance.graphDepth x y z
  simp only [trackAt,depth_and,AddAdvance.numDepth,h,valueSize]
  decide

theorem addTwice (A : Base Γ) (s₁ : Pf Γ (plus i w j) 24)
    (s₂ : Pf Γ (plus j r k) 24) (q₁ : Pf Γ (plus i w x) 3200)
    (q₂ : Pf Γ (plus x r y) 3200) : Pf Γ (.eq y k) (2^221) := by
  have h := Row.Rejection.Probe.Logic.Special.Counter.identify A q₁ s₁
  let P := plus x r y
  have f := Force.addContext Γ P
  have a (z : Fin n) := Order.AtRank.refl (k:=K) (by decide) (A.map f).eq z
  have b := Row.Rejection.Probe.Logic.Special.Counter.shiftSum (A.map f) (x:=x) (y:=r) (z:=y)
    (get List.mem_cons_self) (extra P h) (a r) (a y)
  exact pad (Row.Rejection.Probe.Logic.Special.Counter.identify A (b.inlineProof q₂) s₂) (by decide)

theorem valueCongr (A : Base Γ) (k' : Pf Γ (.eq y k) (2^221))
    (v' : Pf Γ (.eq v u) (2^231+530000))
    (a : Pf Γ (variableValue U T τ y v) 3200) :
    Pf Γ (variableValue U T τ k u) (2^231+540000) := by
  let l : Fin 5 → Fin n := Fin.cases U (four T τ y v)
  let r : Fin 5 → Fin n := Fin.cases U (four T τ k u)
  have b (z : Fin n) := Order.AtRank.refl (k:=K) (by decide) A.eq z
  have z : Order.AtRank.Agree K Γ l r (2^231+530010) := by
    refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ fun i => i.elim0))))
    · exact ⟨pad (b U) (by decide),pad (b U) (by decide)⟩
    · exact ⟨pad (b T) (by decide),pad (b T) (by decide)⟩
    · exact ⟨pad (b τ) (by decide),pad (b τ) (by decide)⟩
    · exact ⟨pad k' (by decide),pad (Order.AtRank.symm (by decide) A.eq k') (by decide)⟩
    · exact ⟨pad v' (by decide),pad (Order.AtRank.symm (by decide) A.eq v') (by decide)⟩
  have h := Order.AtRank.congr A.eq (variableValue 0 1 2 3 4)
    (by rw [valueSize]; decide) _ _ z (by decide)
  rw [valueMap,valueMap,valueSize] at h
  exact pad (ap h a) (by decide)

theorem transferAt (C : Env Γ U T σ) (s₁ : Pf Γ (plus i w j) 24)
    (s₂ : Pf Γ (plus j r k) 24) (a : Pf Γ (variableValue U T σ i u) 3200)
    (s : Pf Γ (trackAt U T σ τ i w r x y v) 24) :
    Pf Γ (variableValue U T τ k u) (2^231+540000) := by
  obtain ⟨_,h,_,z⟩ := Row.MP.parts s ((trackAtSize ..).trans (by decide))
  obtain ⟨_,h,_,z⟩ := Row.MP.parts h z
  obtain ⟨q₁,h,_,z⟩ := Row.MP.parts h z
  obtain ⟨q₂,h,_,z⟩ := Row.MP.parts h z
  obtain ⟨v₁,v₂,_⟩ := Row.MP.parts h z
  have e := addTwice C.base s₁ s₂ (pad q₁ (by decide)) (pad q₂ (by decide))
  exact valueCongr C.base e (uniqueValue C (pad v₁ (by decide)) a) (pad v₂ (by decide))

end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Truth
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericVariableMove

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericVariableTracked
section


/-! # Reading a tracked slot through both internally computed shifts -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Truth
open Q5Bounds.Q5.Lower
open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open LaverWA0 VonNeumannArithmetic CodeInduction
open Source.Forcing.Arithmetic.Test (tagged)
open Source.Forcing.Decoder (four)
open SetArithmetic (rename two three)
open GraphKit (depth depth_ex depth_and depth_rename)
open HistoryAgreement.Graph (Ground)
open Row.Rejection.Term (tripleMap)
open Row.MP.Witness.Reach (Base)
open Row.Rejection.Trail (Fits done)
open Strong (Pf K carry pad get ap extra room fit)
open Least (someIn)
open private Line.rename_number Line.rename_comp Line.rename_num Line.rename_pair Line.rename_plus
  Line.rename_and Line.rename_ex from Hub.ClassCost
open private Row.MP.parts from Hub.CodeRowMPContext
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {U T D H σ τ x y i j k z a N h p b w r u v : Fin n}
  {good : HF.Formula 1} {Q : HF.Formula n}

private theorem discardGuard {P : HF.Formula (n+1)} (s : depth P ≤ 1000)
    (q : depth Q ≤ 2000) (t : Pf Γ (someIn U P) e)
    (h : Pf (P :: Γ.map (rename Fin.succ)) (rename Fin.succ Q) d) :
    Pf Γ Q (max d e+80) := by
  let A := andF (.mem 0 U.succ) P
  have a : depth A ≤ 2000 := by simp only [A,depth_and,depth];omega
  have m : Pf (A :: Γ.map (rename Fin.succ)) A 0 := get List.mem_cons_self
  have p := m.right (fit (a.trans (by decide)))
  have b : Pf (P :: A :: Γ.map (rename Fin.succ)) (rename Fin.succ Q) d := by
    refine h.weaken ?_
    intro R r
    rcases List.mem_cons.mp r with rfl | w
    · exact List.mem_cons_self
    exact .tail _ (.tail _ w)
  exact pad (t.exE (p:=A) (q:=Q) (b.inlineProof p) (room (by rw [depth_ex];omega))
      (room (by omega))) (by omega)

private theorem withTrackAt (tr : Pf Γ (Tracks U T σ τ N w r) 0)
    (m : Pf Γ (.mem i N) 0) (li : Pf Γ (.mem i U) 8192) (q : depth Q ≤ 2000)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ x y v, Pf Δ (trackAt (f U) (f T) (f σ) (f τ) (f i) (f w) (f r) x y v) 24 →
        Pf Δ (rename f Q) d) :
    Pf Γ Q (d+9000) := by
  let g := shiftSlots n 3
  let R := trackAt (g U) (g T) (g σ) (g τ) (g i) (g w) (g r) 2 1 0
  let R₂ := someIn U.succ.succ R
  let R₁ := someIn U.succ R₂
  let Γ₁ := R₁ :: Γ.map (rename Fin.succ)
  let Γ₂ := R₂ :: Γ₁.map (rename Fin.succ)
  let Q₁ := rename Fin.succ Q
  let Q₂ := rename Fin.succ Q₁
  have e := Force.comp (Strong.bind Γ R₁)
    (Force.comp (Strong.bind Γ₁ R₂) (Strong.bind Γ₂ R))
  have t : Pf (R :: Γ₂.map (rename Fin.succ)) (rename Fin.succ Q₂) d := by
    simp only [Q₂,Q₁,Line.rename_comp]
    exact go e 2 1 0 (get List.mem_cons_self)
  have b : depth R ≤ 200 := trackAtSize ..
  have v₂ : Pf Γ₂ R₂ 0 := get List.mem_cons_self
  have v₁ : Pf Γ₁ R₁ 0 := get List.mem_cons_self
  have t₂ := discardGuard (P:=R) (U:=U.succ.succ) (Q:=Q₂)
    (by omega) (by simp only [Q₂,Q₁,depth_rename];omega) v₂ t
  have t₁ := discardGuard (P:=R₂) (U:=U.succ) (Q:=Q₁)
    (by unfold R₂; rw [someDepth];omega)
    (by simp only [Q₁,depth_rename];omega) v₁ t₂
  have h := (tr.allE i).enlarge (max_le le_rfl (fit ((tracksSize ..).trans (by decide)))) le_rfl
  simp only [rename,someIn,Line.rename_ex,Line.rename_and,trackAtMap] at h
  have a : Pf Γ (someIn U R₁) 8194 := ap (ap h li) m
  exact pad (discardGuard (P:=R₁) (U:=U)
    (by unfold R₁ R₂; simp only [someDepth]; omega) q a t₁) (by omega)

theorem trackedValue (C : Env Γ U T σ) (tr : Pf Γ (Tracks U T σ τ N w r) 0)
    (m : Pf Γ (.mem i N) 0) (li : Pf Γ (.mem i U) 8192)
    (s₁ : Pf Γ (plus i w j) 24) (s₂ : Pf Γ (plus j r k) 24)
    (l : Pf Γ (variableValue U T σ i u) 3200) :
    Pf Γ (variableValue U T τ k u) (2^231+549000) := by
  refine withTrackAt (d:=2^231+540000) tr m li (by rw [valueSize]; decide) ?_
  intro o Θ g e x y v row
  have a := carry e s₁
  have b := carry e s₂
  have c := carry e l
  rw [Line.rename_plus] at a b
  rw [valueMap] at c ⊢
  exact transferAt (C.map e) a b c row

end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Truth
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericVariableTracked

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericTrackIssue
section


/-! # Introducing the universal emission law at the translated assignment -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan
open Q5Bounds.Q5.Lower
open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open LaverWA0 VonNeumannArithmetic CodeInduction
open Source.Forcing.Arithmetic.Test (pairF numeralF tagged)
open Source.Forcing.Decoder (four)
open SetArithmetic (rename)
open GraphKit (depth depth_ex depth_and)
open HistoryAgreement.Graph (Ground)
open Row.Rejection.Term (tripleMap)
open Row.Rejection.Probe.Logic.Special.Alignment (index indexMap indexSize)
open Row.MP (sat satMap)
open private Line.rename_number Line.rename_num Line.rename_pair Line.rename_plus
  Line.rename_and Line.rename_ex from Hub.ClassCost
variable {n m d k j : Nat} {Γ : List (HF.Formula n)} {ρ : Fin k → Fin n}
   {U T D H σ τ x y i z a N h p b w r u v : Fin n} {good : HF.Formula 1}

namespace Truth
open Least (someIn)

open Strong (Pf K fit pad get carry)
open Row.Rejection.Trail (Fits done)
private theorem graphIntro
    (lt : Pf Γ (.mem τ U) 0)
    (go : ∀ {Δ : List (HF.Formula n)}, Force.extend id Γ Δ →
      Pf Δ (.mem τ U) 0 → Pf Δ (number r) 0 → Pf Δ (number z) 0 →
      Pf Δ (number p) 0 → Pf Δ (number h) 0 → Pf Δ (pairF r z h) 0 →
      Pf Δ (entryF 0 H h x p) 0 → Pf Δ (Tracks U T σ τ N w r) 0 →
      Pf Δ (agreement U T D p τ z u) d) :
    Pf Γ (graphCase H U T D σ N w x u τ r z p h) (d+24) := by
  let Δ := Tracks U T σ τ N w r :: entryF 0 H h x p :: pairF r z h ::
    number h :: number p :: number z :: number r :: Γ
  have e : Force.extend id Γ Δ := fun q b =>
    .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (Force.sameContext Γ q b)))))))
  have a := go e (carry e lt)
    (get (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self)))))))
    (get (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self))))))
    (get (.tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self)))))
    (get (.tail _ (.tail _ (.tail _ List.mem_cons_self))))
    (get (.tail _ (.tail _ List.mem_cons_self))) (get (.tail _ List.mem_cons_self))
    (get List.mem_cons_self)
  have sz := graphSize H U T D σ N w x u τ r z p h
  exact pad ((done a).imp.imp.imp.imp.imp.imp.imp (sz.trans (by decide))) (by omega)

private theorem closeEach {P : HF.Formula (n+1)} (sm : depth P ≤ 3500)
    (a : Pf (.mem 0 U.succ :: Γ.map (rename Fin.succ)) P d) :
    Pf Γ (each U P) (d+8) := by
  have h := (done a).imp.all
  exact pad (h (by rw [depth,depth,depth];omega)) (by omega)

theorem makeEmission
    (run : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ τ r z p h, Pf Δ (.mem τ (f U)) 0 → Pf Δ (number r) 0 → Pf Δ (number z) 0 →
      Pf Δ (number p) 0 → Pf Δ (number h) 0 → Pf Δ (pairF r z h) 0 →
      Pf Δ (entryF 0 (f H) h (f x) p) 0 →
      Pf Δ (Tracks (f U) (f T) (f σ) τ (f N) (f w) r) 0 →
      Pf Δ (agreement (f U) (f T) (f D) p τ z (f u)) d) :
    Pf Γ (emission H U T D σ N w x u) (d+256) := by
  let push {i : Nat} (L : List (HF.Formula i)) (s : Fin i) :=
    HF.Formula.mem 0 s.succ :: L.map (rename Fin.succ)
  have step {i : Nat} (L : List (HF.Formula i)) (s : Fin i) :
      Force.extend Fin.succ L (push L s) := Strong.bind _ _
  let l := push Γ U
  let m := push l U.succ
  let b := push m U.succ.succ
  let c := push b U.succ.succ.succ
  let e := push c U.succ.succ.succ.succ
  have ext := Force.comp (step l U.succ) (Force.comp (step m U.succ.succ)
    (Force.comp (step b U.succ.succ.succ) (step c U.succ.succ.succ.succ)))
  let f := shiftSlots n 5
  have side : Force.extend f Γ e := Force.comp (step Γ U) ext
  have low : Pf e (.mem 4 (f U)) 0 :=
    carry ext (get (p:=.mem 0 U.succ) List.mem_cons_self)
  have graph : Pf e (graphCase (f H) (f U) (f T) (f D) (f σ) (f N) (f w) (f x)
      (f u) 4 3 2 1 0) (d+24) := by
    apply graphIntro low
    intro Δ h
    exact run (Force.comp side h) 4 3 2 1 0
  have sz := graphSize (f H) (f U) (f T) (f D) (f σ) (f N) (f w) (f x) (f u)
    4 3 2 1 0
  have s := closeEach (Γ:=c) (U:=U.succ.succ.succ.succ) (sz.trans (by decide)) graph
  have t := closeEach (Γ:=b) (U:=U.succ.succ.succ) (by rw [eachDepth]; omega) s
  have j := closeEach (Γ:=m) (U:=U.succ.succ) (by simp only [eachDepth]; omega) t
  have k := closeEach (Γ:=l) (U:=U.succ) (by simp only [eachDepth]; omega) j
  have g := closeEach (Γ:=Γ) (U:=U) (by simp only [eachDepth]; omega) k
  exact pad g (by omega)

end Truth
end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericTrackIssue

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericTrackOutput
section


/-! # Packaging the chosen common numerical result -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan
open Q5Bounds.Q5.Lower
open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open LaverWA0 VonNeumannArithmetic CodeInduction
open Source.Forcing.Arithmetic.Test (pairF numeralF tagged)
open Source.Forcing.Decoder (four)
open SetArithmetic (rename)
open GraphKit (depth depth_ex depth_and)
open HistoryAgreement.Graph (Ground)
open Row.Rejection.Term (tripleMap)
open Row.Rejection.Probe.Logic.Special.Alignment (index indexMap indexSize)
open Row.MP (sat satMap)
open private Line.rename_number Line.rename_num Line.rename_pair Line.rename_plus
  Line.rename_and Line.rename_ex from Hub.ClassCost
variable {n m d k j : Nat} {Γ : List (HF.Formula n)} {ρ : Fin k → Fin n}
   {U T D H σ τ x y i z a N h p b w r u v : Fin n} {good : HF.Formula 1}

namespace Truth
open Least (someIn)

open Strong (Pf pad)
open Row.Rejection.Trail (Fits done)
variable {e b₁ b₂ : Nat}

theorem makeOutput (sg : depth good ≤ 1000)
    (live : Pf Γ (.mem u U) d) (num : Pf Γ (number u) e)
    (allStacks : Pf Γ (total good U T σ N w x u) b₁)
    (allTerms : Pf Γ (emission H U T D σ N w x u) b₂) :
    Pf Γ (someIn U (output good H.succ U.succ T.succ D.succ σ.succ N.succ w.succ x.succ 0))
      (max d (max e (max b₁ b₂))+100) := by
  have fit : Fits Γ (someIn U
      (output good H.succ U.succ T.succ D.succ σ.succ N.succ w.succ x.succ 0))
      (max d (max e (max b₁ b₂))+100) := by
    unfold someIn
    refine Fits.pad (Fits.some (d:=max d (max e (max b₁ b₂+24)+24)+24) u ?_) (by omega)
    rw [Line.rename_and,rename,outputMap]
    exact (done live).and ((done num).and ((done allStacks).and (done allTerms)))
  apply fit
  rw [someDepth]
  exact (Nat.add_le_add_right (outputSize sg ..) 6).trans (by decide)

end Truth
end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericTrackOutput

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericTrackSuccBase
section





/-! # The source successor and its interpretation as addition by one -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Truth
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic CodeInduction
open SetArithmetic (rename three)
open Strong (Pf K pad carry ap get extra)
open Source.Forcing.Arithmetic.Test (pairF numeralF)
open GraphKit (depth depth_rename)
open Search.Reflection.Operation.Forward.Joint (adjoinF)
open Row.Rejection.Trail (Fits done)
open private Line.rename_plus Line.rename_number Line.rename_num Line.rename_pair Line.rename_ex Line.rename_and
  from Hub.ClassCost
variable {n m d e k : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {g : Fin n → Fin m} {a u v w t i j x y z o r W N H D A R U T p b c σ τ τ' h j' r' z' u' : Fin n}
  {G : HF.Formula 1} {s : Fin 6 → Fin n} {Λ : List (HF.Formula 0)}
open Least (someIn)
open Row.MP (sat satMap satDepth)
open Row.MP.Witness.Reach (Base)
open Row.MP.Tag (mapPair mapLit)
open GraphKit (depth_and depth_ex)
open GuardRewrite (Bi)
open private Line.rename_comp from Hub.ClassCost
variable {Q : HF.Formula n}

structure SuccCode (Γ : List (HF.Formula n)) (x y z o t a b : Fin n) : Prop where
  zero : Pf Γ (numeralF z 0) 0
  one : Pf Γ (numeralF o 1) 0
  two : Pf Γ (numeralF t 2) 0
  first : Pf Γ (pairF x z a) 0
  second : Pf Γ (pairF o a b) 0
  code : Pf Γ (pairF t b y) 0

theorem SuccCode.map (v : SuccCode Γ x y z o t a b) (e : Force.extend g Γ Δ) :
    SuccCode Δ (g x) (g y) (g z) (g o) (g t) (g a) (g b) :=
  ⟨mapLit e v.zero,mapLit e v.one,mapLit e v.two,mapPair e v.first,
    mapPair e v.second,mapPair e v.code⟩

theorem plusOne (A : Base Γ) (no : Pf Γ (numeralF o 1) 0)
    (nu : Pf Γ (number u) 0) (step : Pf Γ (successor u v) 0) :
    Pf Γ (plus u o v) 8100 := by
  rw [numeralF,numeralF] at no
  refine Row.Unary.Alignment.takeBoth (d:=8000) no (of_decide_eq_true rfl)
    (by have h : depth (plus u o v) = 77 := AddAdvance.graphDepth u o v;omega) ?_
  intro Δ e emptyZ succZ
  rw [Line.rename_plus]
  have n : Pf Δ (numeralF 0 0) 0 := by rw [numeralF];exact emptyZ
  exact Row.Rejection.Flag.addAtOne (A.map e) n (pad succZ (by decide))
    (pad (Row.MP.numMap e nu) (by decide)) (carry e step)

theorem withSuccAt (A : Base Γ) (nu : Pf Γ (number u) 0)
    (sz : depth Q ≤ 2000)
    (go : ∀ {Δ : List (HF.Formula (n+1))}, Force.extend Fin.succ Γ Δ →
      Pf Δ (number 0) 0 → Pf Δ (successor u.succ 0) 0 → Pf Δ (rename Fin.succ Q) d) :
    Pf Γ Q (d+832) := by
  have x := DecoderArithmetic.Values.successorAt (x:=u) A.facts.data
    (nu.arithmetic (e:=512))
  exact pad (Row.Unary.Alignment.takeBoth (d:=d)
    (x.enlarge (show AddSeed.K ≤ Strong.K by decide) le_rfl)
    (of_decide_eq_true rfl) sz go) (by omega)

end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Truth
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericTrackSuccBase

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericTrackZeroLive
section





/-! # Every tracked index has a live term result -/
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
open private Line.rename_comp Line.rename_number Line.rename_num Line.rename_pair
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
variable {τ T h c l r R Y Z E : Fin n}

open private Row.Rejection.Term.Context Row.Rejection.Term.Context.mk Row.Rejection.Term.Context.fromTriple
  from Hub.CodeRowDecoderWitness

open Row.Rejection.Term (LookupRules readLookup writeLookup withLookup)
variable {Q : HF.Formula n}

theorem liveTriple (B : Tag.Supplied Γ G s Λ)
    (live : Pf Γ (.mem τ (s 2)) 0) (nc : Pf Γ (number c) 0)
    (v : Pf Γ (tripleF (s 4) c τ y) 0) :
    Pf Γ (.mem y (s 2)) (2^230) := by
  have r : LookupRules := ⟨fun g a h => readLookup g a h,
    fun g a b u v h => writeLookup g a b u v h⟩
  refine pad (withLookup (d:=2^229+49) (p:=.mem y (s 2)) r B.ground
    (of_decide_eq_true rfl) ?_) (by decide)
  intro m Δ f e L tl
  let C := B.map e
  let u : Row.Rejection.Term.Context Δ (f (s 2)) (f (s 4)) L (f τ) :=
    Row.Rejection.Term.Context.mk C.basis C.ground tl (pad C.terms (by decide)) (pad (carry e live) (by decide))
  have a := carry e v
  rw [tripleMap] at a
  exact (Row.Rejection.Term.Context.fromTriple u (pad (Row.MP.numMap e nc) (by decide)) a).1

theorem withVariable (B : Tag.Supplied Γ G s Λ)
    (paid : Row.Rejection.Term.law ∈ Λ) (live : Pf Γ (.mem τ (s 2)) 0)
    (nz : Pf Γ (number z) 0) (sz : depth Q ≤ 2000)
    (body : ∀ {m : Nat} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ y, Pf Δ (.mem y (f (s 2))) 0 →
        Pf Δ (variableValue (f (s 2)) (f (s 4)) (f τ) (f z) y) 0 → Pf Δ (rename f Q) d) :
    Pf Γ Q (max d (2^232)+2^230+20000) := by
  refine pad (Row.Unary.Alignment.withTagZero (d:=max d (2^232)+2^230+4000)
    B.basis (pad nz (by decide)) sz ?_) (by omega)
  intro m Δ f e c nc tag
  let C := B.map e
  have tot := Row.Rejection.Term.totality C.basis C.ground (C.laws _ paid)
    (pad C.terms (by decide)) (pad (carry e live) (by decide)) (pad nc (by decide))
  let P := tripleF (f (s 4)).succ c.succ (f τ).succ 0
  let Ω := P :: Δ.map (rename Fin.succ)
  let h := Strong.bind Δ P
  let v : Pf Ω P 0 := get List.mem_cons_self
  have nx := Row.MP.numMap h nc
  have ly := liveTriple (y:=0) (C.map h) (carry h (carry e live)) nx v
  have a := valueIntro (pad (Least.liveNum (C.map h).ground nx) (by decide)) (pad nx (by decide))
    (pad (mapTag h tag) (by decide)) (pad v (by decide))
  let L := HF.Formula.mem 0 (f (s 2)).succ
  let A := variableValue (f (s 2)).succ (f (s 4)).succ (f τ).succ (f z).succ 0
  let b := Force.comp (Force.addContext Ω L) (Force.addContext (L::Ω) A)
  have u := body (Force.comp (Force.comp e h) b) 0 (get (.tail _ List.mem_cons_self))
    (get List.mem_cons_self)
  have p := (u.inlineProof (extra L a)).inlineProof ly
  refine pad (tot.exE (p:=P) (q:=rename f Q) (e:=2^230+(3200+d)) ?_
    (room (by rw [depth_ex,GuardRewrite.Lookup.tripleDepth];decide))
    (room (by rw [depth_rename];omega))) (by omega)
  rw [Line.rename_comp]
  exact p

end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Truth
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericTrackZeroLive

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericEmitPushBase
section




/-! # Increasing a tracked stack index while preserving the recorded value -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Truth
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic CodeInduction
open SetArithmetic (rename three)
open Strong (Pf K pad carry ap get extra)
open Source.Forcing.Arithmetic.Test (pairF numeralF)
open GraphKit (depth depth_rename)
open Search.Reflection.Operation.Forward.Joint (adjoinF)
open Row.Rejection.Trail (Fits done)
open private Line.rename_plus Line.rename_number Line.rename_num Line.rename_pair Line.rename_ex Line.rename_and
  from Hub.ClassCost
variable {n m d e k : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {g : Fin n → Fin m} {a u v w t i j x y z o r W N H D A R U T p b c σ τ τ' h j' r' z' u' : Fin n}
  {G : HF.Formula 1} {s : Fin 6 → Fin n} {Λ : List (HF.Formula 0)}
open Least (someIn)
open Row.MP (sat satMap satDepth)
open Row.MP.Witness.Reach (Base)
open Row.MP.Tag (mapPair mapLit)
open GraphKit (depth_and depth_ex)
open GuardRewrite (Bi)
open private Line.rename_comp from Hub.ClassCost
variable {Q : HF.Formula n}

open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open private Row.MP.parts from Hub.CodeRowMPContext



private theorem pushValue (B : Tag.Supplied Γ G s Λ) (add : adjoinF ∈ Λ)
    (live : Pf Γ (.mem τ (s 2)) 0) (ord : Pf Γ (ordered a τ τ') 0)
    (live' : Pf Γ (.mem τ' (s 2)) 0) (ny : Pf Γ (number y) 0)
    (ny' : Pf Γ (number t) 0) (step : Pf Γ (successor y t) 0)
    (val : Pf Γ (variableValue (s 2) (s 4) τ y v) 0) :
    Pf Γ (andF (.mem v (s 2)) (variableValue (s 2) (s 4) τ' t v)) (2^233) := by
  refine pad (Row.Unary.Alignment.withTagZero (d:=2^232+2^230+5000)
    B.basis (pad ny' (by decide)) (by rw [depth_and,depth,valueSize]; decide) ?_) (by decide)
  intro m Δ g e c nc tag
  let C := B.map e
  have v₀ := carry e val
  have o := carry e ord
  rw [valueMap] at v₀
  rw [Order.renameOrdered] at o
  have live₂ : Pf Δ (.mem (g τ') (g (s 2))) 0 := carry e live'
  have h := olderValue C add (carry e live) o live₂ (Row.MP.numMap e ny) (c:=g t)
    (carry e step) tag v₀
  let P := tripleF (g (s 4)) c (g τ') (g v)
  let l := Force.addContext Δ P
  have z : Pf (P::Δ) P 0 := get List.mem_cons_self
  have ly := liveTriple (y:=g v) (C.map l) (extra P live₂) (extra P nc) z
  have out := valueIntro (pad (Least.liveNum (C.map l).ground (extra P nc)) (by decide))
    (pad (extra P nc) (by decide)) (pad (extra P tag) (by decide)) (pad z (by decide))
  rw [Line.rename_and,rename,valueMap]
  have q := ly.andI out (Strong.fit (by rw [depth_and,depth,valueSize];decide))
  exact pad (q.inlineProof h) (by decide)

private theorem nextSum (A : Base Γ) (l : Pf Γ (plus x r y) 150)
    (step : Pf Γ (successor r r') 0) (t₁ : Pf Γ (successor y t) 0) :
    Pf Γ (plus x r' t) 1600 := by
  let P := plus x r y
  have a := (A.map (Force.addContext Γ P)).facts.data
  have b := DecoderArithmetic.Unpair.advanceSum (x:=x) (i:=r) (z:=y) (j:=r') (v:=t) a
    (AddSeed.get List.mem_cons_self) (extra P step).arithmetic (extra P t₁).arithmetic
  exact pad ((b.enlarge (show AddSeed.K ≤ K by decide) le_rfl).inlineProof l) (by decide)

def trackEntry (U T σ τ i w r : Fin n) :=
  let g := shiftSlots n 3
  someIn U <| someIn U.succ <| someIn U.succ.succ <|
    trackAt (g U) (g T) (g σ) (g τ) (g i) (g w) (g r) 2 1 0

theorem trackEntryMap (g : Fin n → Fin m) :
    rename g (trackEntry U T σ τ i w r) =
    trackEntry (g U) (g T) (g σ) (g τ) (g i) (g w) (g r) := by
  simp only [trackEntry,someIn,Line.rename_ex,Line.rename_and,trackAtMap,rename]
  rfl

theorem trackEntrySize (U T σ τ i w r : Fin n) :
    depth (trackEntry U T σ τ i w r) ≤ 500 := by
  unfold trackEntry
  simp only [someDepth]
  have h := trackAtSize ((shiftSlots n 3) U) ((shiftSlots n 3) T) ((shiftSlots n 3) σ)
    ((shiftSlots n 3) τ) ((shiftSlots n 3) i) ((shiftSlots n 3) w) ((shiftSlots n 3) r) 2 1 0
  omega

private theorem setEntry (lx : Pf Γ (.mem x U) 1000) (lt : Pf Γ (.mem t U) 1000)
    (nx : Pf Γ (number x) 1000) (nt : Pf Γ (number t) 0)
    (l : Pf Γ (plus i w x) 1000) (r' : Pf Γ (plus x r t) 1600)
    (vs : Pf Γ (variableValue U T σ i v) 1000)
    (vt : Pf Γ (andF (.mem v U) (variableValue U T τ t v)) (2^233)) :
    Pf Γ (trackEntry U T σ τ i w r) (2^233+600) := by
  obtain ⟨lv,v',_⟩ := Row.MP.parts vt (by rw [depth_and,depth,valueSize];decide)
  have out : Fits Γ (trackEntry U T σ τ i w r) (2^233+600) := by
    unfold trackEntry someIn
    apply Fits.pad (d:=_)
    · apply Fits.some x
      simp only [Line.rename_and,Line.rename_ex,trackAtMap,rename]
      apply Fits.and (done lx)
      apply Fits.some t
      simp only [Line.rename_and,Line.rename_ex,trackAtMap,rename]
      apply Fits.and (done lt)
      apply Fits.some v
      simp only [Line.rename_and,trackAtMap,rename]
      exact (done lv).and ((done nx).and ((done nt).and ((done l).and
        ((done r').and ((done vs).and (done v'))))))
    · decide
  exact out ((trackEntrySize ..).trans (by decide))

end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Truth
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericEmitPushBase
