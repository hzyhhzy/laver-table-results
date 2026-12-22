import Q5Bounds.Frontend.Logic
import Hub.Meter
import Hub.GraphRank
import Q5Bounds.Q5.Lower.GraphOuter
import Mathlib.Data.Nat.Pairing
import Q5Bounds.Q5.Lower.MatrixCode

-- BEGIN Q5Bounds.Q5.Lower.Frontend.LogicCost
section



/-! Compositional charges for open derived rules. These lemmas allow
symbolic estimates without expanding a previously checked proof. -/
namespace Q5Bounds.Frontend.Proof
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
variable {F : Ctx} {Γ : Assumptions F} {p q r : Form F}

@[simp] theorem height_useLemma (d : Proof [] p) (Δ : Assumptions F) :
    (d.useLemma (Δ := Δ)).height = d.height + Δ.length := by
  induction Δ with
  | nil => rfl
  | cons a Δ ih =>
    change ((d.useLemma (Δ := Δ)).weaken a).height = _
    rw [height,ih,List.length_cons,Nat.add_assoc]

@[simp] theorem rank_useLemma (d : Proof [] p) (Δ : Assumptions F) :
    (d.useLemma (Δ := Δ)).rank = d.rank := by
  induction Δ with
  | nil => rfl
  | cons a Δ ih =>
    change ((d.useLemma (Δ := Δ)).weaken a).rank = _
    rw [rank,ih]

@[simp] theorem height_cut (d : Proof Γ p) (body : Proof (p :: Γ) q) :
    (d.cut body).height = max d.height (body.height + 1) + 1 := by
  rw [cut,height,height]

@[simp] theorem rank_cut (d : Proof Γ p) (body : Proof (p :: Γ) q) :
    (d.cut body).rank = max d.rank (max body.rank (formulaRank (p.imp q))) := by
  rw [cut,rank,rank]

@[simp] theorem height_andI (a : Proof Γ p) (b : Proof Γ q) :
    (andI a b).height = max b.height (a.height + 1) + 1 := by
  simp only [andI,height,Nat.max_zero]

@[simp] theorem rank_andI (a : Proof Γ p) (b : Proof Γ q) :
    (andI a b).rank = max b.rank (max a.rank (formulaRank (p.imp (q.imp (p.conj q))))) := by
  simp only [andI,rank]

@[simp] theorem height_iffI (a : Proof Γ (p.imp q)) (b : Proof Γ (q.imp p)) :
    (iffI a b).height = max b.height (a.height + 1) + 1 := by
  simp only [iffI,height,Nat.max_zero]

@[simp] theorem rank_iffI (a : Proof Γ (p.imp q)) (b : Proof Γ (q.imp p)) :
    (iffI a b).rank = max b.rank (max a.rank (formulaRank ((p.imp q).imp ((q.imp p).imp (p.iff q))))) := by
  simp only [iffI,rank]

@[simp] theorem height_contradiction (a : Proof Γ p) (b : Proof Γ p.neg) :
    (contradiction a b).height = max b.height (a.height + 1) + 1 := by
  simp only [contradiction,height,Nat.max_zero]

@[simp] theorem rank_contradiction (a : Proof Γ p) (b : Proof Γ p.neg) :
    (contradiction a b).rank = max b.rank (max a.rank (formulaRank (p.imp (p.neg.imp .falsum)))) := by
  simp only [contradiction,rank]

@[simp] theorem height_left (d : Proof Γ (p.conj q)) :
    d.left.height = d.height + 1 := by
  simp only [left,height,Nat.max_zero]

@[simp] theorem rank_left (d : Proof Γ (p.conj q)) :
    d.left.rank = max d.rank (formulaRank ((p.conj q).imp p)) := by
  simp only [left,rank]

@[simp] theorem height_right (d : Proof Γ (p.conj q)) :
    d.right.height = d.height + 1 := by
  simp only [right,height,Nat.max_zero]

@[simp] theorem rank_right (d : Proof Γ (p.conj q)) :
    d.right.rank = max d.rank (formulaRank ((p.conj q).imp q)) := by
  simp only [right,rank]

@[simp] theorem height_forward (d : Proof Γ (p.iff q)) :
    d.forward.height = d.height + 1 := by
  simp only [forward,height,Nat.max_zero]

@[simp] theorem rank_forward (d : Proof Γ (p.iff q)) :
    d.forward.rank = max d.rank (formulaRank ((p.iff q).imp (p.imp q))) := by
  simp only [forward,rank]

@[simp] theorem height_backward (d : Proof Γ (p.iff q)) :
    d.backward.height = d.height + 1 := by
  simp only [backward,height,Nat.max_zero]

@[simp] theorem rank_backward (d : Proof Γ (p.iff q)) :
    d.backward.rank = max d.rank (formulaRank ((p.iff q).imp (q.imp p))) := by
  simp only [backward,rank]

end Q5Bounds.Frontend.Proof
end
-- END Q5Bounds.Q5.Lower.Frontend.LogicCost

-- BEGIN Q5Bounds.Q5.Lower.GraphClauses
section


namespace Q5Bounds.Q5.Lower.GraphKit
open LaverWA0
open SetArithmetic (rename)
open VonNeumannArithmetic (entry andF ex)

inductive Clause where
  | move {n : Nat} (P : HF.Formula n)
  | reflect {n : Nat} (P : HF.Formula (n+1))

namespace Clause
variable {k n : Nat} {V : Type*}

/- Quantifying a whole tuple leaves the previous k parameters in place.
The fresh variables are addressed by slot, the old ones by keep. -/
private def block {k : Nat} : (n : Nat) → HF.Formula (k+n) → HF.Formula k
  | 0, P => P
  | n+1, P => block n (.all P)

private def keep {k : Nat} : (n : Nat) → Fin k → Fin (k+n)
  | 0 => id
  | n+1 => Fin.succ ∘ keep n

private def slot {k : Nat} : (n : Nat) → Fin n → Fin (k+n)
  | 0 => Fin.elim0
  | n+1 => Fin.cases 0 (Fin.succ ∘ slot n)

private def extend (ρ : Fin k → V) : (n : Nat) → (Fin n → V) → Fin (k+n) → V
  | 0, _ => ρ
  | n+1, x => Fin.cases (x 0) (extend ρ n (x ∘ Fin.succ))

private theorem at_keep (ρ : Fin k → V) (x : Fin n → V) (i : Fin k) :
    extend ρ n x (keep n i) = ρ i := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih (x ∘ Fin.succ)

private theorem at_slot (ρ : Fin k → V) (x : Fin n → V) (i : Fin n) :
    extend ρ n x (slot n i) = x i := by
  induction n with
  | zero => exact i.elim0
  | succ n ih => exact Fin.cases rfl (fun j => ih (x ∘ Fin.succ) j) i

private def each {k : Nat} : {n : Nat} → (Fin n → HF.Formula k) → HF.Formula k
  | 0, _ => .imp .bot .bot
  | _+1, f => andF (f 0) (each (f ∘ Fin.succ))

private def dom (e x : Fin k) : HF.Formula k := ex (entry e.succ x.succ 0)

private def moveLaw (P : HF.Formula n) : HF.Formula 1 :=
  let e := keep (k := 1+n) n (keep (k := 1) n 0)
  let x := keep (k := 1+n) n ∘ slot (k := 1) n
  let y := slot (k := 1+n) n
  let left := rename x P
  let right := rename y P
  block n (block n (.imp (each (fun i => entry e (x i) (y i)))
    (andF (.imp left right) (.imp right left))))

private def reflectLaw (P : HF.Formula (n+1)) : HF.Formula 1 :=
  let e := keep (k := 1) n 0
  let x := slot (k := 1) n
  let body := rename (Fin.cases 0 (Fin.succ ∘ x)) P
  block n (.imp (each (fun i => dom e (x i)))
    (.imp (ex body) (ex (andF (dom e.succ 0) body))))

def law : Clause → HF.Formula 1
  | .move P => moveLaw P
  | .reflect P => reflectLaw P

def laws : List Clause → HF.Formula 1
  | [] => .imp .bot .bot
  | c :: cs => andF (law c) (laws cs)

def test : Clause → Test
  | .move P => ambientTest P
  | .reflect P => failureTest (.imp P .bot)

def tests (cs : List Clause) : List Test := cs.map test

/-- Number of input parameters, excluding the reflected witness. -/
def arity : Clause → Nat
  | @move n _ | @reflect n _ => n

def complexity : Clause → Nat
  | .move P => depth P
  | .reflect P => depth P

theorem test_bound (c : Clause) : c.test.size ≤ 8*c.complexity + 12*c.arity + 60 := by
  cases c with
  | move P =>
    rw [test,complexity,arity]
    have := ambientTest_bound P
    omega
  | reflect P =>
    rw [test,complexity,arity]
    have t := failureTest_bound (.imp P .bot)
    rw [depth,depth] at t
    omega

theorem size_tests {cs : List Clause} {D K : Nat}
    (bound : ∀ c ∈ cs, c.complexity ≤ D ∧ c.arity ≤ K) :
    size (tests cs) ≤ 8*D + 12*K + 60 + 6*cs.length := by
  induction cs with
  | nil => change 24 ≤ _; omega
  | cons c cs ih =>
    obtain ⟨a,b⟩ := List.forall_mem_cons.mp bound
    specialize ih b
    rw [show tests (c :: cs) = c.test :: tests cs from rfl,size,List.length_cons]
    have := test_bound c
    omega

private theorem depth_block (P : HF.Formula (k+n)) :
    depth (block (k := k) n P) = depth P + n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [block,ih,depth]; omega

private theorem depth_each {D : Nat} (f : Fin n → HF.Formula k)
    (bound : ∀ i, depth (f i) ≤ D) : depth (each f) ≤ D + 3*n + 1 := by
  induction n with
  | zero => change 1 ≤ _; omega
  | succ n ih =>
    have prev := ih (f ∘ Fin.succ) (fun i => bound i.succ)
    rw [each,depth_and]
    have := bound 0
    omega

private theorem depth_move (P : HF.Formula n) :
    depth (moveLaw P) ≤ depth P + 5*n + 40 := by
  let e := keep (k := 1+n) n (keep (k := 1) n 0)
  let x := keep (k := 1+n) n ∘ slot (k := 1) n
  let y := slot (k := 1+n) n
  have g := depth_each (D := 24) (fun i => entry e (x i) (y i)) (fun _ => le_rfl)
  dsimp only [e,x,y] at g
  simp only [moveLaw,depth_block,depth,depth_and,depth_rename]
  omega

private theorem depth_reflect (P : HF.Formula (n+1)) :
    depth (reflectLaw P) ≤ depth P + 5*n + 40 := by
  have d (e x : Fin (1+n+1)) : depth (dom e x) = 27 := rfl
  have g := depth_each (D := 27) (fun i => dom (keep (k := 1) n 0) (slot (k := 1) n i))
    (fun _ => le_rfl)
  simp only [reflectLaw,depth_block,depth,depth_ex,depth_and,depth_rename,d]
  omega

theorem depth_law (c : Clause) : depth c.law ≤ c.complexity + 5*c.arity + 40 := by
  cases c with
  | move P => exact depth_move P
  | reflect P => exact depth_reflect P

/-- Logical depth of the pure formula before the hereditary interpretation. -/
theorem depth_laws {cs : List Clause} {D K : Nat}
    (bound : ∀ c ∈ cs, c.complexity ≤ D ∧ c.arity ≤ K) :
    depth (laws cs) ≤ D + 5*K + 40 + 3*cs.length := by
  induction cs with
  | nil => change 1 ≤ _; omega
  | cons c cs ih =>
    obtain ⟨a,b⟩ := List.forall_mem_cons.mp bound
    specialize ih b
    rw [laws,depth_and,List.length_cons]
    have := depth_law c
    omega

end Clause
end Q5Bounds.Q5.Lower.GraphKit
end
-- END Q5Bounds.Q5.Lower.GraphClauses

-- BEGIN Q5Bounds.Q5.Lower.UniformCut
section


/-! # The arithmetic test and its fixed graph setup -/

namespace Q5Bounds.Q5.Lower.Fixed
open YesMetaZFC.Logic.FirstOrder
open Item1IntrinsicQuantified (N)
open Item1SchemaChallenge (sig)

abbrev Check := Formula sig [N,N] []

abbrev setup (ts : List GraphKit.Test) := GraphKit.sentence (GraphKit.standard ts)

end Q5Bounds.Q5.Lower.Fixed
end
-- END Q5Bounds.Q5.Lower.UniformCut

-- BEGIN Q5Bounds.Q5.Lower.UniformCost
section



/-! # The graph test budget and the answer relation -/

namespace Q5Bounds.Q5.Lower.Fixed
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus GraphKit
open NumericalEndpoint (translate)
open Replay (localLimit)

theorem margin (n : Nat) : 10000 + 1024*n ≤ localLimit n := by
  have le : n ≤ expand n :=
    Nat.le_trans (Nat.le_of_lt Nat.lt_two_pow_self)
      (Nat.le_trans (Nat.le_of_lt Nat.lt_two_pow_self) (Nat.le_of_lt Nat.lt_two_pow_self))
  have room : expand n + 100 ≤ (expand n + 100)^10 := by
    simpa only [Nat.pow_one] using Nat.pow_le_pow_right
      (show 0 < expand n + 100 by omega) (show 1 ≤ 10 by decide)
  exact Nat.le_trans (by omega : 10000 + 1024*n ≤ 10^12 * (expand n + 100)^10)
    (Nat.le_of_lt Nat.lt_two_pow_self)

structure Fits (cs : List Clause) (L : Nat) : Prop where
  length : cs.length ≤ L
  clauses : ∀ c ∈ cs, c.complexity ≤ L ∧ c.arity ≤ L

def Answers (T : Theory WholenessProof.lang) (R : Check) :=
  ∀ {p : Matrix}, RawEndpoint.Bounded p → ∀ D : Request T p,
    ∀ n, GuardedInput.holds (translate R) n (ProofCode.input D) → witnessed p n

end Q5Bounds.Q5.Lower.Fixed
end
-- END Q5Bounds.Q5.Lower.UniformCost

-- BEGIN Q5Bounds.Q5.Lower.MatrixEvalSyntax
section


/-! Expressions and predicate evaluation for finite arithmetic tables. -/

namespace Q5Bounds.Q5.Lower.MatrixEval

inductive Op where
  | add | mul | pair

inductive E where
  | var (i : Nat)
  | lit (n : Nat)
  | bin (op : Op) (x y : E)

inductive P where
  | eq (x y : E)
  | lt (x y : E)
  | neg (p : P)
  | both (p q : P)
  | either (p q : P)
  | imp (p q : P)
  | iff (p q : P)
  | all (i : Nat) (p : P)
  | ex (i : Nat) (p : P)

def Op.eval : Op → Nat → Nat → Nat
  | .add => Nat.add
  | .mul => Nat.mul
  | .pair => Nat.pair

def E.eval (ρ : Nat → Nat) : E → Nat
  | .var i => ρ i
  | .lit n => n
  | .bin op x y => op.eval (x.eval ρ) (y.eval ρ)

def extend (ρ : Nat → Nat) (i x j : Nat) := if j = i then x else ρ j

def P.eval (ρ : Nat → Nat) : P → Prop
  | .eq x y => x.eval ρ = y.eval ρ
  | .lt x y => x.eval ρ < y.eval ρ
  | .neg p => ¬ p.eval ρ
  | .either p q => p.eval ρ ∨ q.eval ρ
  | .both p q => p.eval ρ ∧ q.eval ρ
  | .imp p q => p.eval ρ → q.eval ρ
  | .iff p q => p.eval ρ ↔ q.eval ρ
  | .all i p => ∀ x, p.eval (extend ρ i x)
  | .ex i p => ∃ x, p.eval (extend ρ i x)

end Q5Bounds.Q5.Lower.MatrixEval
end
-- END Q5Bounds.Q5.Lower.MatrixEvalSyntax

-- BEGIN Q5Bounds.Q5.Lower.MatrixEvalRows
section



/-! Local correctness of a partial evaluation table. Entries for
quantifiers only have to cover their bounded range. A term bound under
one or two weakenings is evaluated with dummy values in the extra slots. -/

namespace Q5Bounds.Q5.Lower.MatrixEval
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open Item1SchemaChallenge (sig fullModel)
open Item1IntrinsicQuantified (N)
open CodePair (join)
open MatrixCode (term form)

class Coding (α : Type) where
  num : Nat → α
  pair : α → α → α

instance : Coding Nat := ⟨id,join⟩
instance : Coding E := ⟨.lit,.bin .pair⟩
open Coding

section
variable {α : Type} [Coding α]
def bvar (i : α) := pair (num 0) i
def app (f : Nat) (args : α) := pair (num 2) (pair (num f) args)
def zero (α : Type) [Coding α] : α := app 0 (num 0)
def succ (x : α) := app 1 (pair x (num 0))
def binary (f : Nat) (x y : α) := app f (pair x (pair y (num 0)))
def op (f : Nat) (x y : α) := pair (num f) (pair x y)
def equal (x y : α) := pair (num 3) (pair (num 0) (pair x y))
def quant (tag : Nat) (p : α) := pair (num tag) (pair (num 0) p)
def ltCode (x y : α) := quant 10 (equal (binary 2 x (succ (bvar (num 0)))) y)
def exCode (t p : α) := quant 10 (op 5 (ltCode (bvar (num 1)) t) p)
def allCode (t p : α) := quant 9 (op 7 (ltCode (bvar (num 1)) t) p)
end

abbrev Rows := Nat → Nat → Nat → Prop

/-- The first argument of a row is the syntax, the second the stack
of bound variables and the third the value. Formula values mean true
exactly when they are 1. -/
structure Valid (T A : Rows) : Prop where
  here : ∀ x a b : Nat, T (bvar 0) (pair x a) b → b = x
  there : ∀ i x a b : Nat, T (bvar (i+1)) (pair x a) b → T (bvar i) a b
  zero : ∀ a b, T (zero Nat) a b → b = 0
  succ : ∀ x a b, T (succ x) a b → ∃ u, T x a u ∧ b = u+1
  add : ∀ x y a b, T (binary 2 x y) a b → ∃ u v, T x a u ∧ T y a v ∧ b = u+v
  mul : ∀ x y a b, T (binary 3 x y) a b → ∃ u v, T x a u ∧ T y a v ∧ b = u*v
  top : ∀ a b, A (pair 1 0) a b → b = 1
  bot : ∀ a b, A (pair 0 0) a b → ¬ b = 1
  eq : ∀ x y a b, A (equal x y) a b →
    ∃ u v, T x a u ∧ T y a v ∧ (b = 1 ↔ u = v)
  lt : ∀ x y a b, A (ltCode x y) a b →
    ∃ u v, T x (pair 0 a) u ∧ T y (pair 0 a) v ∧ (b = 1 ↔ u < v)
  neg : ∀ x a b, A (pair 4 x) a b → ∃ u, A x a u ∧ (b = 1 ↔ ¬u = 1)
  and : ∀ x y a b, A (op 5 x y) a b →
    ∃ u v, A x a u ∧ A y a v ∧ (b = 1 ↔ u = 1 ∧ v = 1)
  or : ∀ x y a b, A (op 6 x y) a b →
    ∃ u v, A x a u ∧ A y a v ∧ (b = 1 ↔ u = 1 ∨ v = 1)
  imp : ∀ x y a b, A (op 7 x y) a b →
    ∃ u v, A x a u ∧ A y a v ∧ (b = 1 ↔ (u = 1 → v = 1))
  iff : ∀ x y a b, A (op 8 x y) a b →
    ∃ u v, A x a u ∧ A y a v ∧ (b = 1 ↔ (u = 1 ↔ v = 1))
  ex : ∀ t p a b, A (exCode t p) a b →
    ∃ w, T t (pair 0 (pair 0 a)) w ∧
      ((b = 1 → ∃ i, i < w ∧ A p (pair i a) 1) ∧
       (¬ b = 1 → ∀ i, i < w → A p (pair i a) 0))
  all : ∀ t p a b, A (allCode t p) a b →
    ∃ w, T t (pair 0 (pair 0 a)) w ∧
      ((b = 1 → ∀ i, i < w → A p (pair i a) 1) ∧
       (¬ b = 1 → ∃ i, i < w ∧ A p (pair i a) 0))

abbrev Assignment (B : SortContext sig) := Env fullModel B []
variable {B : SortContext sig} {T A : Rows} {a b : Nat} {η : Assignment B}

def Fits (T : Rows) (η : Assignment B) (a : Nat) :=
  ∀ (i : Variable B N) n, T (bvar i.index) a n → n = η.boundVal i

def bind (η : Assignment B) (x : Nat) : Assignment (N::B) :=
  @Env.pushBound sig fullModel B [] N η x

theorem Fits.bind (h : Fits T η a) (ok : Valid T A) (x : Nat) :
    Fits T (MatrixEval.bind η x) (pair x a) := by
  intro i n hit
  cases i with
  | here => exact ok.here _ _ _ hit
  | there i => exact h i n (ok.there i.index x a n hit)

abbrev Arg (B : SortContext sig) := Term sig B [] N

theorem term_value (ok : Valid T A) (env : Fits T η a) :
    (t : Arg B) → ∀ n, T (term t) a n → n = t.eval η
  | .bvar i, n, hit => env i n hit
  | .fvar i, _, _ => nomatch i
  | .app Item1SchemaChallenge.Func.zero .nil, n, hit => ok.zero a n hit
  | .app Item1SchemaChallenge.Func.succ (.cons x .nil), n, hit => by
    obtain ⟨u,h,e⟩ := ok.succ (term x) a n hit
    exact e.trans (congrArg Nat.succ (term_value ok env x u h))
  | .app Item1SchemaChallenge.Func.add (.cons x (.cons y .nil)), n, hit => by
    obtain ⟨u,v,h,k,e⟩ := ok.add (term x) (term y) a n hit
    exact e.trans (congrArg₂ Nat.add (term_value ok env x u h) (term_value ok env y v k))
  | .app Item1SchemaChallenge.Func.mul (.cons x (.cons y .nil)), n, hit => by
    obtain ⟨u,v,h,k,e⟩ := ok.mul (term x) (term y) a n hit
    exact e.trans (congrArg₂ Nat.mul (term_value ok env x u h) (term_value ok env y v k))
termination_by t _ _ => t.size
decreasing_by all_goals simp only [FirstOrder.Term.size,Arguments.size]; omega

def readArg (t : Arg B) (η : Assignment B) : Nat := t.eval η
abbrev shift (t : Arg B) : Arg (N::B) := t.weakenBound N

theorem shift_value (t : Arg B) (η : Assignment B) (x : Nat) :
    readArg (shift t) (bind η x) = readArg t η :=
  Term.eval_weakenBound ..

theorem less_iff (x y : Arg B) (η : Assignment B) :
    (RawEndpoint.lt x y).satisfies η ↔ readArg x η < readArg y η := by
  change (∃ n : Nat, readArg (shift x) (bind η n) + (n+1) = readArg (shift y) (bind η n)) ↔ _
  simp only [shift_value]
  constructor
  · rintro ⟨n,h⟩; omega
  · intro h; exact ⟨readArg y η - readArg x η - 1,by omega⟩

theorem limit_iff (t : Arg B) (η : Assignment B) (i : Nat) :
    (RawEndpoint.lt (.bvar .here) (shift t)).satisfies (bind η i) ↔ i < readArg t η := by
  rw [less_iff,shift_value]
  rfl

theorem twice (ok : Valid T A) (env : Fits T η a) (t : Arg B) (w : Nat)
    (h : T (term (shift (shift t))) (pair 0 (pair 0 a)) w) :
    w = readArg t η := by
  have eq : w = readArg (shift (shift t)) (bind (bind η 0) 0) :=
    term_value ok ((env.bind ok 0).bind ok 0) _ w h
  rwa [shift_value,shift_value] at eq

open private Q5Bounds.Q5.Lower.MatrixCode.func Q5Bounds.Q5.Lower.MatrixCode.kind
  from Q5Bounds.Q5.Lower.MatrixCode

theorem form_lt (x y : Arg B) :
    form (RawEndpoint.lt x y) = ltCode (term (shift x)) (term (shift y)) := by
  simp only [RawEndpoint.lt,form,term,MatrixCode.terms,Q5Bounds.Q5.Lower.MatrixCode.func,Q5Bounds.Q5.Lower.MatrixCode.kind,
    ltCode,quant,equal,binary,app,succ,bvar,shift,N,Variable.index]
  rfl

theorem form_ex (t : Arg B) (p : Formula sig (N::B) []) :
    form (.existsE N ((RawEndpoint.lt (.bvar .here) (shift t)).conj p)) =
      exCode (term (shift (shift t))) (form p) := by
  rw [form,form,form_lt]
  rfl

theorem form_all (t : Arg B) (p : Formula sig (N::B) []) :
    form (.forallE N ((RawEndpoint.lt (.bvar .here) (shift t)).imp p)) =
      allCode (term (shift (shift t))) (form p) := by
  rw [form,form,form_lt]
  rfl

set_option maxHeartbeats 600000 in
theorem row_value (ok : Valid T A) (env : Fits T η a) {p : Formula sig B []}
    (hp : RawEndpoint.Bounded p) (hit : A (form p) a b) :
    b = 1 ↔ p.satisfies η := by
  induction hp generalizing a b with
  | top => exact ⟨fun _ => trivial,fun _ => ok.top a b hit⟩
  | bot => exact ⟨ok.bot a b hit,False.elim⟩
  | eq x y =>
    obtain ⟨u,v,r,s,e⟩ := ok.eq (term x) (term y) a b hit
    exact e.trans (Iff.of_eq (congrArg₂ (Eq (α := Nat)) (term_value ok env x u r) (term_value ok env y v s)))
  | less x y =>
    rw [form_lt] at hit
    obtain ⟨u,v,r,s,e⟩ := ok.lt (term (shift x)) (term (shift y)) a b hit
    have ru : u = readArg (shift x) (bind η 0) := term_value ok (env.bind ok 0) _ u r
    have rv : v = readArg (shift y) (bind η 0) := term_value ok (env.bind ok 0) _ v s
    rw [less_iff,e,ru,rv,shift_value,shift_value]
  | @neg B p _ ih =>
    obtain ⟨u,r,e⟩ := ok.neg (form p) a b hit
    exact e.trans (not_congr (ih env r))
  | @and B p q _ _ ih jh =>
    obtain ⟨u,v,r,s,e⟩ := ok.and (form p) (form q) a b hit
    exact e.trans (and_congr (ih env r) (jh env s))
  | @or B p q _ _ ih jh =>
    obtain ⟨u,v,r,s,e⟩ := ok.or (form p) (form q) a b hit
    exact e.trans (or_congr (ih env r) (jh env s))
  | @imp B p q _ _ ih jh =>
    obtain ⟨u,v,r,s,e⟩ := ok.imp (form p) (form q) a b hit
    exact e.trans (imp_congr (ih env r) (jh env s))
  | @iff B p q _ _ ih jh =>
    obtain ⟨u,v,r,s,e⟩ := ok.iff (form p) (form q) a b hit
    exact e.trans (iff_congr (ih env r) (jh env s))
  | @exLt B p t _ ih =>
    rw [form_ex] at hit
    obtain ⟨w,r,yes,no⟩ := ok.ex (term (shift (shift t))) (form p) a b hit
    rw [twice ok env t w r] at yes no
    constructor
    · intro h
      obtain ⟨i,lt,row⟩ := yes h
      exact ⟨i,(limit_iff t η i).mpr lt,(ih (env.bind ok i) row).mp rfl⟩
    · rintro ⟨i,lt,v⟩
      by_contra bad
      exact Nat.zero_ne_one ((ih (env.bind ok i) (no bad i ((limit_iff t η i).mp lt))).mpr v)
  | @allLt B p t _ ih =>
    rw [form_all] at hit
    obtain ⟨w,r,yes,no⟩ := ok.all (term (shift (shift t))) (form p) a b hit
    rw [twice ok env t w r] at yes no
    constructor
    · intro h i lt
      exact (ih (env.bind ok i) (yes h i ((limit_iff t η i).mp lt))).mp rfl
    · intro h
      by_contra bad
      obtain ⟨i,lt,row⟩ := no bad
      exact Nat.zero_ne_one ((ih (env.bind ok i) row).mpr (h i ((limit_iff t η i).mpr lt)))

theorem accepts {p : Matrix} (ok : Valid T A) (hp : RawEndpoint.Bounded p) (n : Nat)
    (h : A (MatrixCode.encode p) (pair n 0) 1) : witnessed p n := by
  have base : Fits T (Env.empty (M := fullModel)) 0 := fun i => nomatch i
  exact (row_value ok (base.bind ok n) hp h).mp rfl

end Q5Bounds.Q5.Lower.MatrixEval
end
-- END Q5Bounds.Q5.Lower.MatrixEvalRows

-- BEGIN Q5Bounds.Q5.Lower.MatrixEval
section


/-! A fixed arithmetic formula for reading a certified answer.
The number parameters of the relation are the proposed answer and
the matrix code. The table and all its intermediate values are local
to the formula. Neither the table nor its bound is a clock input. -/

namespace Q5Bounds.Q5.Lower.MatrixEval
open LaverWA0 CutoffCompactness ScopeCalculus
open Coding

/-- Below a finite length, a row is present if the indicated residue
is 1. Soundness does not require every choice of residues to occur. -/
def rows (l d m k : Nat) : Rows := fun p a b =>
  let r := pair k (pair p (pair a b))
  r < l ∧ ∃ q, d = q * (m * (r+1) + 1) + 1

namespace Table
def x : E := .var 5
def y : E := .var 6
def a : E := .var 7
def b : E := .var 8
def u : E := .var 9
def v : E := .var 10
def plus (i j : E) := E.bin .add i j
def times (i j : E) := E.bin .mul i j
def one : E := .lit 1
def z : E := .lit 0
def yes (i : E) := P.eq i one

def row (k : Nat) (p s w : E) : P :=
  let r := pair (E.lit k) (pair p (pair s w))
  let modulus := plus (times (.var 4) (plus r one)) one
  .both (.lt r (.var 2)) (.ex 11 (.eq (.var 3) (plus (times (.var 11) modulus) one)))

def t := row 0
def f := row 1

def under (p : P) : P := .all 7 (.all 8 p)
def unary (p : P) : P := .all 5 (under p)
def two (p : P) : P := .all 5 (.all 6 (under p))
def out (p : P) : P := .ex 9 p
def both (p : P) : P := out (.ex 10 p)

def tm (tag : Nat) (value : E) : P :=
  two (.imp (t (binary tag x y) a b)
    (both (.both (t x a u) (.both (t y a v) (.eq b value)))))

def testTerms : P :=
  .both (unary (.imp (t (bvar z) (pair x a) b) (.eq b x))) <|
  .both (two (.imp (t (bvar (plus x one)) (pair y a) b) (t (bvar x) a b))) <|
  .both (under (.imp (t (zero E) a b) (.eq b z))) <|
  .both (unary (.imp (t (succ x) a b) (out (.both (t x a u) (.eq b (plus u one)))))) <|
  .both (tm 2 (plus u v)) (tm 3 (times u v))

def atom (code s : E) (value : P) : P :=
  two (.imp (f code a b)
    (both (.both (t x s u) (.both (t y s v) (.iff (yes b) value)))))

def connective (k : Nat) (value : P) : P :=
  two (.imp (f (op k x y) a b)
    (both (.both (f x a u) (.both (f y a v) (.iff (yes b) value)))))

def someChild (w : E) : P := .ex 10 (.both (.lt v u) (f y (pair v a) w))
def allChildren (w : E) : P := .all 10 (.imp (.lt v u) (f y (pair v a) w))

def binder (code : E) (good bad : P) : P :=
  two (.imp (f code a b) (out (.both (t x (pair z (pair z a)) u)
    (.both (.imp (yes b) good) (.imp (.neg (yes b)) bad)))))

def testFormulas : P :=
  .both (under (.imp (f (pair one z) a b) (yes b))) <|
  .both (under (.imp (f (pair z z) a b) (.neg (yes b)))) <|
  .both (atom (equal x y) a (.eq u v)) <|
  .both (atom (ltCode x y) (pair z a) (.lt u v)) <|
  .both (unary (.imp (f (pair (.lit 4) x) a b)
    (out (.both (f x a u) (.iff (yes b) (.neg (yes u))))))) <|
  .both (connective 5 (.both (yes u) (yes v))) <|
  .both (connective 6 (.either (yes u) (yes v))) <|
  .both (connective 7 (.imp (yes u) (yes v))) <|
  .both (connective 8 (.iff (yes u) (yes v))) <|
  .both (binder (exCode x y) (someChild one) (allChildren z))
        (binder (allCode x y) (allChildren one) (someChild z))

def accept : P :=
  .ex 2 <| .ex 3 <| .ex 4 <| .both testTerms <|
    .both testFormulas (f (.var 1) (pair (.var 0) z) one)

def context (ρ : Nat → Nat) (l d m : Nat) := extend (extend (extend ρ 2 l) 3 d) 4 m

theorem row_eval (ρ : Nat → Nat) (k : Nat) (p s w : E) :
    (row k p s w).eval ρ ↔
    pair k (pair (p.eval ρ) (pair (s.eval ρ) (w.eval ρ))) < ρ 2 ∧
      ∃ q, ρ 3 = q * (ρ 4 * (pair k (pair (p.eval (extend ρ 11 q))
        (pair (s.eval (extend ρ 11 q)) (w.eval (extend ρ 11 q)))) + 1) + 1) + 1 := by rfl

theorem pair_eval (ρ : Nat → Nat) (i j : E) :
    (pair i j).eval ρ = pair (i.eval ρ) (j.eval ρ) := rfl

theorem num_eval (ρ : Nat → Nat) (i : Nat) :
    (num (α := E) i).eval ρ = (num (α := Nat) i) := rfl

set_option maxHeartbeats 1400000 in
theorem valid {ρ : Nat → Nat} {l d m : Nat}
    (tOK : testTerms.eval (context ρ l d m))
    (fOK : testFormulas.eval (context ρ l d m)) : Valid (rows l d m 0) (rows l d m 1) := by
  simp (config := { decide := true }) only [testTerms,testFormulas,t,f,tm,atom,connective,
    allChildren,someChild,binder,context,unary,two,under,out,both,x,y,a,b,u,v,yes,z,
    row_eval,plus,times,one,op,binary,exCode,allCode,ltCode,bvar,succ,zero,app,equal,quant,
    P.eval,E.eval,Op.eval,pair_eval,num_eval,extend,if_true,if_false] at tOK fOK
  obtain ⟨t₀,t₁,t₂,t₃,t₄,t₅⟩ := tOK
  obtain ⟨f₀,f₁,f₂,f₃,f₄,f₅,f₆,f₇,f₈,f₉,f₁₀⟩ := fOK
  exact ⟨t₀,t₁,t₂,t₃,t₄,t₅,f₀,f₁,f₂,f₃,f₄,f₅,f₆,f₇,f₈,f₉,f₁₀⟩

theorem accepted {ρ : Nat → Nat} (yes : accept.eval ρ) :
    ∃ T A, Valid T A ∧ A (ρ 1) (pair (ρ 0) 0) 1 := by
  obtain ⟨l,d,m,ts,fs,hit⟩ := yes
  exact ⟨_,_,valid (ρ := ρ) (l := l) (d := d) (m := m) ts fs,hit⟩

end Table

end Q5Bounds.Q5.Lower.MatrixEval
end
-- END Q5Bounds.Q5.Lower.MatrixEval
