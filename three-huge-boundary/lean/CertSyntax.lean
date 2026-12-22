import Q5Bounds.Q5.Lower.Request
import Q5Bounds.Foundation.Logic.FirstOrder.Derivation.Substitution.Semantics

/-!
# Bounded arithmetic with numbered registers

This is a small notation for writing a particular matrix in the language of
the proof bound. Binders shadow one register. Compilation to actual bound
variables includes a proof of boundedness and a semantic correctness proof.
The only free input to an exported matrix is its certificate bound.
-/
set_option autoImplicit false
namespace Q5Bounds.Cert
open YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open Item1SchemaChallenge (sig fullModel)
open Item1IntrinsicQuantified (N)
open LaverWA0.RawEndpoint (Bounded)
open Q5.Lower

inductive E
  | reg (i : Nat)
  | lit (n : Nat)
  | add (x y : E)
  | mul (x y : E)

inductive P
  | eq (x y : E)
  | lt (x y : E)
  | rem (a b r : E)
  | neg (p : P)
  | and (p q : P)
  | or (p q : P)
  | imp (p q : P)
  | ex (i : Nat) (t : E) (p : P)
  | all (i : Nat) (t : E) (p : P)

abbrev Store := Nat → Nat
def put (s : Store) (i x : Nat) : Store := fun j => if j = i then x else s j

def E.val (s : Store) : E → Nat
  | .reg i => s i
  | .lit n => n
  | .add a b => a.val s + b.val s
  | .mul a b => a.val s * b.val s

def P.holds (s : Store) : P → Prop
  | .eq a b => a.val s = b.val s
  | .lt a b => a.val s < b.val s
  | .rem a b r => r.val s < b.val s ∧ a.val s % b.val s = r.val s
  | .neg p => ¬ p.holds s
  | .and p q => p.holds s ∧ q.holds s
  | .or p q => p.holds s ∨ q.holds s
  | .imp p q => p.holds s → q.holds s
  | .ex i t p => ∃ x < t.val s, p.holds (put s i x)
  | .all i t p => ∀ x < t.val s, p.holds (put s i x)

variable {B : SortContext sig}
abbrev Num (B : SortContext sig) := FirstOrder.Term sig B [] N
abbrev Loc (B : SortContext sig) := Nat → Num B
abbrev ModelEnv (B : SortContext sig) := Env fullModel B []

def shift (l : Loc B) (i : Nat) : Loc (N::B) :=
  fun j => if j = i then .bvar .here else (l j).weakenBound N

def numeral : Nat → Num B
  | 0 => .app (σ:=sig) .zero .nil
  | n+1 => .app (σ:=sig) .succ (.cons (numeral n) .nil)

def E.term (l : Loc B) : E → Num B
  | .reg i => l i
  | .lit n => numeral n
  | .add a b => .app (σ:=sig) .add (.cons (a.term l) (.cons (b.term l) .nil))
  | .mul a b => .app (σ:=sig) .mul (.cons (a.term l) (.cons (b.term l) .nil))


def modFormula (a b r : Num B) : Formula sig B [] :=
  let lim : Num B := .app (σ:=sig) .succ (.cons a .nil)
  let prod : Num (N::B) := .app (σ:=sig) .mul
    (.cons (b.weakenBound N) (.cons (.bvar .here) .nil))
  let sum : Num (N::B) := .app (σ:=sig) .add
    (.cons (r.weakenBound N) (.cons prod .nil))
  .conj (LaverWA0.RawEndpoint.lt r b) (.existsE N (.conj
    (LaverWA0.RawEndpoint.lt (.bvar .here) (lim.weakenBound N))
    (.equal sum (a.weakenBound N))))

theorem bounded_mod (a b r : Num B) : Bounded (modFormula a b r) :=
  .and (.less _ _) (.exLt (.app (σ:=sig) .succ (.cons a .nil)) (.eq _ _))

def P.compile : {B : SortContext sig} → Loc B → P → Formula sig B []
  | _, l, .eq a b => .equal (a.term l) (b.term l)
  | _, l, .lt a b => LaverWA0.RawEndpoint.lt (a.term l) (b.term l)
  | _, l, .rem a b r => modFormula (a.term l) (b.term l) (r.term l)
  | _, l, .neg p => .neg (p.compile l)
  | _, l, .and p q => .conj (p.compile l) (q.compile l)
  | _, l, .or p q => .disj (p.compile l) (q.compile l)
  | _, l, .imp p q => .imp (p.compile l) (q.compile l)
  | _, l, .ex i t p => .existsE N (.conj (LaverWA0.RawEndpoint.lt (.bvar .here) ((t.term l).weakenBound N))
      (p.compile (shift l i)))
  | _, l, .all i t p => .forallE N (.imp (LaverWA0.RawEndpoint.lt (.bvar .here) ((t.term l).weakenBound N))
      (p.compile (shift l i)))

theorem P.bounded (p : P) (l : Loc B) : Bounded (p.compile l) := by
  induction p generalizing B with
  | eq => exact .eq _ _
  | lt => exact .less _ _
  | rem => exact bounded_mod _ _ _
  | neg _ ih => exact .neg (ih _)
  | and _ _ ih jh => exact .and (ih _) (jh _)
  | or _ _ ih jh => exact .or (ih _) (jh _)
  | imp _ _ ih jh => exact .imp (ih _) (jh _)
  | ex i t _ ih => exact .exLt (t.term l) (ih (shift l i))
  | all i t _ ih => exact .allLt (t.term l) (ih (shift l i))

def values (l : Loc B) (e : ModelEnv B) : Store := fun i => (l i).eval e
def push (e : ModelEnv B) (x : Nat) : ModelEnv (N::B) := e.pushBound (sort := N) x

theorem weaken (a : Num B) (e : ModelEnv B) (x : Nat) :
    (a.weakenBound N).eval (push e x) = a.eval e :=
  Term.eval_weakenBound (σ:=sig) (M:=fullModel) (introduced:=N) (sort:=N) e x a

theorem values_shift (l : Loc B) (i x : Nat) (e : ModelEnv B) :
    values (shift l i) (push e x) = put (values l e) i x := by
  funext j
  unfold values shift put
  by_cases k : j = i
  · rw [if_pos k,if_pos k]
    rfl
  · rw [if_neg k,if_neg k,weaken]

theorem evalNumeral (e : ModelEnv B) (n : Nat) :
    (numeral n).eval e = n := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg Nat.succ ih

theorem E.correct (a : E) (l : Loc B) (e : ModelEnv B) :
    (a.term l).eval e = a.val (values l e) := by
  induction a with
  | reg => rfl
  | lit n => exact evalNumeral e n
  | add _ _ ih jh => exact congrArg₂ Nat.add ih jh
  | mul _ _ ih jh => exact congrArg₂ Nat.mul ih jh

theorem ltCorrect (a b : Num B) (e : ModelEnv B) :
    (LaverWA0.RawEndpoint.lt a b).satisfies e ↔ (a.eval e : Nat) < b.eval e := by
  change (∃ x : Nat, ((a.weakenBound N).eval (push e x) : Nat) + (x+1) =
    (b.weakenBound N).eval (push e x)) ↔ _
  simp only [weaken]
  change (∃ x : Nat, (a.eval e : Nat) + (x+1) = b.eval e) ↔ _
  have step (u v : Nat) : (∃ x : Nat, u + (x+1) = v) ↔ u < v := by
    constructor
    · rintro ⟨x,hx⟩
      omega
    · intro h
      exact ⟨v-u-1,by omega⟩
  exact step _ _

private theorem mod_spec (a b r : Nat) :
    (r < b ∧ ∃ q < a+1, r + b*q = a) ↔ (r < b ∧ a % b = r) := by
  constructor
  · rintro ⟨lt,q,_,e⟩
    exact ⟨lt,by rw [← e,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt lt]⟩
  · rintro ⟨lt,he⟩
    exact ⟨lt,a/b,Nat.lt_succ_of_le (Nat.div_le_self _ _),he ▸ Nat.mod_add_div a b⟩

private theorem mod_correct (a b r : Num B) (e : ModelEnv B) :
    (modFormula a b r).satisfies e ↔ ((r.eval e : Nat) < b.eval e ∧
      (a.eval e : Nat) % b.eval e = r.eval e) := by
  refine Iff.trans ?_ (mod_spec (a.eval e) (b.eval e) (r.eval e))
  let lim : Num B := .app (σ:=sig) .succ (.cons a .nil)
  unfold modFormula
  rw [Formula.satisfies,ltCorrect,Formula.satisfies]
  apply and_congr_right
  intro _
  apply exists_congr
  intro q
  rw [Formula.satisfies,ltCorrect]
  change ((q : Nat) < (lim.weakenBound N).eval (push e q) ∧
    ((r.weakenBound N).eval (push e q) : Nat) + (b.weakenBound N).eval (push e q) * q =
       (a.weakenBound N).eval (push e q)) ↔ _
  rw [weaken,weaken,weaken,weaken]
  rfl

theorem P.correct (p : P) (l : Loc B) (e : ModelEnv B) :
    (p.compile l).satisfies e ↔ p.holds (values l e) := by
  induction p generalizing B with
  | eq a b => rw [compile,Formula.satisfies,E.correct,E.correct,holds]
  | lt a b => rw [compile,ltCorrect,E.correct,E.correct,holds]
  | rem a b r => rw [compile,mod_correct,E.correct,E.correct,E.correct,holds]
  | neg _ ih => rw [compile,Formula.satisfies,ih,holds]
  | and _ _ ih jh | or _ _ ih jh | imp _ _ ih jh =>
    rw [compile,Formula.satisfies,ih,jh,holds]
  | ex i t p ih =>
    rw [compile,Formula.satisfies,holds]
    apply exists_congr
    intro x
    change _ ∧ (p.compile (shift l i)).satisfies (push e x) ↔ _
    rw [ih,values_shift]
    apply and_congr_left
    intro _
    rw [ltCorrect]
    change (x : Nat) < ((t.term l).weakenBound N).eval (push e x) ↔ _
    rw [weaken,E.correct]
  | all i t p ih =>
    rw [compile,Formula.satisfies,holds]
    apply forall_congr'
    intro x
    change (_ → (p.compile (shift l i)).satisfies (push e x)) ↔ _
    rw [ih,values_shift]
    apply imp_congr_left
    rw [ltCorrect]
    change (x : Nat) < ((t.term l).weakenBound N).eval (push e x) ↔ _
    rw [weaken,E.correct]

def matrix (p : P) : Matrix := p.compile (fun _ => .bvar .here)
theorem bounded (p : P) : Bounded (matrix p) := p.bounded _
theorem read (p : P) (w : Nat) : witnessed (matrix p) w ↔ p.holds (fun _ => w) :=
  p.correct (fun _ => .bvar .here) (push Env.empty w)

end Q5Bounds.Cert
