import YarnI3.Order

/-!
A first-order syntax for primitive recursive functions.
The recursion argument, initial value, and update are expressions.
The update has the counter and previous value as two extra inputs.
-/
namespace YarnI3

def cons {X : Type} {n : Nat} (a : X) (x : Fin n → X) : Fin (n+1) → X :=
  Fin.cases a x

@[simp] theorem cons_zero {X : Type} {n : Nat} (a : X) (x : Fin n → X) : cons a x 0 = a := rfl
@[simp] theorem cons_succ {X : Type} {n : Nat} (a : X) (x : Fin n → X) (j : Fin n) :
    cons a x j.succ = x j := rfl

inductive PR : Nat → Type where
  | zero {n} : PR n
  | arg {n} (j : Fin n) : PR n
  | succ {n} (f : PR n) : PR n
  | loop {n} (count init : PR n) (step : PR (n+2)) : PR n

namespace PR
variable {n m : Nat}

def eval : {n : Nat} → PR n → (Fin n → Nat) → Nat
  | _, .zero, _ => 0
  | _, .arg i, x => x i
  | _, .succ p, x => p.eval x + 1
  | _, .loop a z f, x =>
    Nat.rec (z.eval x) (fun i y => f.eval (cons i (cons y x))) (a.eval x)

def up (f : Fin n → Fin m) : Fin (n+1) → Fin (m+1) := cons 0 (fun i => (f i).succ)

def rename : {n m : Nat} → PR n → (Fin n → Fin m) → PR m
  | _, _, .zero, _ => .zero
  | _, _, .arg i, f => .arg (f i)
  | _, _, .succ p, f => .succ (p.rename f)
  | _, _, .loop a z p, f => .loop (a.rename f) (z.rename f) (p.rename (up (up f)))

theorem eval_rename (p : PR n) (f : Fin n → Fin m) (x : Fin m → Nat) :
    (p.rename f).eval x = p.eval (fun i => x (f i)) := by
  induction p generalizing m with
  | zero | arg => rfl
  | succ p ih => rw [rename,eval,ih,eval]
  | loop a z g ha hz hg =>
    rw [rename,eval,ha,hz,eval]
    have step (i y : Nat) :
        (g.rename (up (up f))).eval (cons i (cons y x)) =
          g.eval (cons i (cons y fun j => x (f j))) := by
      rw [hg]
      apply congrArg g.eval
      funext j
      cases j using Fin.cases with
      | zero => rfl
      | succ k => cases k using Fin.cases <;> rfl
    simp only [step]

def lift (s : Fin n → PR m) : Fin (n+1) → PR (m+1) :=
  cons (.arg 0) (fun i => (s i).rename Fin.succ)

theorem eval_lift (s : Fin n → PR m) (x : Fin m → Nat) (a : Nat) :
    (fun j => (lift s j).eval (cons a x)) = cons a (fun i => (s i).eval x) := by
  funext j
  cases j using Fin.cases with
  | zero => rfl
  | succ i => exact eval_rename (s i) Fin.succ (cons a x)

def subst : {n m : Nat} → PR n → (Fin n → PR m) → PR m
  | _, _, .zero, _ => .zero
  | _, _, .arg i, s => s i
  | _, _, .succ p, s => .succ (p.subst s)
  | _, _, .loop a z p, s => .loop (a.subst s) (z.subst s) (p.subst (lift (lift s)))

/-- Closure under arbitrary simultaneous composition. -/
theorem eval_subst (p : PR n) (s : Fin n → PR m) (x : Fin m → Nat) :
    (p.subst s).eval x = p.eval (fun i => (s i).eval x) := by
  induction p generalizing m with
  | zero | arg => rfl
  | succ p ih => rw [subst,eval,ih,eval]
  | loop a z g ha hz hg =>
    rw [subst,eval,ha,hz,eval]
    simp only [hg,eval_lift]

def recurse (z : PR n) (f : PR (n+2)) : PR (n+1) :=
  .loop (.arg 0) (z.rename Fin.succ) (f.rename (up (up Fin.succ)))

theorem eval_recurse (z : PR n) (f : PR (n+2)) (x : Fin n → Nat) (k : Nat) :
    (recurse z f).eval (cons k x) =
      Nat.rec (z.eval x) (fun i y => f.eval (cons i (cons y x))) k := by
  rw [recurse,eval,eval_rename,eval,cons_zero]
  have step (i y : Nat) :
      (f.rename (up (up Fin.succ))).eval (cons i (cons y (cons k x))) =
        f.eval (cons i (cons y x)) := by
    rw [eval_rename]
    apply congrArg f.eval
    funext j
    cases j using Fin.cases with
    | zero => rfl
    | succ j => cases j using Fin.cases <;> rfl
  simp only [step,cons_succ]

end PR

/-- Both tests accept at zero. Subdomains, including empty ones, are allowed. -/
structure Presentation where
  domain : PR 1
  compare : PR 2

namespace Presentation
variable (D : Presentation)

def member (x : Nat) : Prop := D.domain.eval (cons x Fin.elim0) = 0
def before (x y : Nat) : Prop := D.compare.eval (cons x (cons y Fin.elim0)) = 0
abbrev Elem := {x // D.member x}
def lt (x y : D.Elem) : Prop := D.before x.val y.val
def sound : Prop := Linear D.lt ∧ WellFounded D.lt
def order (h : D.sound) : WO := ⟨D.Elem,D.lt,h.1,h.2⟩

end Presentation
end YarnI3
