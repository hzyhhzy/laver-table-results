import YarnI3.Primitive

/-! Ordinary composition and primitive recursion, with an exact syntactic section for the
compact syntax used to compile set-theoretic formulas. This avoids relying on correctness
of extensional change of presentations inside nonstandard models. -/
namespace YarnI3

namespace PR
variable {n m : Nat}

theorem cancel_up (f : Fin n → Fin m) (g : Fin m → PR n) (h : ∀ i, g (f i) = arg i) :
    ∀ i, lift g (up f i) = arg i := by
  intro i
  cases i using Fin.cases with
  | zero => rfl
  | succ j =>
    change (g (f j)).rename Fin.succ = _
    rw [h]
    rfl

theorem cancel (p : PR n) (f : Fin n → Fin m) (g : Fin m → PR n)
    (h : ∀ i, g (f i) = arg i) : (p.rename f).subst g = p := by
  induction p generalizing m with
  | zero => rfl
  | arg i => exact h i
  | succ p ih => rw [rename,subst,ih f g h]
  | loop a z e ha hz he =>
    rw [rename,subst,ha f g h,hz f g h,he _ _ (cancel_up _ _ (cancel_up _ _ h))]

theorem plug (a z : PR n) (f : PR (n+2)) :
    (recurse z f).subst (cons a arg) = loop a z f := by
  let g : Fin (n+1) → PR n := cons a arg
  have h : ∀ i, g i.succ = arg i := fun _ => rfl
  change (recurse z f).subst g = _
  rw [recurse,subst,cancel z Fin.succ g h,
    cancel f _ _ (cancel_up _ _ (cancel_up _ _ h))]
  rfl

end PR

inductive Scheme : Nat → Type where
  | zero {n} : Scheme n
  | succ : Scheme 1
  | proj {n} (i : Fin n) : Scheme n
  | comp {n m} (f : Scheme m) (args : Fin m → Scheme n) : Scheme n
  | recN {n} (base : Scheme n) (step : Scheme (n+2)) : Scheme (n+1)

namespace Scheme
variable {n m : Nat}

def eval : {n : Nat} → Scheme n → (Fin n → Nat) → Nat
  | _, .zero, _ => 0
  | _, .succ, x => x 0 + 1
  | _, .proj i, x => x i
  | _, .comp f args, x => f.eval (fun i => (args i).eval x)
  | _, .recN z f, x =>
    let y := fun i => x i.succ
    Nat.rec (z.eval y) (fun i v => f.eval (cons i (cons v y))) (x 0)

def compile : {n : Nat} → Scheme n → PR n
  | _, .zero => .zero
  | _, .succ => .succ (.arg 0)
  | _, .proj i => .arg i
  | _, .comp f args => f.compile.subst fun i => (args i).compile
  | _, .recN z f => PR.recurse z.compile f.compile

theorem cons_eta {X : Type} (x : Fin (n+1) → X) :
    cons (x 0) (fun i => x i.succ) = x := by
  funext i
  cases i using Fin.cases <;> rfl

theorem eval_compile (p : Scheme n) (x : Fin n → Nat) : p.compile.eval x = p.eval x := by
  induction p with
  | zero | succ | proj => rfl
  | comp f args hf ha =>
    simp only [compile,PR.eval_subst,hf,ha,eval]
  | recN z f hz hf =>
    conv => lhs; arg 2; rw [← cons_eta x]
    rw [compile,PR.eval_recurse,eval]
    simp only [hz,hf]

end Scheme

namespace PR
variable {n : Nat}

def expand : {n : Nat} → PR n → Scheme n
  | _, .zero => .zero
  | _, .arg i => .proj i
  | _, .succ f => .comp .succ (fun _ => f.expand)
  | _, .loop a z f => .comp (.recN z.expand f.expand) (cons a.expand Scheme.proj)

theorem compile_expand (p : PR n) : p.expand.compile = p := by
  induction p with
  | zero | arg => rfl
  | succ p ih =>
    change PR.succ p.expand.compile = _
    rw [ih]
  | loop a z f ha hz hf =>
    have h : (fun i => (cons a.expand Scheme.proj i).compile) = cons a PR.arg := by
      funext i
      cases i using Fin.cases with
      | zero => exact ha
      | succ _ => rfl
    rw [expand,Scheme.compile,Scheme.compile,h,hz,hf,plug]

theorem eval_expand (p : PR n) (x : Fin n → Nat) : p.expand.eval x = p.eval x := by
  rw [← Scheme.eval_compile,compile_expand]

end PR

structure Ordinary where
  domain : Scheme 1
  compare : Scheme 2

def Ordinary.compile (p : Ordinary) : Presentation :=
  ⟨p.domain.compile,p.compare.compile⟩

def Presentation.expand (p : Presentation) : Ordinary :=
  ⟨p.domain.expand,p.compare.expand⟩

theorem Presentation.compile_expand (p : Presentation) : p.expand.compile = p := by
  rw [Presentation.expand,Ordinary.compile]
  simp only [PR.compile_expand]

end YarnI3
