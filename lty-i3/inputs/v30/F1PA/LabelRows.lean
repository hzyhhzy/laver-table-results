import F1PA.SignDiagram
/-! §16. The ordinary label language after quotient by Eq. These rows
precede the quotient by bisimulation. Only classes given by an actual
first-order expression may be cut out of a row. -/
namespace F1PA.Labels
open F1PA.Reading
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 6500
variable {X Y M : Type} {x y z a b c d u v s t p q w : X}

structure Board (X : Type) where
  child : X → X → Prop
  read : X → X → X → Prop

namespace Board
variable (B : Board X)
variable {n : Nat}
abbrev Vars (X : Type) (n : Nat) := Fin n → X
abbrev base {X : Type} {n : Nat} (e : Vars X (n+1)) := fun i : Fin n => e i.succ

inductive Arg : {n : Nat} → (Vars X n → X) → Prop
  | pos {n : Nat} (i : Fin n) : Arg (fun e => e i)
  | lit {n : Nat} (x : X) : Arg (n:=n) (fun _ => x)

/-- Ordinary definability with parameters. Quantification is first order
and the only atoms are label identity, membership of rows, and R. -/
inductive Expr : {n : Nat} → (Vars X n → Prop) → Prop
  | id {n : Nat} {f g : Vars X n → X} : Arg f → Arg g → Expr (fun e => f e = g e)
  | mem {n : Nat} {f g : Vars X n → X} : Arg f → Arg g → Expr (fun e => B.child (f e) (g e))
  | tri {n : Nat} {f g h : Vars X n → X} : Arg f → Arg g → Arg h →
      Expr (fun e => B.read (f e) (g e) (h e))
  | neg {n : Nat} {P : Vars X n → Prop} : Expr P → Expr (fun e => ¬P e)
  | both {n : Nat} {P Q : Vars X n → Prop} : Expr P → Expr Q → Expr (fun e => P e ∧ Q e)
  | either {n : Nat} {P Q : Vars X n → Prop} : Expr P → Expr Q → Expr (fun e => P e ∨ Q e)
  | arr {n : Nat} {P Q : Vars X n → Prop} : Expr P → Expr Q → Expr (fun e => P e → Q e)
  | iff {n : Nat} {P Q : Vars X n → Prop} : Expr P → Expr Q → Expr (fun e => P e ↔ Q e)
  | ex {n : Nat} {P : Vars X n → X → Prop} :
      Expr (fun e => P (base e) (e 0)) → Expr (fun e => ∃ x, P e x)
  | all {n : Nat} {P : Vars X n → X → Prop} :
      Expr (fun e => P (base e) (e 0)) → Expr (fun e => ∀ x, P e x)

macro "row_formula" : tactic =>
  `(tactic| repeat' first
    | apply F1PA.Labels.Board.Arg.pos
    | apply F1PA.Labels.Board.Arg.lit
    | apply F1PA.Labels.Board.Expr.mem
    | apply F1PA.Labels.Board.Expr.tri
    | apply F1PA.Labels.Board.Expr.id
    | apply F1PA.Labels.Board.Expr.neg
    | apply F1PA.Labels.Board.Expr.both
    | apply F1PA.Labels.Board.Expr.either
    | apply F1PA.Labels.Board.Expr.iff
    | apply F1PA.Labels.Board.Expr.arr
    | apply F1PA.Labels.Board.Expr.ex
    | apply F1PA.Labels.Board.Expr.all)

def unary (P : X → Prop) := B.Expr (n:=1) (fun e => P (e 0))
def binary (P : X → X → Prop) := B.Expr (n:=2) (fun e => P (e 0) (e 1))
def Transitive (s : X) := ∀ x, B.child x s → ∀ y, B.child y x → B.child y s
def Exact (s : X) (P : X → Prop) := ∀ u, B.child u s ↔ P u

/-- These three assertions concern ordinary labels only. In particular
there are no set-theoretic ordered pairs in the square axiom. -/
structure Rich : Prop where
  cover : ∀ x y, ∃ s, B.Transitive s ∧ B.child x s ∧ B.child y s
  cut : ∀ s P, B.unary P → ∃ t, B.Exact t (fun x => B.child x s ∧ P x)
  square : ∀ s P, B.binary P → ∃ t, ∀ x y, B.child x s → B.child y s →
    (B.read t x y ↔ P x y)

def Bad (s : X) := ∀ x, B.child x s → ∃ y, B.child y s ∧ B.child y x
def W (x : X) := ¬ ∃ s, B.child x s ∧ B.Bad s
def Matches (F : X → X → Prop) (x y : X) :=
  (∀ u, B.child u x → ∃ v, B.child v y ∧ F u v) ∧
  (∀ v, B.child v y → ∃ u, B.child u x ∧ F u v)
def Bisim (F : X → X → Prop) := ∀ x y, F x y → B.Matches F x y
def rel (s t x y : X) := B.child x s ∧ B.child y s ∧ B.read t x y
def Sim (x y : X) := ∃ s t, B.rel s t x y ∧ B.Bisim (B.rel s t)

theorem w_formula : B.unary B.W := by
  unfold unary W Bad
  row_formula

theorem sim_formula : B.binary B.Sim := by
  unfold binary Sim Bisim Matches rel
  row_formula

end Board

end
end F1PA.Labels

