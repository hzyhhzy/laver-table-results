import F1PA.FixedAxioms
/-! The same expression on two label segments. The additional binary
symbol denotes a single translated matrix with fixed parameters. Its
internal code is allowed to be nonstandard. -/
namespace F1PA.Labels
open F1PA.Reading
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 6500
variable {X Y M : Type} {x y z a b c d u v s t p q w : X}

namespace Board
open F1PA.Labels.Board
variable (B : Board X) (C : Board Y) (f : X → Y)
variable (P : X → X → Prop) (Q : Y → Y → Prop)

inductive Parallel : {n : Nat} → (Vars X n → X) → (Vars Y n → Y) → Prop
  | pos {n : Nat} (i : Fin n) : Parallel (fun e => e i) (fun e => e i)
  | lit {n : Nat} (x : X) : Parallel (n:=n) (fun _ => x) (fun _ => f x)

inductive Mirror : {n : Nat} → (Vars X n → Prop) → (Vars Y n → Prop) → Prop
  | id {n : Nat} {a b : Vars X n → X} {c d : Vars Y n → Y} :
      Parallel f a c → Parallel f b d → Mirror (fun e => a e = b e) (fun e => c e = d e)
  | mem {n : Nat} {a b : Vars X n → X} {c d : Vars Y n → Y} :
      Parallel f a c → Parallel f b d →
      Mirror (fun e => B.child (a e) (b e)) (fun e => C.child (c e) (d e))
  | tri {n : Nat} {a b g : Vars X n → X} {c d h : Vars Y n → Y} :
      Parallel f a c → Parallel f b d → Parallel f g h →
      Mirror (fun e => B.read (a e) (b e) (g e)) (fun e => C.read (c e) (d e) (h e))
  | extra {n : Nat} {a b : Vars X n → X} {c d : Vars Y n → Y} :
      Parallel f a c → Parallel f b d →
      Mirror (fun e => P (a e) (b e)) (fun e => Q (c e) (d e))
  | neg {n : Nat} {a : Vars X n → Prop} {b : Vars Y n → Prop} : Mirror a b →
      Mirror (fun e => ¬a e) (fun e => ¬b e)
  | both {n : Nat} {a b : Vars X n → Prop} {c d : Vars Y n → Prop} :
      Mirror a c → Mirror b d → Mirror (fun e => a e ∧ b e) (fun e => c e ∧ d e)
  | either {n : Nat} {a b : Vars X n → Prop} {c d : Vars Y n → Prop} :
      Mirror a c → Mirror b d → Mirror (fun e => a e ∨ b e) (fun e => c e ∨ d e)
  | iff {n : Nat} {a b : Vars X n → Prop} {c d : Vars Y n → Prop} :
      Mirror a c → Mirror b d → Mirror (fun e => (a e ↔ b e)) (fun e => (c e ↔ d e))
  | arr {n : Nat} {a b : Vars X n → Prop} {c d : Vars Y n → Prop} :
      Mirror a c → Mirror b d → Mirror (fun e => a e → b e) (fun e => c e → d e)
  | ex {n : Nat} {a : Vars X n → X → Prop} {b : Vars Y n → Y → Prop} :
      Mirror (fun e => a (base e) (e 0)) (fun e => b (base e) (e 0)) →
      Mirror (fun e => ∃ x, a e x) (fun e => ∃ y, b e y)
  | all {n : Nat} {a : Vars X n → X → Prop} {b : Vars Y n → Y → Prop} :
      Mirror (fun e => a (base e) (e 0)) (fun e => b (base e) (e 0)) →
      Mirror (fun e => ∀ x, a e x) (fun e => ∀ y, b e y)

macro "mirror_formula" : tactic =>
  `(tactic| repeat' first
    | apply F1PA.Labels.Board.Parallel.pos
    | apply F1PA.Labels.Board.Parallel.lit
    | apply F1PA.Labels.Board.Mirror.mem
    | apply F1PA.Labels.Board.Mirror.tri
    | apply F1PA.Labels.Board.Mirror.extra
    | apply F1PA.Labels.Board.Mirror.id
    | apply F1PA.Labels.Board.Mirror.neg
    | apply F1PA.Labels.Board.Mirror.both
    | apply F1PA.Labels.Board.Mirror.either
    | apply F1PA.Labels.Board.Mirror.iff
    | apply F1PA.Labels.Board.Mirror.arr
    | apply F1PA.Labels.Board.Mirror.ex
    | apply F1PA.Labels.Board.Mirror.all)

def Elementary := ∀ A D, Mirror B C f P Q (n:=0) (fun _ => A) (fun _ => D) → (A ↔ D)

def InductiveRow (s : X) :=
  (∃ x, B.Member x s ∧ ∀ y, ¬ B.Member y x) ∧
  (∀ x, B.Member x s → ∃ y, B.Member y s ∧ ∀ z, B.Member z y ↔ B.Member z x ∨ B.Sim z x)
def HasInfinity := ∃ s, B.W s ∧ B.InductiveRow s
def HasPower (x : X) := ∃ t, B.W t ∧ ∀ z, B.W z → (B.Member z t ↔ B.Subset z x)
def HasImage (x : X) :=
  ∃ t, B.W t ∧ ∀ z, B.W z → (B.Member z t ↔ ∃ u, B.Member u x ∧ P u z)
def Functional (x : X) := ∀ u, B.Member u x → ∃ v, B.W v ∧ P u v ∧
  ∀ z, B.W z → P u z → B.Sim z v
def Proper := ∀ x y a b, B.W x → B.W y → B.Sim x a → B.Sim y b → (P x y ↔ P a b)

namespace Elementary
variable {B C f P Q} (E : B.Elementary C f P Q)
include E

theorem well (x : X) : B.W x ↔ C.W (f x) := by
  apply E
  unfold W Bad
  mirror_formula
theorem sim (x y : X) : B.Sim x y ↔ C.Sim (f x) (f y) := by
  apply E
  unfold Sim Bisim Matches rel
  mirror_formula
theorem mem (x y : X) : B.Member x y ↔ C.Member (f x) (f y) := by
  apply E
  unfold Member Sim Bisim Matches rel
  mirror_formula
theorem extra (x y : X) : P x y ↔ Q (f x) (f y) := by
  apply E
  mirror_formula
theorem power (x : X) : B.HasPower x ↔ C.HasPower (f x) := by
  apply E
  unfold HasPower Subset W Bad Member Sim Bisim Matches rel
  mirror_formula
theorem infinity : B.HasInfinity ↔ C.HasInfinity := by
  apply E
  unfold HasInfinity InductiveRow W Bad Member Sim Bisim Matches rel
  mirror_formula
theorem image (x : X) : B.HasImage P x ↔ C.HasImage Q (f x) := by
  apply E
  unfold HasImage W Bad Member Sim Bisim Matches rel
  mirror_formula
theorem functional (x : X) : B.Functional P x ↔ C.Functional Q (f x) := by
  apply E
  unfold Functional W Bad Member Sim Bisim Matches rel
  mirror_formula

end Elementary
end Board

end
end F1PA.Labels

