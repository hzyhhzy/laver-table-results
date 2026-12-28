import F1PA.FromGeometry
/-! A single first-order test for a graph with coverage by representatives.
The extra relation includes the lower cutoff on its *first* argument.
It is not assumed invariant under bisimulation. -/
namespace F1PA.Labels
open F1PA.Sets
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 6000
variable {X Y Z : Type} {x y z a b c d u v s t p q w : X}
variable {r : Z → Z → Prop} {D E U V g h : Z}
open Board

namespace Board
variable (B : Board X) (C : Board Y) (f : X → Y)
variable (P : X → X → Prop) (Q : Y → Y → Prop)

def Duo (p x y : X) :=
  ∀ z, B.W z → (B.Member z p ↔ B.Sim z x ∨ B.Sim z y)

def Value (g x y : X) :=
  ∃ p u v, B.W p ∧ B.W u ∧ B.W v ∧ B.Member p g ∧
    B.Duo u x x ∧ B.Duo v x y ∧ B.Duo p u v

def Witnesses (d g : X) :=
  ∀ a, B.W a → B.Member a d →
    ∃ x y, B.W x ∧ B.W y ∧ B.Sim x a ∧ P x y ∧ B.Value g x y

variable {B C f P Q}
namespace Mirror
variable {n : Nat} {i j k : Vars X n → X} {l m o : Vars Y n → Y}

theorem good (d : Parallel f i l) :
    B.Mirror C f P Q (fun e => B.W (i e)) (fun e => C.W (l e)) := by
  unfold W Bad
  have wk {n : Nat} {a : Vars X n → X} {b : Vars Y n → Y} (h : Parallel f a b) :
      Parallel f (fun e => a (base e)) (fun e => b (base e)) := by
    cases h with
    | pos i => exact .pos i.succ
    | lit x => exact .lit x
  apply Mirror.neg
  apply Mirror.ex
  apply Mirror.both (Mirror.mem (wk d) (.pos 0))
  mirror_formula

theorem same (d : Parallel f i l) (e : Parallel f j m) :
    B.Mirror C f P Q (fun s => B.Sim (i s) (j s)) (fun s => C.Sim (l s) (m s)) := by
  cases d <;> cases e <;> unfold Sim Bisim Matches rel <;> mirror_formula

theorem member (d : Parallel f i l) (e : Parallel f j m) :
    B.Mirror C f P Q (fun s => B.Member (i s) (j s)) (fun s => C.Member (l s) (m s)) := by
  cases d <;> cases e <;> unfold Member <;> repeat' first
    | apply Parallel.pos
    | apply Parallel.lit
    | apply Mirror.mem
    | apply Mirror.same
    | apply Mirror.ex
    | apply Mirror.both


theorem wk {n : Nat} {a : Vars X n → X} {b : Vars Y n → Y} (h : Parallel f a b) :
    Parallel f (fun e => a (base e)) (fun e => b (base e)) := by
  cases h with
  | pos i => exact .pos i.succ
  | lit x => exact .lit x

theorem duo (d : Parallel f i l) (e : Parallel f j m) (a : Parallel f k o) :
    B.Mirror C f P Q (fun s => B.Duo (i s) (j s) (k s)) (fun s => C.Duo (l s) (m s) (o s)) := by
  unfold Duo
  apply Mirror.all
  apply Mirror.arr (good (.pos 0))
  apply Mirror.iff (member (.pos 0) (wk d))
  exact Mirror.either (same (.pos 0) (wk e)) (same (.pos 0) (wk a))

theorem value (d : Parallel f i l) (e : Parallel f j m) (a : Parallel f k o) :
    B.Mirror C f P Q (fun s => B.Value (i s) (j s) (k s)) (fun s => C.Value (l s) (m s) (o s)) := by
  unfold Value
  apply Mirror.ex; apply Mirror.ex; apply Mirror.ex
  apply Mirror.both (good (.pos 2))
  apply Mirror.both (good (.pos 1))
  apply Mirror.both (good (.pos 0))
  apply Mirror.both (member (.pos 2) (wk (wk (wk d))))
  apply Mirror.both (duo (.pos 1) (wk (wk (wk e))) (wk (wk (wk e))))
  apply Mirror.both (duo (.pos 0) (wk (wk (wk e))) (wk (wk (wk a))))
  exact duo (.pos 2) (.pos 1) (.pos 0)

end Mirror

theorem Elementary.witnesses (e : B.Elementary C f P Q) (d g : X) :
    B.Witnesses P d g ↔ C.Witnesses Q (f d) (f g) := by
  apply e
  unfold Witnesses
  apply Mirror.all
  apply Mirror.arr (Mirror.good (.pos 0))
  apply Mirror.arr (Mirror.member (.pos 0) (.lit d))
  apply Mirror.ex; apply Mirror.ex
  apply Mirror.both (Mirror.good (.pos 1))
  apply Mirror.both (Mirror.good (.pos 0))
  apply Mirror.both (Mirror.same (.pos 1) (.pos 2))
  apply Mirror.both (Mirror.extra (.pos 1) (.pos 0))
  exact Mirror.value (.lit g) (.pos 1) (.pos 0)

end Board
end
end F1PA.Labels
