import YarnI3.SemanticMap

/-! A concrete countable hull of two parameters. Each natural index is either a seed or a Skolem counterexample with strictly smaller argument indices. -/
namespace YarnI3
open F1PA.Sets
open LTF.HUGE.Standard (PureZF)
open LTF.HUGE.Standard.Template
open LTF.B LTF.B.Fm
open LaverReflection (N T Z)
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 9800
variable {X Y U : Type} {r : X → X → Prop} {s : Y → Y → Prop} {t : U → U → Prop}

namespace Hull
open LTF.B.ZFHelpers (span above)
open scoped Classical
variable (r : X → X → Prop) (x y : X)

def digit (z : Nat) : Nat → Nat
  | 0 => hd z
  | i+1 => digit (tl z) i

theorem digit_le (z i : Nat) : digit z i ≤ z := by
  induction i generalizing z with
  | zero =>
    by_cases h : z = 0
    · simp [h,digit]
    exact Nat.le_of_lt (hd_lt h)
  | succ i ih =>
    apply Nat.le_trans (ih (tl z))
    by_cases h : z = 0
    · simp [h]
    exact Nat.le_of_lt (tl_lt h)

theorem encode (a : Nat → Nat) (n : Nat) :
    ∃ z, ∀ i, i < n → digit z i = a i := by
  induction n generalizing a with
  | zero => exact ⟨0,fun _ h => (Nat.not_lt_zero _ h).elim⟩
  | succ n ih =>
    obtain ⟨b,t⟩ := ih (fun i => a (i+1))
    refine ⟨LTF.B.cons (a 0) b,fun i h => ?_⟩
    cases i with
    | zero => simp [digit]
    | succ i => rw [digit,tl_cons,t i (Nat.lt_of_succ_lt_succ h)]

def select (p : Fm) (i : Nat) (a : Nat → X) :=
  if h : ∃ b, ¬ Holds r (setAt a i b) p then h.choose else x

theorem pick {p : Fm} {i : Nat} {a : Nat → X} (h : ∃ b, ¬ Holds r (setAt a i b) p) :
    ¬ Holds r (setAt a i (select r x p i a)) p := by
  rw [select,dite_eq_left h]
  exact h.choose_spec

theorem smaller (n i : Nat) : digit (tl (tl n)) i < n+2 := by
  have l (m) : tl m ≤ m := by
    by_cases p : m = 0
    · simp [p]
    exact Nat.le_of_lt (tl_lt p)
  exact Nat.lt_of_le_of_lt (Nat.le_trans (digit_le _ _) (Nat.le_trans (l _) (l _))) (by omega)

def term : Nat → X
  | 0 => x
  | 1 => y
  | n+2 => select r x ((Fm.decode (hd n)).getD (.eq 0 0)) (hd (tl n))
      (fun i => term (digit (tl (tl n)) i))
termination_by n => n
decreasing_by exact smaller _ _

theorem zero : term r x y 0 = x := by rw [term]
theorem one : term r x y 1 = y := by rw [term]
theorem apply_term (p : Fm) (i z : Nat) :
    term r x y (LTF.B.cons p.code (LTF.B.cons i z) + 2) =
    select r x p i (fun k => term r x y (digit z k)) := by
  rw [term]
  simp only [hd_cons,tl_cons,Fm.decode_code,Option.getD_some]

end Hull

end
end YarnI3
