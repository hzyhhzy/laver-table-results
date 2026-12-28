import F1PA.CutObserved
import F1PA.Protect
/-! Opposite signs are excluded by a single protected comparison.
All auxiliary worlds may depend on the trial and the input. -/
namespace F1PA.Labels
open F1PA.Sets Board
noncomputable section
set_option maxHeartbeats 2700000
set_option maxRecDepth 6200
variable {X Z M : Type} {x y z a b c d e u v p q t j : X}
variable {r : Z → Z → Prop} {D E U V F Y W : Z}

namespace Arena
variable {H : Arena X} {f : X → X}

variable {K : Interpretation H r}
open LTF.A.Model (Ops IsPA le lt add S num le_add_left le_add_right le_trans
  le_refl lt_succ_self le_of_lt succ_add add_succ zero_add add_zero)
variable {N : Type} [Ops N] {i n m t₀ o : N}

variable {w k θ : Z} {A : Presentation r w N}

namespace Tower
variable {T : Tower K} {g h : X → X} {P Q J : Z → Z → Prop}


namespace Index
variable {I : Index T A}
open LTF.A.Model (zero_le lt_succ succ_lt_succ)

open F1PA.Reading F1PA.Reading.Transport F1PA.Protect
variable [Ops M] [IsPA M] {G : Agenda M} {J₀ : Trials M} {h₀ : G.Feasible J₀}

def Checked (M : Type) [Ops M] [IsPA M] (left right : Bool → Prop) :=
  ∃ (W X Y : Type) (F : Path M W) (G : Path M X) (H : Path M Y)
      (g : M) (R : Record F G H g) (a b : X),
    G.step (S (num 0)) a b ∧ G.room b (S (denTime g)) ∧
    (∀ e, left e → R.read e a) ∧ (∀ e, right e → R.cells.pack (R.formula.yes e) b)

theorem Checked.conflict {P Q : Bool → Prop} (t : Checked M P Q)
    {e : Bool} (v : P e) (u : Q (!e)) : False := by
  obtain ⟨_,_,_,_,_,_,_,R,_,_,s,d,a,b⟩ := t
  exact R.predecessor s d (a e v) (b _ u)

theorem same_sign {P Q : Prop} {left right : M → Bool → Prop}
    (s : Persists h₀ (fun w => Checked M (left w) (right w)))
    (a : ∀ e : Bool, (e = true ↔ P) → Persists h₀ (fun w => left w e))
    (b : ∀ e : Bool, (e = true ↔ Q) → Persists h₀ (fun w => right w e)) : P ↔ Q := by
  constructor
  · intro p
    apply Classical.byContradiction
    intro t
    obtain ⟨_,g,k,d⟩ := (s.both ((a true (iff_of_true rfl p)).both
      (b false (iff_of_false (by decide) t)))).get
    exact g.conflict k d
  intro q
  apply Classical.byContradiction
  intro t
  obtain ⟨_,g,k,d⟩ := (s.both ((a false (iff_of_false (by decide) t)).both
    (b true (iff_of_true rfl q)))).get
  exact g.conflict k d
end Index
end Tower
end Arena
end
end F1PA.Labels
