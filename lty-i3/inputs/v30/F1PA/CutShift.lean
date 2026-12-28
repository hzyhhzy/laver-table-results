import F1PA.CutQuad
/-! A row index (i,n) means k = i+n+1. -/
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

structure Shifts (I : Index T A) (m : N) : Prop where
  step : ∀ {i n}, I.active i n → T.Step (I.act i n)
  low : ∀ {i n}, I.active i n → ∀ x, H.below x (I.zeta i) → I.act i n x = x
  advances : ∀ {i n}, I.active i n → ∀ t, le t m → I.act i n (I.high t) = I.high (S t)
  moves : ∀ {i n}, I.active i (S n) → ∀ t, le t n →
    I.act i (S n) (I.zeta (add i t)) = I.zeta (S (add i t))

structure Readout (I : Index T A) : Prop where
  first : ∀ {i n}, I.active i n → T.first (I.record i n) (I.act i n)
  second : ∀ {i n}, I.active i (S n) →
    T.second (I.act (num 0) (add i (S n)) (I.record i (S n))) (I.act (S i) n)
  law : ∀ {i n}, I.active i n → ∀ x, H.below x T.lo →
    I.act i n (I.act (add i (S n)) (num 0) x) =
    I.act (add i (S n)) (num 0) (I.act i (S n) x)

variable [IsPA N]

theorem active.more (p : I.active i n) : I.active i (S n) := by
  unfold active
  rw [add_succ]
  exact le_trans p (le_of_lt (lt_succ_self _))

theorem active.turn (p : I.active i (S n)) : I.active (S i) n := by
  unfold active at *
  rwa [succ_add,← add_succ]

theorem active.cap (p : I.active i (S n)) : I.active (num 0) (add i (S n)) := by
  unfold active
  rwa [zero_add]

theorem active.side (p : I.active i n) : I.active (add i (S n)) (num 0) := by
  unfold active
  rw [add_zero]
  exact p.more

theorem widen (p : le t₀ m) : le (S t₀) (S m) := lt_succ.mp (succ_lt_succ (lt_succ.mpr p))
theorem extend_le (p : le t₀ m) : le t₀ (S m) := le_trans p (le_of_lt (lt_succ_self _))
end Index
end Tower
end Arena
end
end F1PA.Labels
