import F1PA.NumeralTransfer
/-! Direct route to Seg. In the inner model, table (i,n) represents
the restriction of F_{i,i+n+1} to ordinals. The diagonal n = 0
represents B_i. Both tables are actual sets of the membership model. -/
namespace F1PA.Sets
open LTF.HUGE.Standard (PureZF)
open LTF.A.Model (Ops IsPA num S add le lt lt_succ_self lt_succ le_of_lt le_trans le_refl
  le_of_not_lt lt_of_lt_of_le lt_of_le_of_lt zero_le add_zero zero_add add_succ succ_add
  add_comm lt_trans add_le_add_left le_add_left le_add_right lt_irrefl not_lt_of_le
  zero_or_succ succ_inj)
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 6500
variable {X M I : Type} {r : X → X → Prop} {w v l k p g f u x y z a b c e j : X}
variable {Γ : Scope I X} [Ops M] {A : Presentation r w M}
variable {i n t m o d : M}


structure Grid (A : Presentation r w M) where
  start : M
  high : X
  table : X

namespace Grid
variable (G : Grid A)

def low (t : M) (x : X) := ∃ b, At r G.high (A.bar t) b ∧ r x b
def act (i n : M) (x y : X) :=
  ∃ s f, OP r s (A.bar i) (A.bar n) ∧ At r G.table s f ∧ At r f x y

def turn (i n : M) (x y : X) := G.act (add i n) (num 0) x y
def next (u : X) (i n : M) (x : X) :=
  ∃ y q z, At r u (A.bar (S i)) y ∧ G.turn (S i) n y q ∧ G.act i n x z ∧ r q z

def Walk (n t : M) (u : X) :=
  (∃ x, At r u (A.bar G.start) x) ∧
  ∀ i, le G.start i → ∀ x, At r u (A.bar i) x → G.low t x ∧ G.next u i n x

def Live (m n : M) := ∃ t, add n t = m ∧ ∃ u, G.Walk n t u

/-- Only restrictions to the ordinal points are needed in this
version. No infinite chain of external functions is used. -/
structure Laws (m : M) : Prop where
  bound : ∀ t, le t (S m) → ∃ h, ∀ x, G.low t x → r x h
  functional : ∀ i n x y z, G.act i n x y → G.act i n x z → y = z
  total : ∀ i t, le G.start i → le t m → ∀ x, G.low t x → ∃ y, G.act i (num 0) x y
  rises : ∀ i t, le G.start i → le t m → ∀ x y, G.low t x → G.act i (num 0) x y → G.low (S t) y
  increasing : ∀ i x y a b, G.act i (num 0) x a → G.act i (num 0) y b → r x y → r a b
  square : ∀ i n t, le G.start i → lt t m → ∀ x z v, G.low t x →
    G.act i (S n) x z → G.turn i (S n) x v →
      ∃ b, G.turn i (S n) z b ∧ G.act i n v b

variable {G} [IsPA M]

theorem turn_shift : G.turn i (S n) x y ↔ G.turn (S i) n x y := by
  rw [turn,turn,add_succ,succ_add]

theorem turn_zero : G.turn i (num 0) x y ↔ G.act i (num 0) x y := by
  rw [turn,add_zero]

end Grid

end
end F1PA.Sets

