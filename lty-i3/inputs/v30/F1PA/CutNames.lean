import F1PA.CutCheck
/-! The names need not be canonical. A paired name represents the
right class and fits two successive edges. Literal equality of names
is never inferred from equality of classes. -/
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

structure Names (I : Index T A) (h₀ : G.Feasible J₀) where
  Name : Type
  Slot : Type
  val : Name → X
  onto : ∀ x, ∃ p, val p = x
  raw : M → Name → Slot
  ext : M → Bool → Slot → Slot
  apply : M → Bool → N → N → Slot → Slot
  source : M → Bool → N → N → Slot
  read : M → Bool → Slot → Slot → Slot → Bool → Prop
  eq : M → Bool → Slot → Slot → Bool → Prop

namespace Names
variable (D : Names I h₀)
def here (w : M) (b : Bool) (x : D.Name) :=
  if b then D.ext w false (D.raw w x) else D.raw w x
def next (w : M) (b : Bool) (x : D.Name) := D.ext w b (D.here w b x)
def run (w : M) (b : Bool) (i n : N) (x : D.Name) :=
  D.apply w b i n (D.here w b x)
def paired (i n : N) (x y : D.Name) :=
  ∀ b, Persists h₀ (fun w => D.run w b i n x = D.next w b y)

structure Signed (D : Names I h₀) : Prop where
  pair : ∀ {i n}, I.active i n → ∀ x, ∃ y, D.val y = I.act i n (D.val x) ∧ D.paired i n x y
  record : ∀ {i n}, I.active i n → ∃ z, D.val z = I.record i n ∧
    Persists h₀ (fun w => D.raw w z = D.source w false i n)
  read : ∀ (b : Bool) z x y e, (e = true ↔ H.read (D.val z) (D.val x) (D.val y)) →
    Persists h₀ (fun w => D.read w b (D.here w b z) (D.here w b x) (D.here w b y) e)
  eq : ∀ (b : Bool) x y e, (e = true ↔ D.val x = D.val y) →
    Persists h₀ (fun w => D.eq w b (D.next w b x) (D.next w b y) e)
  clash : ∀ (b : Bool) x, Persists h₀ (fun w =>
    ¬ (D.eq w b (D.next w b x) (D.next w b x) true ∧
       D.eq w b (D.next w b x) (D.next w b x) false))
  original : ∀ {i n}, I.active i n → ∀ x y, H.below (D.val x) T.c → H.below (D.val y) T.d →
    Persists h₀ (fun w => Checked M
      (D.read w false (D.source w false i n) (D.raw w x) (D.raw w y))
      (D.eq w false (D.run w false i n x) (D.next w false y)))
  shifted : ∀ {i n}, I.active i (S n) → ∀ x y, H.below (D.val x) T.d → H.below (D.val y) T.e →
    Persists h₀ (fun w => Checked M
      (D.read w true (D.source w true (S i) n) (D.here w true x) (D.here w true y))
      (D.eq w true (D.run w true (S i) n x) (D.next w true y)))

structure Laws (D : Names I h₀) : Prop extends D.Signed where
  covariant : ∀ {i n}, I.active i (S n) →
    Persists h₀ (fun w => D.apply w false (num 0) (add i (S n)) (D.source w false i (S n)) =
      D.source w true (S i) n)
  slot : ∀ {i n}, I.active i n → ∀ x, H.below (D.val x) T.lo →
    Persists h₀ (fun w =>
      D.apply w true i n (D.run w false (add i (S n)) (num 0) x) =
      D.apply w true (add i (S n)) (num 0) (D.run w false i (S n) x))

end Names
end Index
end Tower
end Arena
end
end F1PA.Labels
