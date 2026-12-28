import YarnChoice.Scheduled

/-! A sequence of adjacent projections supplies coherent projections
at all finite distances. It is not necessary to assume these as extra
forcing data in the standard-index version. -/
namespace YarnChoice
open LTF.CHOICE.Lift
noncomputable section
variable {X Y Z : Type} {A : Order X} {B : Order Y} {C : Order Z}

def identity (A : Order X) : Projection A A where
  down := id
  splice := fun _ s => s
  mono := fun h => h
  cut := fun _ => rfl
  strengthen := fun h => h
  glb := fun _ _ h => h

def chain (π : Projection A B) (σ : Projection B C) : Projection A C where
  down := fun p => π.down (σ.down p)
  splice := fun p s => σ.splice p (π.splice (σ.down p) s)
  mono := fun h => π.mono (σ.mono h)
  cut := by
    intro p s l
    rw [σ.cut (π.strengthen l),π.cut l]
  strengthen := fun h => σ.strengthen (π.strengthen h)
  glb := fun h u v => σ.glb (π.strengthen h) u (π.glb h (σ.mono u) v)

structure Stages where
  C : Nat → Type
  Q : ∀ i, Order (C i)
  link : ∀ i, Projection (Q i) (Q (i+1))

namespace Stages
variable (U : Stages)

def through (i : Nat) : (j : Nat) → i ≤ j → Projection (U.Q i) (U.Q j)
  | 0,h => (Nat.eq_zero_of_le_zero h : i = 0) ▸ identity (U.Q i)
  | j+1,h =>
    if e : i = j+1 then e ▸ identity (U.Q i)
    else chain (through i j (by omega)) (U.link j)

theorem refl (i : Nat) : U.through i i (Nat.le_refl _) = identity (U.Q i) := by
  cases i with
  | zero => rfl
  | succ => rw [through,dite_eq_left rfl]

theorem next {i j : Nat} (p : i ≤ j) :
    U.through i (j+1) (Nat.le.step p) = chain (U.through i j p) (U.link j) := by
  rw [through,dite_eq_right (by omega)]

theorem down {i j k : Nat} (a : i ≤ j) (b : j ≤ k) (p : U.C k) :
    (U.through i j a).down ((U.through j k b).down p) =
      (U.through i k (Nat.le_trans a b)).down p := by
  induction b with
  | refl => rw [U.refl]; rfl
  | @step k b ih =>
    rw [U.next b,U.next (Nat.le_trans a b)]
    exact ih _

def levels : Levels Nat where
  before := Nat.le
  reflexive := Nat.le_refl
  compose := fun a b => Nat.le_trans a b
  upper := fun i j => ⟨max i j,Nat.le_max_left ..,Nat.le_max_right ..⟩
  C := U.C
  Q := U.Q
  cut := fun {i j} h => U.through i j h
  same := by intro i p; rw [U.refl]; rfl
  cascade := U.down

theorem one_step (i : Nat) (p : U.C (i+1)) :
    (U.levels.cut (i := i) (j := i+1) (Nat.le_succ i)).down p = (U.link i).down p := by
  change (U.through i (i+1) (Nat.le_succ i)).down p = _
  rw [U.next (Nat.le_refl _),U.refl]
  rfl

theorem aligned (i : Nat) (f : U.C i → U.C (i+1)) (q : U.C (i+1)) :
    Aligned (U.levels.cut (i := i) (j := i+1) (Nat.le_succ i)) f q ↔
    Aligned (U.link i) f q := by
  change Aligned (U.through i (i+1) (Nat.le_succ i)) f q ↔ Aligned _ _ _
  rw [U.next (Nat.le_refl i),U.refl]
  exact Iff.rfl

end Stages
end
end YarnChoice
