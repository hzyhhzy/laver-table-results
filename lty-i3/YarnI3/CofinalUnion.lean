import YarnI3.CofinalStages

/-! Each critical stage is elementary in the union. A single stage suffices for any fixed finite tuple of parameters. -/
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

namespace FiniteLift
open scoped F1PA.Sets.World
open LTF.A.Model (num S le lt add lt_succ_self le_refl)
open ArrayRows.Model
variable {A : World X}
attribute [local instance] World.pa

namespace Witness
variable (C : Witness A)

open LTF.A.Model (le_of_lt le_of_not_lt)
open LTF.B.ZFHelpers (span above)

theorem joint (i j : A.NatIn) : ∃ k, le i k ∧ le j k := by
  by_cases e : lt i j
  · exact ⟨j,le_of_lt e,le_refl _⟩
  exact ⟨i,le_refl _,le_of_not_lt e⟩

theorem capture (a : Nat → InSet A.rel C.v) (n : Nat) :
    ∃ i, ∀ j, j < n → A.rel (a j).val (C.V i) := by
  induction n with
  | zero => exact ⟨num 0,fun _ h => by omega⟩
  | succ n ih =>
    obtain ⟨i,b⟩ := ih
    obtain ⟨j,c⟩ := C.chain.cover (a n).property
    obtain ⟨k,u,v⟩ := joint i j
    refine ⟨k,fun l h => ?_⟩
    by_cases q : l = n
    · subst l; exact C.chain.monotone v _ c
    exact C.chain.monotone u _ (b l (by omega))

theorem whole (p : Fm) (i : A.NatIn) (b : Nat → X) (hb : ∀ n, A.rel (b n) (C.V i)) :
    confined A.rel (C.V i) b p ↔ confined A.rel C.v b p := by
  induction p generalizing b i with
  | eq _ _ | mem _ _ => rfl
  | neg p ih => exact not_congr (ih i b hb)
  | imp p q g h => exact imp_congr (g i b hb) (h i b hb)
  | all n p ih =>
    have e (k : A.NatIn) (u : le i k) (x : X) (h : A.rel x (C.V k)) :
        confined A.rel (C.V k) (setAt b n x) p ↔ confined A.rel C.v (setAt b n x) p := by
      apply ih
      intro l
      by_cases t : l = n
      · simpa [setAt,t] using h
      simp only [setAt,ite_eq_right t]
      exact C.chain.monotone u _ (hb l)
    constructor
    · intro t x hx
      obtain ⟨j,c⟩ := C.chain.cover hx
      obtain ⟨k,u,v⟩ := joint i j
      have m := C.chain.monotone v _ c
      exact (e k u x m).mp ((C.carry u b hb (.all n p)).mp t x m)
    exact fun t x h => (e _ (le_refl _) _ h).mpr (t x (C.chain.sub i _ h))

def groundMap (i : A.NatIn) : SemanticMap (Rel A.rel (C.V i)) (Rel A.rel C.v) where
  fn x := ⟨x.val,C.chain.sub i _ x.property⟩
  preserves p a := by
    rw [← confined_iff,← confined_iff]
    exact C.whole p i _ (fun n => (a n).property)

theorem tuple (a : Nat → InSet A.rel C.v) (n : Nat) :
    ∃ i, ∃ b : Nat → InSet A.rel (C.V i), ∀ j, j < n → (C.groundMap i).fn (b j) = a j := by
  obtain ⟨i,k⟩ := C.capture a n
  let b := fun j => if h : j < n then (⟨_,k j h⟩ : InSet A.rel (C.V i))
    else ⟨_,C.omega_mem i⟩
  refine ⟨i,b,fun j h => ?_⟩
  dsimp [b]
  rw [dite_eq_left h]
  rfl

theorem ground_true (p : Fm) (h : ∀ i, LTF.HUGE.Standard.TrueIn (Rel A.rel (C.V i)) p) :
    LTF.HUGE.Standard.TrueIn (Rel A.rel C.v) p := by
  intro a
  obtain ⟨i,b,t⟩ := C.tuple a (span p)
  refine (holds_congr p ?_).mp ((C.groundMap i).preserves p b |>.mp (h i b))
  intro j m
  exact t _ (Nat.lt_of_not_le fun u => by rw [above u] at m; contradiction)

theorem ground_pure : PureZF (Rel A.rel C.v) :=
  ⟨fun p h => C.ground_true p fun i => (C.pure i).fixed p h,
    fun p => C.ground_true _ fun i => (C.pure i).separationFor p,
    fun p => C.ground_true _ fun i => (C.pure i).replacementFor p⟩

end Witness

end FiniteLift

end
end YarnI3
