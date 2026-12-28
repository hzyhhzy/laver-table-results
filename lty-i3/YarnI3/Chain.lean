import YarnI3.LocalRecords

/-! For the ordinal comparison only an externally finite chain of high cuts is needed. Its finite truncation is arithmetically definable on standard indices. -/
namespace YarnI3
open YarnI3.Dyadic F1PA.Machine Scene LTF.HUGE.Finite Label
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 9000
variable {H : Periods} {P Q S T : Domain H} {W : Scene H} {i j k : W.Ix}
  {n m a q : Nat}

namespace SortOf
variable {A B C D : SortOf H} {u : Coordinated P}

open F1PA.Labels
variable {I J : Type} {Γ : Cut.Slots I (Obj u)}


open LTF.A.Model (Definable)

theorem finite_tail (m : Nat) (p : Nat → Prop) (g : ∀ i, m ≤ i → (p i ↔ p m)) :
    Definable p := by
  induction m generalizing p with
  | zero =>
    by_cases h : p 0
    · have e : p = fun i => i = i := funext fun i =>
        propext ⟨fun _ => rfl,fun _ => (g i (Nat.zero_le _)).mpr h⟩
      rw [e]
      definable
    have e : p = fun i => ¬ i = i := funext fun i =>
      propext ⟨fun a => (h ((g i (Nat.zero_le _)).mp a)).elim,fun a => (a rfl).elim⟩
    rw [e]
    definable
  | succ m ih =>
    let q i := if i = m then p (m+1) else p i
    have h : Definable q := by
      apply ih
      intro i l
      by_cases e : i = m
      · subst i; rfl
      simp only [q,e,↓reduceIte]
      exact g _ (by omega)
    by_cases z : p m
    · have e : p = fun i => i = m ∨ q i := by
        funext i
        by_cases k : i = m
        · subst i
          simp [z]
        simp [q,k]
      rw [e]
      definable
    have e : p = fun i => ¬ i = m ∧ q i := by
      funext i
      by_cases k : i = m
      · subst i
        simp [z]
      simp [q,k]
    rw [e]
    definable

structure Pilot (V : Ambient u) where
  first : Obj u
  fixed : V.Fixed first
  rise : first.Lower (V.h first)
  positive : V.zero.Lower first

namespace Pilot
variable {V : Ambient u} (K : Pilot V)

def step : Nat → Obj u
  | 0 => K.first
  | n+1 => V.h (step n)

theorem grow (n : Nat) : (K.step n).Lower (K.step (n+1)) := by
  induction n with
  | zero => exact K.rise
  | succ n ih => exact (V.lower _ _).mp ih

def chain (b : Nat) : Cut.Chain V.space Nat where
  y := fun i => K.step (min i b)
  last := b
  next := by
    intro i h
    change V.h (K.step (min i b)) = K.step (min (i+1) b)
    have l : i < b := h
    rw [Nat.min_eq_left (Nat.le_of_lt l),Nat.min_eq_left l]
    rfl
  grow := by
    intro i h x p
    change x.Lower (K.step (min i b)) at p
    change x.Lower (K.step (min (i+1) b))
    have l : i < b := h
    rw [Nat.min_eq_left (Nat.le_of_lt l)] at p
    rw [Nat.min_eq_left l]
    exact Obj.lower_trans p (K.grow i)
  fix := by
    intro x h
    exact K.fixed x h

theorem laws (b : Nat) (pos : 1 ≤ b) : Cut.Laws (K.chain b) V.space.bare := by
  constructor
  · intro I Γ p h i j e q
    cases q
    exact V.mirror h i j e
  · intro p h x y a q
    cases q
    exact (V.mirror h (x,y) (V.h x,V.h y) (by intro _ t; cases t <;> rfl)).mp (a ())
  · intro p _
    apply finite_tail b
    intro i t
    change (∀ q, p (K.step (min i b),K.step (min (i+1) b)) q) ↔
      ∀ q, p (K.step (min b b),K.step (min (b+1) b)) q
    rw [Nat.min_eq_right t,Nat.min_eq_right (Nat.le_succ_of_le t),Nat.min_self,
      Nat.min_eq_right (Nat.le_succ _)]
  · intro _ _; rfl
  · intro p h q
    cases q
    have k := V.unary h K.fixed K.rise K.positive
    change ∃ t, t.Lower (K.step (min 1 b)) ∧ ∀ x,
      V.zero.child x t ↔ x.Lower K.first ∧ p x ()
    rw [Nat.min_eq_left pos]
    exact k
  · intro p h q s x
    cases q
    have k := V.binary h K.fixed K.rise (s := s) x
    change ∃ t : Obj u, t.Lower (K.step (min 1 b)) ∧ ∀ z w, V.zero.child z s → V.zero.child w s →
      (t.R z w ↔ p (z,w) ())
    rw [Nat.min_eq_left pos]
    exact k

abbrev board (b i : Nat) := V.space.board ((K.chain b).y i)

theorem rich {i b : Nat} (h : i < b) : (K.board b i).Rich :=
  (K.laws b (by omega)).rich (i := i) h

theorem inclusion {i b : Nat} (h : i+1 < b) :
    (K.board b i).Inclusion (K.board b (i+1))
      (@Cut.Chain.inc _ _ _ _ (K.chain b) i (show i < b by omega)) :=
  (K.laws b (by omega)).inclusion (i := i) (by exact (show i < b by omega)) h

end Pilot

end SortOf

end
end YarnI3
