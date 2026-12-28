import YarnI3.Compression

/-! Side requirements in a finite realization. As well as tests at
the head, a condition can refer to the whole tail. For the decision
lemma it need only be stable under subintervals and simultaneous action. -/
namespace YarnI3.Scene
open YarnI3.Dyadic F1PA.Machine LTF.HUGE.Finite
noncomputable section
set_option maxHeartbeats 1500000
variable {H : Periods} {W : Scene H} {i j : W.Ix} {r m n : Nat}
  {C : Nat → Nat → Nat} {P Q : Params W} {x : P.α}

namespace Block
theorem slot (b : Block W i n C) (l : m ≤ n) :
    Slot (Route.refl i) (C 0 0) (C m 0) := by
  apply Slot.extend _ (inside (b.1 m l).column (Nat.zero_le _))
  rcases Nat.eq_zero_or_pos m with rfl|a
  · exact Nat.le_refl _
  have e := b.2 0 m a l
  exact Nat.le_of_lt (Nat.lt_of_le_of_lt (below e.left (Nat.zero_le _)) e.gap)

theorem entry (b : Block W i n C) {D : W.Route i j}
    (s : D.go (C n W.h) < W.cap j) : Slot D (C 0 0) (D.go (C 0 0)) :=
  Slot.arrive (D.take s (Nat.le_trans (below (b.1 _ (Nat.zero_le _)).column (Nat.zero_le _))
    (b.below (Nat.zero_le _) (Nat.le_refl _))))
end Block

structure Condition (P : Params W) (r : Nat) where
  holds : W.Ix → Nat → (Nat → Nat → Nat) → P.α → Prop
  tail : ∀ {i n C x a m}, r ≤ W.h → Block W i n C → P.ok i (C 0 0) x →
    holds i n C x → a+m ≤ n →
    holds i m (fun k => C (a+k)) (P.stretch i (C 0 0) (C a 0) x)
  image : ∀ {i j n C x} (D : W.Route i j), r ≤ W.h → Block W i n C →
    P.ok i (C 0 0) x → holds i n C x → D.go (C n W.h) < W.cap j →
    holds j n (fun k => D.go ∘ C k) (P.move D (C 0 0) (D.go (C 0 0)) x)

namespace Condition
variable (A : Condition P r)

def ofTest (T : Test P r) : Condition P r where
  holds := fun i _ C x => T.holds i (C 0) x
  tail := by
    intro i n C x a m h b g t l
    change T.holds i (C (a+0)) _
    rw [Nat.add_zero]
    rcases Nat.eq_zero_or_pos a with rfl|k
    · unfold Params.stretch
      rwa [P.stay g (inside (b.1 0 (Nat.zero_le _)).column (Nat.zero_le _))]
    exact T.pass (b.2 0 a k (by omega)) h g t
  image := by
    intro i j n C x D h b g t s
    have v := (b.1 0 (Nat.zero_le _)).column
    have q := D.take s (Nat.le_trans (below v h) (b.below (Nat.zero_le _) (Nat.le_refl _)))
    exact T.transfer g (Step.arrive (lower v h) q) t

def both (B : Condition P m) : Condition P (max r m) where
  holds := fun i l C x => A.holds i l C x ∧ B.holds i l C x
  tail := fun h b g t p => ⟨A.tail (by omega) b g t.1 p,B.tail (by omega) b g t.2 p⟩
  image := fun D h b g t p =>
    ⟨A.image D (by omega) b g t.1 p,B.image D (by omega) b g t.2 p⟩

def pull (f : Q.Map P) : Condition Q r where
  holds := fun i n C x => A.holds i n C (f.fn x)
  tail := by
    intro i n C x a m h b g t l
    unfold Params.stretch
    rw [f.commute g (Block.slot b (show a ≤ n by omega))]
    exact A.tail h b (f.valid g) t l
  image := by
    intro i j n C x D h b g t s
    rw [f.commute g (Block.entry b s)]
    exact A.image D h b (f.valid g) t s

theorem initial (g : P.ok i (C 0 0) x) (b : Block W i n C)
    (h : r ≤ W.h) (a : A.holds i n C x) (l : m ≤ n) : A.holds i m C x := by
  have t := A.tail (a := 0) (m := m) h b g a (by omega)
  simp only [Nat.zero_add,Params.stretch,
    P.stay g (inside (b.1 0 (Nat.zero_le _)).column (Nat.zero_le _))] at t
  exact t

/-- Retain an initial subinterval and transport it as a whole. -/
theorem earlier (g : P.ok i (C 0 0) x) (b : Block W i n C) (h : r ≤ W.h)
    (a : A.holds i n C x) (l : m < n) (D : W.Route i j)
    (low : ∀ z, z < C (m+1) 0 → D.go z < W.cap j) :
    A.holds j m (fun k => D.go ∘ C k) (P.move D (C 0 0) (D.go (C 0 0)) x) :=
  A.image D h (b.truncate (Nat.le_of_lt l)) g (A.initial g b h a (Nat.le_of_lt l))
    (low _ (b.2 _ _ (Nat.lt_succ_self m) l).gap)

end Condition
end
end YarnI3.Scene
