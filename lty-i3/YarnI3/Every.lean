import YarnI3.Backward

/-! A side condition required at each retained column. It may have
different witnesses at different columns and need only be covariant
under unsaturated images of the entire column. -/
namespace YarnI3
open YarnI3.Dyadic Scene F1PA.Machine LTF.HUGE.Finite
noncomputable section
set_option maxHeartbeats 1600000
variable {H : Periods} {P : Domain H} {W : Scene H} {i j : W.Ix} {D : W.Route i j}
  {m n : Nat} {C : Nat → Nat → Nat}

theorem Scene.Block.one (t : Block W i n C) (k : m ≤ n) (g : D.go (C n W.h) < W.cap j) :
    D.go (C m W.h) < W.cap j := D.take g (t.below k (Nat.le_refl _))

theorem Scene.Block.cut (t : Block W i n C) {a} (k : a ≤ m) (q : m ≤ n) :
    Slot (Route.refl i) (C a 0) (C m 0) := by
  rcases Nat.eq_or_lt_of_le k with rfl|l
  · exact Slot.refl (inside (t.1 _ q).column (Nat.zero_le _))
  exact edge_slot (t.2 a m l q)

structure LocalCondition (P : Domain H) where
  holds : ∀ {W : Scene H}, W.Ix → (Nat → Nat) → (P W).α → Prop
  image : ∀ {W : Scene H} {i j} {D : W.Route i j} {U x}, W.Used i U →
    (P W).ok i (U 0) x → holds i U x → D.go (U W.h) < W.cap j →
    holds j (D.go ∘ U) ((P W).move D (U 0) (D.go (U 0)) x)

namespace LocalCondition
variable (G : LocalCondition P)

def every : Constraint P := ⟨0,fun W => {
  holds := fun i n C x => ∀ k, k ≤ n → G.holds i (C k)
    ((P W).move (Route.refl i) (C 0 0) (C k 0) x)
  tail := by
    intro i n C x a m _ t g h e k l
    unfold Params.stretch
    have s := Block.slot t (show a ≤ n by omega)
    have r := Block.cut t (Nat.le_add_right a k) (show a+k ≤ n by omega)
    simp only [Nat.add_zero]
    rw [(P W).before g s r]
    exact h _ (by omega)
  image := by
    intro i j n C x D _ t g h e k l
    have s := Block.slot t l
    have b := Block.one t l e
    have r := Slot.arrive (D.take b (Scene.below (t.1 k l).column (Nat.zero_le _)))
    have p := G.image (D := D) (t.1 k l) ((P W).valid g s) (h k l) b
    have u := Block.entry t e
    have y : Slot (Route.refl j) (D.go (C 0 0)) (D.go (C k 0)) :=
      Slot.extend (D.mono s.inc) r.room
    have q := ((P W).after g u y).trans ((P W).before g s r).symm
    exact congrArg (G.holds j (D.go ∘ C k)) q |>.mpr p }⟩

theorem first (o : Instance P n) (h : o.Has G.every) : G.holds o.i (o.C 0) o.x := by
  have p := h.2 0 (Nat.zero_le _)
  rwa [(P o.W).stay o.ok (inside (o.block.1 0 (Nat.zero_le _)).column (Nat.zero_le _))] at p

theorem of_all (o : Instance P n) (h : ∀ k, k ≤ n →
    G.holds o.i (o.C k) ((P o.W).move (Route.refl o.i) (o.C 0 0) (o.C k 0) o.x)) :
    o.Has G.every := ⟨Nat.zero_le _,h⟩

end LocalCondition
end
end YarnI3
