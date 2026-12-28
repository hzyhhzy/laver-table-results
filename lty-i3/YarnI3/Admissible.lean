import YarnI3.Cells

/-! Section 7. Admissibility, including a witness at the correct
position of a composite edge. -/
namespace YarnI3.Cell
open YarnI3.Dyadic F1PA.Machine LTF.HUGE.Finite Scene
noncomputable section
set_option maxHeartbeats 1600000
variable {H : Periods} {W : Scene H} {i j : W.Ix} {u v : Nat}
  {x y : Cell} {O U V : Nat → Nat} {D : W.Route i j}

def free (i : W.Ix) (U : Nat → Nat) : Cell → Prop
  | .bottom => True
  | .upper _ A => ∃ L : W.Local i, L.Fixes (A 0) ∧
      (∀ k, k ≤ 5 → L.go (A k) = U k) ∧ L.go (U 5) ≤ U 6

theorem transfer (g : ok W (U 0) x) (s : Step D 6 U V) (h : free i U x) :
    free j V (x.map D) := by
  cases x with
  | bottom => trivial
  | upper p A =>
    obtain ⟨L,f,z,t⟩ := h
    refine ⟨D.raise L,D.transport_fix L f (Nat.le_of_lt
      (Nat.lt_trans (inside g.2.2.1 (Nat.zero_le _)) s.slot.source)),?_,?_⟩
    · intro k l
      exact (D.raise_go L _).trans ((congrArg D.go (z k l)).trans (s.early _ (Nat.lt_succ_of_le l)))
    rw [← s.early 5 (by decide),D.raise_go]
    exact Nat.le_trans (D.mono t) s.last

def admissibleRequest (H : Periods) : Request (space H) := ⟨6,fun _ => ⟨free,fun g s => transfer g s⟩⟩

theorem pass {n} (g : ok W (U 0) x) (e : Ray.Edge (W.cap i) n U V)
    (l : 6 ≤ n) (h : free i U x) : free i V x := by
  have t : free i V (x.map (Route.refl i)) := ((admissibleRequest H).test W).pass e l g h
  rwa [stay g (inside e.left (Nat.zero_le _))] at t

def next (O U : Nat → Nat) := upper (O 0) (fun k => U (min k 5))

theorem next_ok (o : W.Used i O) (a : Ray.Edge (W.cap i) W.h O U)
    (b : Ray.Edge (W.cap i) W.h U V) (l : 5 ≤ W.h) :
    ok W (V 0) (next O U) := by
  refine ⟨Nat.lt_of_lt_of_le (c_strict H (W.index_large i)) o.large,
    Nat.lt_of_le_of_lt (Scene.below a.left (Nat.zero_le _)) a.gap,
    ⟨Nat.lt_of_le_of_lt (Scene.below b.left l) b.gap,?_⟩,?_⟩
  · intro k m r t
    have q := pa_le.mp t
    simp only [Nat.min_eq_left q,Nat.min_eq_left (Nat.le_trans (Nat.le_of_lt r) q)]
    exact b.left.ordered k m r (pa_le.mpr (Nat.le_trans q l))
  · intro k r
    simp only [Nat.min_eq_right r,Nat.min_self]

theorem next_free (b : Ray.Edge (W.cap i) W.h U V) (l : 6 ≤ W.h) :
    free i V (next O U) := by
  obtain ⟨L,f,z,t⟩ := witness (r := 5) b l
  exact ⟨L,f,fun k a => by simp only [Nat.min_eq_left a]; exact z k a,t⟩

theorem before_next (a : ok W (O 0) x) : below x (next O U) := by
  cases x with
  | bottom => trivial
  | upper => exact a.2.2.1.room

end
end YarnI3.Cell
