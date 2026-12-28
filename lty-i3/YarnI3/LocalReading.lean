import YarnI3.Barriers

/-! Section 13.1. Transport and reflection of the existential part of
a reading. No action is required on the tail beyond the tested prefix. -/
namespace YarnI3.Label
open YarnI3.Dyadic F1PA.Machine LTF.HUGE.Finite Scene
noncomputable section
set_option maxHeartbeats 3100000
set_option maxRecDepth 10000
variable {H : Periods} {W : Scene H} {i j k : W.Ix} {u v w : Nat} {P : Domain H}
  {F : Clause P} {x x' y y' z : Label W} {U V T : Col} {b : Bool}
  {D : W.Route i j} {E : W.Route j k} {L M Q : W.Local i}

namespace Seed
variable (a : Seed F i)

structure Reach (Q : W.Local i) (U : Col) : Prop where
  fix : Q.Fixes a.c.cut
  zero : Q.go (a.O 0) = U 0
  one : Q.go (a.O 1) = U 1
  last : Q.go a.r < U 2

def claim (b : Bool) (U : Col) (x y : Label W) :=
  ∃ (Q : W.Local i) (h : Q.go a.r < W.cap i), a.Reach Q U ∧ (a.lift Q h).block b (U 2) x y

theorem claim_mono (p : ok i (U 0) x) (q : ok i (U 0) y)
    (p' : ok i (U 0) x') (q' : ok i (U 0) y')
    (f : Pre i (U 0) x x') (g : Pre i (U 0) y y')
    (h : a.claim b U x y) : a.claim b U x' y' := by
  obtain ⟨Q,l,t,z⟩ := h
  have e : (a.lift Q l).O 0 = U 0 := t.zero
  rw [← e] at p q p' q' f g
  exact ⟨Q,l,t,(a.lift Q l).block_mono (by rw [a.lift_r]; exact t.last) p q p' q' f g z⟩

theorem claim_cov (l : D.go a.r < W.cap j) (p : ok i (U 0) x) (q : ok i (U 0) y)
    (s : Step D 2 U V) (h : a.claim b U x y) :
    (a.lift D l).claim b V (move D (U 0) (V 0) x) (move D (U 0) (V 0) y) := by
  obtain ⟨Q,f,t,z⟩ := h
  have e₀ : (a.lift Q f).O 0 = U 0 := t.zero
  have g : (a.lift Q f).r < U 2 := by rw [a.lift_r]; exact t.last
  have live := Nat.lt_of_le_of_lt s.last s.right.room
  have w := D.take live (Nat.le_of_lt g)
  have v := a.diamond f l w
  refine ⟨D.raise Q,v,⟨?_,?_,?_,?_⟩,?_⟩
  · change (D.raise Q).Fixes (a.c.map D).cut
    rw [Cell.cut_action a.pos]
    exact D.transport_fix Q t.fix (Nat.le_of_lt (Nat.lt_trans a.cut a.edgeSlot.source))
  · exact (D.raise_go Q (a.O 0)).trans ((congrArg D.go t.zero).trans (s.early 0 (by decide)))
  · exact (D.raise_go Q (a.O 1)).trans ((congrArg D.go t.one).trans (s.early 1 (by decide)))
  · rw [a.lift_r,D.raise_go]
    exact Nat.lt_of_lt_of_le (D.strict t.last live) s.last
  rw [← a.swap f l w v,← s.early 0 (by decide),← e₀]
  rw [← e₀] at p q
  exact (a.lift Q f).block_lift w p q g s.last z

theorem claim_back (l : L.go a.r < W.cap i) (f : L.Fixes a.c.cut)
    (h : (a.lift L l).claim b U x y) : a.claim b U x y := by
  obtain ⟨Q,g,t,z⟩ := h
  have e := a.prod_live l g
  refine ⟨L.thenDo Q,e,⟨?_,?_,?_,?_⟩,?_⟩
  · have r := t.fix
    change Q.Fixes (a.c.map L).cut at r
    rw [Cell.cut_action a.pos] at r
    intro n m
    rw [Route.chain,f _ m]
    exact r _ (Nat.lt_of_lt_of_le m (L.nondecreasing
      (L.take l (Nat.le_of_lt (Nat.lt_trans a.cut (a.before 0))))))
  · exact (L.chain Q _).trans t.zero
  · exact (L.chain Q _).trans t.one
  · rw [Route.chain,← a.lift_r l]
    exact t.last
  rw [← a.lift_comp l g e]
  exact z

theorem claim_front (l : L.go a.r < W.cap i) (f : L.go a.r = a.r)
    (p : ok i (U 0) x) (h : a.claim b U x y) : (a.lift L l).claim b U x y := by
  obtain ⟨Q,g,t,z⟩ := h
  have e : Q.go (a.lift L l).r < W.cap i := by rwa [a.lift_r,f]
  have v := a.diamond l g e
  refine ⟨Q,e,⟨?_,?_,?_,?_⟩,?_⟩
  · rw [a.same_c l f]; exact t.fix
  · rw [a.same_O l f]; exact t.zero
  · rw [a.same_O l f]; exact t.one
  · rw [a.lift_r,f]; exact t.last
  rw [a.swap l g e v]
  have eq : (a.lift Q g).O 0 = U 0 := t.zero
  rw [← eq] at p
  intro j D
  exact ((a.lift Q g).block_fixed v (a.lift_holds g f) p).mpr z D

theorem claim_fixed (l : L.go a.r < W.cap i) (f : L.go a.r = a.r)
    (p : ok i (U 0) x) :
    (a.lift L l).claim b U x y ↔ a.claim b U x y :=
  ⟨a.claim_back l (fun _ q => a.fixing f _ (Nat.lt_trans q (Nat.lt_trans a.cut (a.before 0)))),
    a.claim_front l f p⟩

end Seed

end
end YarnI3.Label
