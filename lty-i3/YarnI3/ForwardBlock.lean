import YarnI3.CrossWalk

/-! The first half of the comparison. If the guarded sign holds, then
a counterexample in the reading command would yield a forbidden walk
in a transported block of the uniform length. -/
namespace YarnI3.Label
open YarnI3.Dyadic F1PA.Machine LTF.HUGE.Finite Scene
noncomputable section
set_option maxHeartbeats 3100000
set_option maxRecDepth 10000
variable {H : Periods} {W : Scene H} {i j k : W.Ix} {u v w : Nat} {P : Domain H}
  {F : Clause P} {x x' y y' z : Label W} {U V T : Col} {b : Bool}
  {D : W.Route i j} {E : W.Route j k} {L M Q : W.Local i}

namespace Seed
variable {a : Seed F i} {C : Nat → Col} {n : Nat}

theorem sign_transfer (p : a.Prior T) (l : D.go (T W.h) < W.cap j)
    {d : Duo W} (g : (Pair H W).ok i (T 0) d)
    (t : ((F.B b).test W).holds i T (a.args (T 0),d)) :
    ((F.B b).test W).holds j (D.go ∘ T)
      ((P W).move D (a.O 0) (D.go (T 0)) a.p,push D (T 0) (D.go (T 0)) d) := by
  have s := Step.arrive (D := D) p.column l
  have e := s.short (Nat.le_trans (Nat.le_of_lt (F.under b)) (Nat.le_of_lt p.high))
  have r : Slot D (T 0) (D.go (T 0)) := s.slot
  rw [← (P W).before a.param p.base r]
  exact ((F.B b).test W).transfer (x := (a.args (T 0),d)) ⟨a.args_ok p.fits,g⟩ e t

theorem active_transfer (p : a.Prior T) (l : D.go (T W.h) < W.cap j)
    (k : F.active.rank ≤ W.h) (t : a.active T) :
    (F.active.test W).holds j (D.go ∘ T) ((P W).move D (a.O 0) (D.go (T 0)) a.p) := by
  have s := Step.arrive (D := D) p.column l
  have r : Slot D (T 0) (D.go (T 0)) := s.slot
  rw [← (P W).before a.param p.base r]
  exact (F.active.test W).transfer (a.args_ok p.fits) (s.short k) t

theorem close_block (p : a.Prior (C 0)) (g : Block W i n C)
    (m : F.cost ≤ n) (l : n ≤ W.h) (r : n ≤ W.d i)
    (k : F.active.rank ≤ W.h) (t : a.active (C 0))
    (s : C n W.h < w) {d : Duo W} (good : (Pair H W).ok i (C 0 0) d)
    (h : ((F.B b).test W).holds i (C 0) (a.args (C 0 0),d))
    (px : ok i (a.O 0) x) (py : ok i (a.O 0) y)
    (e : cmp i (C 0 0) d (push (Route.refl i) (a.next 0) (C 0 0) (a.start x y))) :
    a.block b w x y := by
  intro j D live X walk last
  have endRoom := D.take live (Nat.le_of_lt s)
  have b' := g.map W.total (W.index_large _) D.arrow endRoom
  have c := D.take endRoom (g.below (Nat.zero_le _) (Nat.le_refl _))
  have z := D.take c (Scene.below p.column (Nat.le_of_lt p.high))
  have f := cross p.before (Nat.le_trans (by decide : 1 ≤ 6) (Nat.le_of_lt F.six))
    (a.start_ok px py) good e z walk
  have inSlot := Slot.arrive (D.take c (Scene.below p.column (Nat.zero_le _)))
  have args : Slot D (a.O 0) (D.go (C 0 0)) := inSlot.back p.base.inc
  exact F.close (b := b) (C := fun v => D.go ∘ C v) m l (Nat.le_trans r D.depth) b'
    ((P W).valid a.param args) (active_transfer p c k t) f ((Pair H W).valid good inSlot)
    (sign_transfer (b := b) p c good h)
    (a.carry_KB (b := b) p.before z (walk.2.1 6).ok last)

end Seed

end
end YarnI3.Label
