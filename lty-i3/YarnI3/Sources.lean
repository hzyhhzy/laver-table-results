import YarnI3.RecordTheorem

/-! Taking the first synchronized edge as the source of a record. -/
namespace YarnI3.Label
open YarnI3.Dyadic F1PA.Machine LTF.HUGE.Finite Scene
noncomputable section
set_option maxHeartbeats 3100000
set_option maxRecDepth 10000
variable {H : Periods} {W : Scene H} {i j k : W.Ix} {u v w : Nat} {P : Domain H}
  {F : Clause P} {x x' y y' z : Label W} {U V T : Col} {b : Bool}
  {D : W.Route i j} {E : W.Route j k} {L M Q : W.Local i}

structure Source (F : Clause P) (i : W.Ix) (O V : Col) where
  high : F.width < W.h
  edge : Ray.Edge (W.cap i) W.h O V
  R : W.Local i
  sync : Sync R O V
  p : (P W).α
  param : (P W).ok i (O 0) p
  d : Cell
  c : Cell
  gd : Cell.ok W (O 0) d
  gc : Cell.ok W (O 0) c
  dc : d.below c
  dc' : (d.map R).below c

namespace Source
variable {O : Col} (s : Source F i O V)

def seed : Seed F i where
  O n := O (min n F.width)
  R := s.R
  edge := by
    apply replace_edge (prefix_edge s.edge (Nat.le_of_lt s.high))
    · intro m h
      rw [Nat.min_eq_left h]
    intro m h
    simp only [Function.comp_apply,Nat.min_eq_left h]
    exact (s.sync _ (Nat.le_trans h (Nat.le_of_lt s.high))).symm
  plateau n h := by rw [Nat.min_eq_right h,Nat.min_self]
  p := s.p
  param := s.param
  d := s.d
  c := s.c
  gd := s.gd
  gc := s.gc
  dc := s.dc
  dc' := s.dc'

theorem next {m : Nat} (h : m ≤ F.width) : s.seed.next m = V m := by
  change s.R.go (O (min m F.width)) = V m
  rw [Nat.min_eq_left h]
  exact s.sync _ (Nat.le_trans h (Nat.le_of_lt s.high))

theorem prior (e : Ray.Edge (W.cap i) W.h V U) : s.seed.Prior U := by
  refine ⟨s.high,?_,O,s.edge.trans e,?_⟩
  · exact replace_edge (prefix_edge e (Nat.le_of_lt s.high))
      (fun _ h => (s.next h).symm) (fun _ _ => rfl)
  exact fun _ h => congrArg O (Nat.min_eq_left h)

theorem active (e : Ray.Edge (W.cap i) W.h V U) (l : F.active.rank ≤ W.h)
    (a : (F.active.test W).holds i O s.p) : s.seed.active U :=
  show (F.active.test W).holds i U ((P W).move (Route.refl i) (O 0) (U 0) s.p) from
    (F.active.test W).pass (s.edge.trans e) l s.param a

theorem free (e : Ray.Edge (W.cap i) W.h V U) (a : Cell.free i O s.c) :
    Cell.free i U s.seed.c :=
  Cell.pass s.gc (s.edge.trans e) (s.prior e).six a

theorem live (D : W.Route i j) (l : D.go (V W.h) < W.cap j) :
    D.go s.seed.r < W.cap j := by
  unfold Seed.r
  rw [s.next (Nat.le_refl _)]
  exact D.take l (Scene.below s.edge.right (Nat.le_of_lt s.high))

def image (D : W.Route i j) (l : D.go (V W.h) < W.cap j) :
    Source F j (D.go ∘ O) (D.go ∘ V) :=
  let a := s.seed.lift D (s.live D l)
  ⟨s.high,carry_edge D s.edge l,a.R,s.sync.image D,a.p,a.param,a.d,a.c,a.gd,a.gc,a.dc,a.dc'⟩

theorem image_seed (D : W.Route i j) (l : D.go (V W.h) < W.cap j)
    (g : D.go s.seed.r < W.cap j) :
    (s.image D l).seed = s.seed.lift D g := Seed.ext rfl rfl rfl rfl rfl

theorem full {C : Nat → Col} {n : Nat} (e : Ray.Edge (W.cap i) W.h V (C 0))
    (g : Block W i (n+3) C) (t : Aligned s.R (n+3) C)
    (l : F.length ≤ n) (r : n ≤ W.h) (d : n ≤ W.d i)
    (p : (F.active.test W).holds i O s.p) (a : Cell.free i O s.c) :
    Label.full i (C (n+3))
      (s.seed.record (s.seed.prior_at (s.prior e) g (Nat.le_refl _)).fits) :=
  s.seed.full_after (s.prior e) g t l r d (s.active e (Nat.le_trans F.ranks
    (Nat.le_trans l r)) p) (s.free e a)

end Source

end
end YarnI3.Label
