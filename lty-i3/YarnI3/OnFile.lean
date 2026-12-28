import YarnI3.Future

/-! Retaining a record with its source below the surviving tail. The total number of discarded edges includes both source edges. -/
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

structure StoredAt (a : Seed F i) (U : Col) : Prop where
  prior : a.Prior U
  ranks : F.active.rank ≤ W.h
  active : a.active U
  full : Label.full i U (a.record prior.fits)

namespace StoredAt
variable {a : Seed F i} (h : a.StoredAt U)
include h

theorem pass (e : Ray.Edge (W.cap i) W.h U V) : a.StoredAt V := by
  refine ⟨h.prior.late e,h.ranks,a.active_pass h.prior.fits h.ranks e h.active,?_⟩
  have p := pass_full (a.record_ok h.prior.fits) e h.prior.six h.full
  rwa [a.record_ext h.prior.fits (h.prior.late e).fits (edge_slot e).inc] at p

theorem send (D : W.Route i j) (g : D.go (U W.h) < W.cap j)
    (l : D.go a.r < W.cap j) : (a.lift D l).StoredAt (D.go ∘ U) := by
  have s := Step.arrive h.prior.column g
  refine ⟨h.prior.lift D g l,h.ranks,?_,?_⟩
  · have p := (F.active.test W).transfer (a.args_ok h.prior.fits) (s.short h.ranks) h.active
    rw [a.args_move h.prior.fits s.slot l] at p
    exact p
  have p := full_send (a.record_ok h.prior.fits) (s.short h.prior.six) h.full
  rwa [a.record_move h.prior.fits s.slot] at p

end StoredAt
end Seed

namespace Source
variable {C : Nat → Col} (s : Source F i (C 0) (C 1))

theorem store {n : Nat} (g : Block W i (n+5) C) (t : Aligned s.R (n+5) C)
    (l : F.length ≤ n) (r : n ≤ W.h) (d : n ≤ W.d i)
    (p : (F.active.test W).holds i (C 0) s.p) (a : Cell.free i (C 0) s.c) :
    s.seed.StoredAt (C (n+5)) := by
  let B := fun m => C (2+m)
  have q : Block W i (n+3) B := Block.interval g (by omega : 2+(n+3) ≤ n+5)
  have w : Aligned s.R (n+3) B := t.tail (by omega : 2+(n+3) ≤ n+5)
  have e := g.2 1 2 (by decide) (by omega)
  have z := g.2 1 (n+5) (by omega) (Nat.le_refl _)
  have high := Nat.le_trans F.ranks (Nat.le_trans l r)
  refine ⟨s.prior z,high,s.active z high p,?_⟩
  have v := s.full (C := B) e q w l r d p a
  have f : B (n+3) = C (n+5) := congrArg C (by omega : 2+(n+3) = n+5)
  have aux {Y Z : Col} (h : Y = Z) {y : s.seed.Fits (Y 0)} {z : s.seed.Fits (Z 0)}
      (k : Label.full i Y (s.seed.record y)) : Label.full i Z (s.seed.record z) := by
    subst Z
    exact k
  exact aux f v

end Source

end
end YarnI3.Label
