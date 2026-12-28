import YarnI3.Designs

/-! Comparison of a recorded reading with the sign of the formula using a named image. Only a finite number of tail edges is needed, uniformly in both names. -/
namespace YarnI3
open YarnI3.Dyadic F1PA.Machine Scene LTF.HUGE.Finite Label
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 9000
variable {H : Periods} {P Q S T : Domain H} {W : Scene H} {i j k : W.Ix}
  {n m a q : Nat} {C : Nat → Nat → Nat} {D : W.Route i j} {E : W.Route j k}

namespace Label.Clause.Witness
variable {F : Clause Q} {R : Roster i} {p : (Q W).α} {d c : Cell}
  {x x' y z : Label W} {b : Bool}

theorem block (g : Block W i n C) (r : R.Ready n C)
    (l : F.length+1 ≤ n) (high : n ≤ W.h) (wide : n ≤ W.d i)
    (idx : q ≤ W.d i)
    (w : F.Witness (R.now q) (C 0) p d c z)
    (px : ok i (C 0 0) x) (px' : ok i (C 0 0) x') (py : ok i (C 0 0) y)
    (f : Label.full i (C 0) x) (h : Label.full i (C 0) y)
    (first : x.cell.le d) (second : y.cell.below c)
    (pair : (space H W).Matches (R.now q) (C 0 0) (C 1 0) x x')
    (yes : ((F.origin b).test W).holds i (C 0) (p,x',y))
    (no : value z (!b) (C 0) x y) : False := by
  obtain ⟨a,j,e,rfl,rfl,rfl,rfl⟩ := w
  have k : 1 ≤ n := by omega
  have l' : F.length ≤ W.h := by omega
  have g' : F.length ≤ W.d i := by omega
  let B := fun m => C (1+m)
  have t : Block W i F.length B := Block.interval g (by omega : 1+F.length ≤ n)
  have alignment : Aligned (R.now q) n C := fun m p => r.sync g idx p
  have sync : Aligned a.R n C := e.symm ▸ alignment
  have m := g.2 0 1 (by decide) k
  have slot := edge_slot m
  have v : (F.origin b).rank ≤ W.h := by
    have hh := F.under b
    exact Nat.le_trans (show (F.origin b).rank ≤ (F.B b).rank from by
      cases b <;> simp only [Clause.origin,Clause.B,Clause.guarded,Signs.get,Signs.guard,
        Request.both,Request.reject] <;> simp <;> omega)
      (Nat.le_trans (Nat.le_of_lt hh) (Nat.le_trans (Nat.le_of_lt F.tall) l'))
  have a' := a.args_ok j.prior.fits
  have legal : (Input Q W).ok i (C 0 0) (a.args (C 0 0),x',y) := ⟨a',px',py⟩
  have t' : ((F.origin b).test W).holds i (C 1)
      ((Q W).move (Route.refl i) (C 0 0) (C 1 0) (a.args (C 0 0)),
        prolong i (C 0 0) (C 1 0) x',prolong i (C 0 0) (C 1 0) y) :=
    ((F.origin b).test W).pass m v legal yes
  have h' : move a.R (C 0 0) (C 1 0) x = prolong i (C 0 0) (C 1 0) x' := by
    rw [e]
    exact pair
  rw [a.args_ext j.prior.fits slot,← h'] at t'
  exact a.compare j.prior t (sync.tail (by omega : 1+F.length ≤ n)) m (sync _ k)
    (Nat.le_refl _) l' g' j.active ⟨px,py,first,second⟩ f h t' no

end Label.Clause.Witness

end
end YarnI3
