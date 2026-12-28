import YarnI3.GraphTable

/-! A record moved by a synchronizer can be read two columns later. This avoids any convention about columns after their last specified coordinate. -/
namespace YarnI3
open YarnI3.Dyadic F1PA.Machine Scene LTF.HUGE.Finite Label
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 9000
variable {H : Periods} {P Q S T : Domain H} {W : Scene H} {i j k : W.Ix}
  {n m a q : Nat} {C : Nat → Nat → Nat} {D : W.Route i j} {E : W.Route j k}

namespace ArrayRows
variable {G : Matrix H} {b : Bool} {U V : Col}

namespace Shift
variable {R : Roster i} {x y z z' : Label W} {d c : Cell}

theorem extended (g : Block W i n C) (r : R.Ready n C) (l : 2 ≤ n)
    (p : q ≤ W.d i)
    (w : G.F.Witness (R.now a) (C 0) () d c z)
    (h : (Label.space H W).Matches (R.now q) (C 0 0) (C 1 0) z z')
    (k : ok i (C 0 0) z') :
    G.F.Witness ((R.now q).raise (R.now a)) (C 2) ()
      (d.map (R.now q)) (c.map (R.now q)) (prolong i (C 0 0) (C 2 0) z') := by
  have m := r.sync g p (by omega : 0 < n)
  have e : Ray.Edge (W.cap i) W.h ((R.now q).go ∘ C 0) (C 2) :=
    replace_edge (g.2 1 2 (by decide) l) (fun _ l => (m _ l).symm) (fun _ _ => rfl)
  have v := w.send (R.now q) (by
    rw [m W.h (Nat.le_refl _)]
    exact (g.1 1 (by omega)).column.room)
  have f := v.pass e
  have z₁ : move (R.now q) (C 0 0) (C 1 0) z = prolong i (C 0 0) (C 1 0) z' := h
  have j : prolong i (C 1 0) (C 2 0) (prolong i (C 0 0) (C 1 0) z') =
      prolong i (C 0 0) (C 2 0) z' :=
    (Label.space H W).after k (Block.slot g (by omega : 1 ≤ n)) (edge_slot (g.2 1 2 (by decide) l))
  simp only [Function.comp_apply,m 0 (Nat.zero_le _),z₁,j] at f
  exact f

theorem rank (b : Bool) : (G.F.origin b).rank ≤ G.F.length := by
  refine Nat.le_trans ?_ (Nat.le_trans (Nat.le_of_lt (G.F.under b)) (Nat.le_of_lt G.F.tall))
  cases b <;> simp only [Clause.origin,Clause.B,Clause.guarded,Signs.get,Signs.guard,
    Request.both,Request.reject] <;> simp <;> omega

end Shift

end ArrayRows

end
end YarnI3
