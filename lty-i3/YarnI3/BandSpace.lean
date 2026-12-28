import YarnI3.Arrays

/-! Space below a surviving column. Bounds are stated at the target before the accumulated local row acts, so they apply even to indices born at this target. -/
namespace YarnI3
open YarnI3.Dyadic F1PA.Machine Scene LTF.HUGE.Finite
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 9000
variable {H : Periods} {P Q S T : Domain H} {W : Scene H} {i j k : W.Ix}
  {n m a q : Nat} {C : Nat → Nat → Nat} {D : W.Route i j} {E : W.Route j k}

open Scene.Route F1PA.Machine.Ray
namespace ArrayRows

def reserve (i : W.Ix) (m : Nat) := relative H W.h (W.stage i).t (2*m)

structure Room (D : W.Route i j) (n : Nat) : Prop where
  height : 6 ≤ W.h
  live : D.go (reserve i n W.h) < W.cap j

namespace Room
variable (p : Room D n) {s t : Nat}
include p

theorem five : 5 ≤ W.h := Nat.le_trans (by decide) p.height

theorem factor_edge : D.factor.go (reserve j n W.h) < W.cap j := by
  have h := p.live
  rw [reserve,factor_relative] at h
  exact h

theorem gap : c H (sky W.h (W.stage j).t n) < W.cap j := by
  have u := D.factor.source p.factor_edge
  have v : reserve j n 0 = c H (sky W.h (W.stage j).t n) := by
    exact (congrFun (sky_pair H W.h (W.stage j).t n 0) 0).trans (origin ..)
  rw [← v]
  exact Nat.lt_of_le_of_lt (c_mono H (Nat.add_le_add_left (delta_mono (Nat.zero_le W.h)) _)) u

theorem step_live : Step D.factor W.h (reserve j n) (D.go ∘ reserve i n) := by
  have col : F1PA.Machine.Ray.Column (W.cap j) W.h (reserve j n) := by
    have h := D.factor.source p.factor_edge
    refine ⟨h,?_⟩
    intro x y l q
    apply c_strict H
    apply Nat.add_lt_add_left
    apply Nat.add_lt_add_left
    have v : (dest W.h x : Nat) < dest W.h y := Ray.dest_lt W.h l
    have g : W.h+1 ≤ dest W.h x := by
      have w : Ray.idx W.h 0 x = Ray.dest W.h x := Ray.idx_zero ..
      rw [← w]; exact Ray.idx_high W.h 0 x
    unfold offset
    omega
  have e : D.go ∘ reserve i n = D.factor.go ∘ reserve j n := funext fun _ => factor_relative D _ _
  rw [e]
  exact Step.arrive col p.factor_edge

theorem valid (q : time W.h 0 ≤ s) (l : s+step W.h ≤ sky W.h (W.stage j).t n) :
    Cell.ok W (reserve j n 0) (band H W.h s) ∧ Cell.free j (reserve j n) (band H W.h s) := by
  have e : reserve j n = relative H W.h (sky W.h (W.stage j).t n) 0 := sky_pair H W.h (W.stage j).t n 0
  rw [e]
  have h := D.factor.source p.factor_edge
  rw [e] at h
  exact fits_band j q l h p.height

theorem placed (q : time W.h 0 ≤ s) (l : s+step W.h ≤ sky W.h (W.stage j).t n) :
    Cell.ok W (D.go (reserve i n 0)) ((band H W.h s).map D.factor) ∧
    Cell.free j (D.go ∘ reserve i n) ((band H W.h s).map D.factor) := by
  have t := p.valid q l
  exact ⟨Cell.valid t.1 p.step_live.slot,Cell.transfer t.1
    (p.step_live.short p.height) t.2⟩

theorem upper_at (l : m < n) : Cell.ok W (D.go (reserve i n 0)) (upper D m) ∧
    Cell.free j (D.go ∘ reserve i n) (upper D m) := by
  apply p.placed (Nat.le_trans (W.starts j) (sky_up ..))
  rw [← sky_next]
  exact sky_mono _ _ l

theorem lower_at (l : 0 < n) (g : q ≤ W.d j) :
    Cell.ok W (D.go (reserve i n 0)) (lower D q) ∧
    Cell.free j (D.go ∘ reserve i n) (lower D q) := by
  obtain ⟨a,b⟩ := date_range j g
  apply p.placed a
  have e := sky_mono W.h (W.stage j).t l
  rw [sky_next] at e
  exact Nat.le_trans (Nat.add_le_add_right (Nat.le_trans b (sky_up ..)) _) e

end Room
end ArrayRows

end
end YarnI3
