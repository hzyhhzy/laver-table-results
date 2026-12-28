import YarnI3.BandSpace

/-! Order, gaps and critical actions below the surviving tail. All the assertions include the stored local factor. -/
namespace YarnI3
open YarnI3.Dyadic F1PA.Machine Scene LTF.HUGE.Finite
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 9000
variable {H : Periods} {P Q S T : Domain H} {W : Scene H} {i j k : W.Ix}
  {n m a q : Nat} {C : Nat → Nat → Nat} {D : W.Route i j} {E : W.Route j k}

open Scene.Route
namespace ArrayRows.Room
variable (p : Room D n) {s t b : Nat}
include p

theorem post {a : Nat} (l : a < n) :
    Cell.ok W (reserve j n 0) (band H W.h (sky W.h (W.stage j).t a)) := by
  apply (p.valid _ _).1
  · exact Nat.le_trans (W.starts _) (sky_up ..)
  rw [← sky_next]
  exact sky_mono _ _ l

theorem above (e : a < b) (l : b < n) : (upper D a).below (upper D b) := by
  have r := sky_mono W.h (W.stage j).t e
  rw [sky_next] at r
  exact (Cell.below_iff (p.post (by omega : a < n)) (p.post l) p.step_live.slot).mpr
    (earlier r p.five)

theorem advance (k : q ≤ W.d j) (l : a+1 < n) :
    (upper D a).map ((book i).row D q) = upper D (a+1) := by
  unfold upper
  change (_ : Cell).map (D.factor.raise (entry j q)) = _
  rw [Cell.compose,← D.factor.exchange,← Cell.compose,sky_next]
  have e := sky_mono W.h (W.stage j).t l
  rw [sky_next,sky_next] at e
  rw [above_band j k p.five (sky_up ..) e (Nat.le_of_lt p.gap)]

theorem fixed_upper :
    ((book i).row D 0).Fixes (upper D 0).start := by
  have r := window_low j (W.stage j).t (step W.h)
    (Nat.le_trans (c_mono H (sky_up _ _ n)) (Nat.le_of_lt p.gap))
  unfold upper
  change (D.factor.raise (entry j 0)).Fixes _
  rw [entry_zero]
  have v : (band H W.h (sky W.h (W.stage j).t 0)).start = c H (W.stage j).t := by
    rw [start_band]; simp [sky]
  have g : ((band H W.h (sky W.h (W.stage j).t 0)).map D.factor).start =
      D.factor.go (c H (W.stage j).t) := congrArg D.factor.go v
  rw [g]
  exact D.factor.transport_fix _ r
    (Nat.le_trans (c_mono H (sky_up _ _ n)) (Nat.le_of_lt p.gap))

theorem lower_band {a : Nat} (d : tag a (a+1) ≤ W.d j) :
    Cell.ok W (reserve j n 0) (band H W.h (index W.h a)) := by
  apply (p.valid _ _).1
  · exact mono W.h (Nat.zero_le a)
  rw [← next]
  exact Nat.le_trans (fits d) (sky_up ..)

theorem low_top (d : tag a (a+1) ≤ W.d j) (l : 0 < n) :
    (lower D (tag a (a+1))).below (upper D 0) := by
  rw [lower,date_at]
  apply (Cell.below_iff (p.lower_band d) (p.post l) p.step_live.slot).mpr
  apply earlier _ p.five
  rw [← next]
  exact Nat.le_trans (fits d) (sky_up ..)

theorem low_order (e : a < b) (d : tag a (a+1) ≤ W.d j) (g : tag b (b+1) ≤ W.d j)
     : (lower D (tag a (a+1))).below (lower D (tag b (b+1))) := by
  rw [lower,lower,date_at,date_at]
  apply (Cell.below_iff (p.lower_band d) (p.lower_band g) p.step_live.slot).mpr
  apply earlier _ p.five
  rw [← next]
  exact mono W.h e

end ArrayRows.Room

end
end YarnI3
