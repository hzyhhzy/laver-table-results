import YarnI3.BandOrder

/-! Each row fixes every earlier band, advances the intermediate ones by one step, then sends the last low band to the first high band. -/
namespace YarnI3
open YarnI3.Dyadic F1PA.Machine Scene LTF.HUGE.Finite
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 9000
variable {H : Periods} {P Q S T : Domain H} {W : Scene H} {i j k : W.Ix}
  {n m a q : Nat} {C : Nat → Nat → Nat} {D : W.Route i j} {E : W.Route j k}

open Scene.Route
namespace ArrayRows
abbrev num (a : Nat) := tag a (a+1)
abbrev young (D : W.Route i j) (a : Nat) := lower D (num a)
abbrev localRow (D : W.Route i j) (a b : Nat) := (book i).row D (tag a b)
variable {b v : Nat}

theorem young_eq (D : W.Route i j) (a : Nat) :
    young D a = (band H W.h (index W.h a)).map D.factor := by rw [young,lower,num,date_at]

theorem local_eq (D : W.Route i j) (p : a < b) :
    localRow D a b = D.factor.raise (part j a b) := congrArg D.factor.raise (entry_at j p)

namespace Room
variable (p : Room D n)
include p

theorem first_fix (e : a < b) (u : tag a b ≤ W.d j) :
    (localRow D a b).Fixes (young D a).start := by
  have z := fits u
  have k := Nat.le_trans (c_mono H (Nat.le_trans z (sky_up _ _ n))) (Nat.le_of_lt p.gap)
  have l := mono W.h (Nat.le_of_lt e)
  have g : ((band H W.h (index W.h a)).map D.factor).start = D.factor.go (c H (index W.h a)) :=
    congrArg D.factor.go (start_band ..)
  rw [young_eq,local_eq D e,g]
  exact D.factor.transport_fix _ (past_fixes j l k) (Nat.le_trans (c_mono H l) k)

theorem advance_low (e : a ≤ v) (l : v+1 < b) (u : tag a b ≤ W.d j) :
    (young D v).map (localRow D a b) = young D (v+1) := by
  rw [young_eq,young_eq,local_eq D (by omega : a < b),Cell.compose,
    ← D.factor.exchange,← Cell.compose,before_band j p.five e l]
  exact Nat.le_trans (c_mono H (Nat.le_trans (fits u) (sky_up _ _ n))) (Nat.le_of_lt p.gap)

theorem exit_low (e : a ≤ v) (u : tag a (v+1) ≤ W.d j) (l : 0 < n) :
    (young D v).map (localRow D a (v+1)) = upper D 0 := by
  rw [young_eq,local_eq D (by omega : a < v+1),Cell.compose,
    ← D.factor.exchange,← Cell.compose,boundary_band j p.five e (fits u)]
  · simp only [upper,sky,Nat.zero_mul,Nat.add_zero]
  have m := sky_mono W.h (W.stage j).t l
  simp only [sky,Nat.one_mul] at m
  exact Nat.le_trans (c_mono H m) (Nat.le_of_lt p.gap)

end Room
end ArrayRows

end
end YarnI3
