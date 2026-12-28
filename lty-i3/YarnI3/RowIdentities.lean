import YarnI3.ArrayCodes

/-! The two application identities are simultaneous at every internal index, including nonstandard ones. -/
namespace YarnI3
open YarnI3.Dyadic F1PA.Machine Scene LTF.HUGE.Finite Label
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 9000
variable {H : Periods} {P Q T : Domain H} {W : Scene H} {i j k : W.Ix}
  {n m a q : Nat} {C : Nat → Nat → Nat} {D : W.Route i j} {E : W.Route j k}

namespace ArrayRows
variable {G : Matrix H} {b : Bool} {U V : Col}

open Concrete SortOf
variable {u : Coordinated (names H)}

namespace Model
variable (M : Model H)

open LTF.A.Model (S le lt pair mul)

theorem raises_of {f g h : NumArg (names H)}
    (l : M.u.yes (fun r => (entry r.i (f.atRun r)).raise (entry r.i (g.atRun r)) =
      entry r.i (h.atRun r))) : M.Raises f g h := by
  apply M.u.mono (M.u.and M.init l)
  rintro r ⟨⟨p⟩,v⟩
  change (r.R.now _).raise (r.R.now _) = r.R.now _
  rw [p.row (f.atRun r),p.row (g.atRun r),p.row (h.atRun r)]
  exact (p.path.factor.distribute _ _).symm.trans (congrArg _ v)

variable {x y z : M.arith.X}

theorem inner_row (p : le x y) (l : lt (S y) z) :
    M.Raises (M.code x z) (M.code y z) (M.code (S y) z) := by
  apply M.raises_of
  apply M.u.mono (M.u.and (M.digit_le p) (M.u.and (M.next_lt l)
    (M.u.and (M.idx_digit x z) (M.u.and (M.idx_digit y z)
      (M.u.and (M.idx_digit (S y) z) (M.succ_digit y))))))
  rintro r ⟨h,t,a,b,c,d⟩
  rw [a,b,c,d,entry_at _ (by omega : M.digit x r < M.digit z r),
    entry_at _ (by omega : M.digit y r < M.digit z r),entry_at _ t]
  exact interior _ h _

theorem back_row (l : lt x y) :
    M.Raises (M.code y (S y)) (M.code x (S y)) (M.code x y) := by
  apply M.raises_of
  apply M.u.mono (M.u.and (M.digit_lt l) (M.u.and (M.idx_digit y (S y))
    (M.u.and (M.idx_digit x (S y)) (M.u.and (M.idx_digit x y) (M.succ_digit y)))))
  rintro r ⟨h,a,b,c,d⟩
  have k : Nat.le ((M.code y (S y)).atRun r) (r.W.d r.i) := (M.code y (S y)).valid r
  rw [a,d] at k
  rw [a,b,c,d,entry_at _ (Nat.lt_succ_self _),
    entry_at _ (by omega : M.digit x r < M.digit y r + 1),entry_at _ h]
  exact boundary _ (fits k) _

theorem top_row (l : le x y) :
    M.Raises (M.code x (S y)) (M.code y (S y)) (rowZero _) := by
  apply M.raises_of
  apply M.u.mono (M.u.and (M.digit_le l) (M.u.and (M.idx_digit y (S y))
    (M.u.and (M.idx_digit x (S y)) (M.succ_digit y))))
  rintro r ⟨h,a,b,d⟩
  have k : Nat.le ((M.code y (S y)).atRun r) (r.W.d r.i) := (M.code y (S y)).valid r
  rw [a,d] at k
  change _ = entry _ 0
  rw [b,a,d,entry_zero,entry_at _ (Nat.lt_succ_self _),
    entry_at _ (by omega : M.digit x r < M.digit y r + 1)]
  exact edge_top _ h (fits k)

end Model

end ArrayRows

end
end YarnI3
