import YarnI3.BetaWell

/-! The collapse does not identify any two different numerals, and the empty set and successor agree in each structure. -/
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

open F1PA.Sets
open LTF.A.Model (lt_trichotomy lt_succ not_lt_zero)
variable {x y : M.arith.X}

theorem bar_empty (n : Nat) : Empty (M.R n) (M.bar n (LTF.A.Model.num 0)) := by
  intro t h
  obtain ⟨y,g,_⟩ := (M.bar_mem n _ t).mp h
  exact not_lt_zero _ g

theorem bar_succ (n : Nat) (x : M.arith.X) :
    Succ (M.R n) (M.bar n x) (M.bar n (S x)) := by
  intro t
  rw [M.bar_mem,M.bar_mem]
  constructor
  · rintro ⟨j,h,rfl⟩
    rcases lt_succ.mp h with g|rfl
    · exact .inl ⟨_,g,rfl⟩
    exact .inr rfl
  rintro (⟨j,h,rfl⟩|rfl)
  · exact ⟨j,lt_succ.mpr (.inl h),rfl⟩
  exact ⟨_,lt_succ.mpr (.inr rfl),rfl⟩

theorem bar_lt (n : Nat) (e : lt x y) : M.R n (M.bar n x) (M.bar n y) :=
  (M.bar_mem n _ _).mpr ⟨_,e,rfl⟩

theorem bar_inj {n : Nat} (h : M.bar n x = M.bar n y) : x = y := by
  rcases lt_trichotomy x y with e|e|e
  · exact (no_self (M.pilot.pure n) (M.bar n y) (by have k := M.bar_lt n e; rwa [h] at k)).elim
  · exact e
  exact (no_self (M.pilot.pure n) (M.bar n y) (by have k := M.bar_lt n e; rwa [h] at k)).elim

theorem bar_lt_iff (n : Nat) (x y : M.arith.X) : M.R n (M.bar n x) (M.bar n y) ↔ lt x y := by
  refine ⟨fun h => ?_,M.bar_lt n⟩
  obtain ⟨i,e,k⟩ := (M.bar_mem n _ _).mp h
  exact M.bar_inj k ▸ e

end Model

end ArrayRows

end
end YarnI3
