import YarnI3.NumericalTest
import YarnI3.Collect

/-! Every selected stage predicate on the numerical sort is represented by an actual subset of internal omega, also in the lowest pure ZF model. -/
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
variable (D : Scene H → Nat → Prop)

theorem flags_above (n : Nat) :
    ∃ b, ∀ t, M.R (n+1) t b ↔ ∃ i, M.accepted D i ∧ M.bar (n+1) i = t := by
  have g (a : M.Ln n) (k : M.passes D a.val) : (M.Bn n).W a := by
    obtain ⟨i,h⟩ := M.passes_bottom D k
    have e : M.numeralLabel n i = a := Subtype.ext h
    rw [← e]
    exact M.numerals_well n i
  obtain ⟨b,q⟩ := M.pilot.collect_old n (M.passes_test D) g
  refine ⟨b,fun t => (q t).trans ?_⟩
  constructor
  · rintro ⟨a,l,rfl⟩
    obtain ⟨i,h⟩ := M.passes_bottom D l
    have e : M.numeralLabel n i = a := Subtype.ext h
    subst a
    exact ⟨i,(M.passes_digits _ _).mp l,(M.bar_up _ _).symm⟩
  rintro ⟨i,k,rfl⟩
  exact ⟨M.numeralLabel n i,(M.passes_digits _ _).mpr k,M.bar_up _ _⟩

theorem flags (n : Nat) : ∃ b, ∀ i, M.R n (M.bar n i) b ↔ M.accepted D i := by
  obtain ⟨b,h⟩ := M.flags_above D n
  have s (z : M.N (n+1)) (p : M.R (n+1) z b) :
      M.R (n+1) z (M.liftTo n (M.world n).w) := by
    obtain ⟨i,_,rfl⟩ := (h z).mp p
    rw [← M.bar_up]
    exact (M.up_mem n _ _).mp (M.nat n _)
  obtain ⟨a,e⟩ := (M.pilot.row n).pullback (M.pilot.row (n+1)) (M.pilot.step_inc n)
    (x := (M.world n).w) (y := b) s
  change M.liftTo n a = b at e
  refine ⟨a,fun i => ?_⟩
  rw [M.up_mem,e,M.bar_up,h]
  refine ⟨?_,fun k => ⟨_,k,rfl⟩⟩
  rintro ⟨j,k,t⟩
  exact M.bar_inj t ▸ k

end Model

end ArrayRows

end
end YarnI3
