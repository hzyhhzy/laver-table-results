import YarnI3.UnaryTests

/-! The next cut contains a set of exactly the numerals of the selected arithmetic. -/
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
open F1PA.Labels

theorem ground (x : Obj M.u) : ¬ M.base.zero.Lower x ↔ ∃ i, M.betaN i = x := by
  have b : x.Same M.base.zero ∨ M.base.zero.Lower x := by
    apply M.u.iff_or.mp
    apply M.u.mono M.base.base
    intro r e
    change (x.rep.label r).cell = (M.base.zero.rep.label r).cell ∨
      Cell.below (M.base.zero.rep.label r).cell (x.rep.label r).cell
    rw [((Env.bottom_iff _ _).mp e).1]
    cases (x.rep.label r).cell with
    | bottom => exact .inl rfl
    | upper => exact .inr trivial
  refine ⟨fun h => M.has_digit (b.resolve_right h),?_⟩
  rintro ⟨i,rfl⟩ g
  obtain ⟨r,u,k⟩ := M.u.get (M.u.and (M.beta_at i) g)
  change Cell.below _ ((M.betaN i).rep.label r).cell at k
  rw [((Env.bottom_iff _ _).mp u).1] at k
  exact k.elim

theorem digit_row (n : Nat) :
    ∃ t : M.Ln (n+1), ∀ z : M.Ln (n+1),
      (M.Bn (n+1)).child z t ↔ ∃ i, M.numeralLabel (n+1) i = z := by
  have l := M.base.ordinary (p := fun x => ¬ M.base.zero.Lower x)
    (.neg (.low (Cut.One.lit _) Cut.One.self))
  obtain ⟨t,f,g⟩ := M.base.record l (M.pilot.above_zero n)
  refine ⟨⟨t,(Obj.same_lower f (Obj.same_rfl _)).mpr (M.pilot.grow n)⟩,fun z => ?_⟩
  apply (g z.val).trans
  rw [M.ground]
  constructor
  · rintro ⟨_,i,e⟩
    exact ⟨i,Subtype.ext e⟩
  rintro ⟨i,rfl⟩
  exact ⟨M.beta_below n i,i,rfl⟩

theorem all_numbers_above (n : Nat) :
    ∃ b, ∀ t, M.R (n+1) t b ↔ ∃ i, M.bar (n+1) i = t := by
  obtain ⟨b,h⟩ := M.digit_row n
  have g : (M.Bn (n+1)).W b := by
    apply Board.good
    intro a k
    obtain ⟨i,rfl⟩ := (h _).mp k
    exact M.numerals_well _ _
  refine ⟨(M.pilot.row _).val b,fun t => ?_⟩
  obtain ⟨a,p,rfl⟩ := (M.pilot.row (n+1)).represent t
  apply ((M.pilot.row _).in_set p g).trans
  constructor
  · rintro ⟨z,c,s⟩
    obtain ⟨i,rfl⟩ := (h _).mp c
    exact ⟨i,(((M.pilot.row _).same p (M.numerals_well _ _)).mpr s).symm⟩
  rintro ⟨i,e⟩
  exact ⟨M.numeralLabel _ i,(h _).mpr ⟨_,rfl⟩,
    ((M.pilot.row _).same p (M.numerals_well _ _)).mp e.symm⟩

end Model

end ArrayRows

end
end YarnI3
