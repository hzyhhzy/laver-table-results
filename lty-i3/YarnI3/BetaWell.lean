import YarnI3.BetaObservation

/-! Well-foundedness of every bottom label by strong induction in the chosen numerical sort. No external well-ordering of its nonstandard numbers is used. -/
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

open LTF.A.Model (not_lt_zero lt_succ lt_succ_self)
open F1PA.Labels

theorem induction {p : M.arith.X → Prop} (d : M.arith.Observed p)
    (step : ∀ x, (∀ y, lt y x → p y) → p x) (x : M.arith.X) : p x := by
  apply step
  apply d.prefix.induction
  · exact fun y h => (not_lt_zero y h).elim
  intro i ih y l
  rcases lt_succ.mp l with h|rfl
  · exact ih y h
  exact step _ ih

theorem numerals_well (n : Nat) (x : M.arith.X) : (M.Bn n).W (M.numeralLabel n x) := by
  have o : M.arith.Observed (fun i => (M.Bn n).W (M.numeralLabel n i)) := by
    have v := M.base.ordinary (p := M.base.Safe (M.pilot.step n))
      (M.base.safe_local (.lit _) .self)
    exact (M.observed v).congr (fun i => M.base.safe_iff (M.numeralLabel n i))
  apply M.induction o _ x
  intro i h
  apply Board.good
  intro a g
  obtain ⟨j,k,e⟩ := M.child_number.mp g
  have m : M.numeralLabel n j = a := Subtype.ext e
  rw [← m]
  exact h j k

def bar (n : Nat) (x : M.arith.X) : M.N n := (M.pilot.row n).val (M.numeralLabel n x)

theorem bar_up (n : Nat) (x : M.arith.X) :
    M.liftTo n (M.bar n x) = M.bar (n+1) x := M.ascend _ (M.numerals_well _ _)

theorem bar_moves (f : NumArg (names H)) (l : n+1 < M.extra+6) (x : M.arith.X) :
    M.J f l (M.bar n x) = M.bar (n+1) x := by
  unfold bar
  rw [M.J_at _ _ (M.numerals_well _ _)]
  exact congrArg _ (Subtype.ext (M.beta_fixed f x))

theorem bar_mem (n : Nat) (x : M.arith.X) (t : M.N n) :
    M.R n t (M.bar n x) ↔ ∃ y, lt y x ∧ M.bar n y = t := by
  obtain ⟨a,g,rfl⟩ := (M.pilot.row n).represent t
  apply ((M.pilot.row n).in_set g (M.numerals_well n x)).trans
  constructor
  · rintro ⟨b,c,s⟩
    obtain ⟨i,k,e⟩ := M.child_number.mp c
    have m : M.numeralLabel n i = b := Subtype.ext e
    subst b
    exact ⟨i,k,(((M.pilot.row n).same g (M.numerals_well _ _)).mpr s).symm⟩
  rintro ⟨i,k,e⟩
  exact ⟨M.numeralLabel n i,M.child_number.mpr ⟨_,k,rfl⟩,
    ((M.pilot.row n).same g (M.numerals_well _ _)).mp e.symm⟩

end Model

end ArrayRows

end
end YarnI3
