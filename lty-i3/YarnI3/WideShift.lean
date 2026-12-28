import YarnI3.WideSquare

/-! Restrictions match two levels below the chart, and their images are entries of the acting row. -/
namespace YarnI3
open F1PA.Sets
open LTF.HUGE.Standard (PureZF)
open LTF.HUGE.Standard.Template
open LTF.B LTF.B.Fm
open LaverReflection (N T Z)
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 9800
variable {X Y U : Type} {r : X → X → Prop} {s : Y → Y → Prop} {t : U → U → Prop}

open YarnI3.Dyadic Scene Label Concrete SortOf
open LTF.A.Model (S le lt add lt_succ_self le_refl le_add_left le_add_right add_succ succ_add
  add_zero zero_add lt_of_le_of_lt lt_of_lt_of_le le_of_lt le_trans zero_le lt_succ zero_lt_succ
  succ_lt_succ lt_irrefl lt_trans lt_trichotomy)
open scoped F1PA.Sets.World LTF.HUGE.Finite
attribute [local instance] World.pa
namespace ArrayRows.Model
variable {H : Periods} (M : Model H) {n m : Nat}
variable {a b i j k : M.arith.X} {f g h : NumArg (names H)}

theorem w_restrict (l : n ≤ M.extra+1) {u : M.N (n+2)}
    (h : Restricted (M.R (n+2)) (M.fullGraph n (by omega) f) (M.belowSet (n+2) i) u) :
    Restricted (M.R (n+4)) (M.raisedGraph (n+1) (by omega) f)
      (M.belowSet (n+4) i) (M.twice (n+2) u) := by
  have z := M.restriction_step l h
  rw [M.below_up] at z
  rw [← M.below_up (n+3)]
  exact ((M.includeOne _).restriction _ _ _).mp z

theorem w_restrict_two (l : n ≤ M.extra) {u : M.N (n+2)}
    (h : Restricted (M.R (n+2)) (M.fullGraph n (by omega) f) (M.belowSet (n+2) i) u) :
    Restricted (M.R (n+5)) (M.raisedGraph (n+2) (by omega) f)
      (M.belowSet (n+5) i) (M.tripleUp (n+2) u) := by
  have z := M.restriction_step (by omega : n ≤ M.extra+1) h
  rw [M.below_up] at z
  exact M.w_restrict (by omega) z

theorem w_old_domain (n : Nat) (i : M.arith.X) :
    F1PA.Sets.Sub (M.R (n+2)) (M.belowSet (n+2) i) (M.origin n) := by
  rw [← M.below_up (n+1),← M.below_up n]
  exact ((M.includeOne _).sub _ _).mp ((M.whole_frame n).trans _ (M.in_whole n (M.belowSet n i)))

theorem w_application (l : n ≤ M.extra) (s : M.Raises f g h)
    (p : M.J f (by omega : n+3 < M.extra+6) (M.belowSet (n+2) a) = M.belowSet (n+3) b) :
    ∃ u z, Restricted (M.R (n+5)) (M.raisedGraph (n+2) (by omega) g) (M.belowSet (n+5) a) u ∧
      Restricted (M.R (n+5)) (M.raisedGraph (n+2) (by omega) h) (M.belowSet (n+5) b) z ∧
      At (M.R (n+5)) (M.raisedGraph (n+2) (by omega) f) u z := by
  obtain ⟨u,q,t⟩ := M.graph_on_subset (by omega : n ≤ M.extra+1) s (M.w_old_domain n a)
  rw [p] at t
  exact ⟨_,_,M.w_restrict_two l q,M.w_restrict (by omega) t,M.w_on_old (by omega) f u⟩

end ArrayRows.Model

end
end YarnI3
