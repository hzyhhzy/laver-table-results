import YarnI3.Relativize
import YarnI3.WideRanks
import YarnI3.NumericChallenge

/-! A rank inside the bottom world is both elementary and closed under functions with small domain. The shift moves this rank to the whole bottom world and fixes every element of the rank. -/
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

abbrev lastShift (i : M.arith.X) :=
  M.mover (M.code i (S i)) (by omega : 0+1 < M.extra+6)

theorem bottom_elem (i : M.arith.X) : OldRank.Elementary (M.R 0) (M.belowSet 0 i) := by
  apply (M.lastShift i).reflect_elementary
  · exact ⟨_,(M.low_frame 0 i).zero_mem (M.bar_empty _)⟩
  change OldRank.Elementary _ (M.J _ _ (M.belowSet 0 i))
  rw [M.J_last (le_refl _)]
  exact M.whole_elem 0

def bottomInclusion (i : M.arith.X) : SemanticMap (Rel (M.R 0) (M.belowSet 0 i)) (M.R 0) :=
  ⟨Subtype.val,(M.bottom_elem i).2⟩

theorem bottom_omega (i : M.arith.X) : M.R 0 (M.world 0).w (M.belowSet 0 i) := by
  apply ((M.lastShift i).mem _ _).mpr
  have h := ((M.lastShift i).omegaSet _).mp (M.world 0).W
  have e : (M.lastShift i).fn (M.world 0).w = (M.world 1).w :=
    F1PA.Sets.ext (M.pilot.pure _) fun x => (h x).trans ((M.world 1).W x).symm
  rw [e]
  change M.R 1 _ (M.J _ _ (M.belowSet 0 i))
  rw [M.J_last (le_refl _),← M.omega_up]
  exact M.in_whole _ _

theorem bottom_closed (i : M.arith.X) : Numeric.Closed (M.R 0) (M.belowSet 0 i) := by
  intro x f xd h
  let E := M.lastShift i
  let D := M.belowSet 0 i
  have still {z : M.N 0} (m : M.R 0 z D) : E.fn z = M.liftTo 0 z :=
    M.J_still _ (lt_succ_self i) m
  have move : E.fn D = M.pilot.whole 0 := M.J_last (le_refl _)
  have t := (E.maps _ _ _).mp h
  have m : Maps (M.R 1) (E.fn f) (M.liftTo 0 x) (M.liftTo 0 D) := by
    rw [← still xd]
    refine ⟨t.1,?_⟩
    intro j y g
    have jl := t.1.dom g
    rw [still xd] at jl
    have jw := (M.whole_frame 0).trans _ (M.in_whole _ x) _ jl
    obtain ⟨a,rfl⟩ := (M.pilot.image 0 j).mp jw
    have ax : M.R 0 a x := ((M.includeOne 0).mem _ _).mpr jl
    obtain ⟨z,q⟩ := h.1.get ax
    have zb := h.2 _ _ q
    have u := (E.atPair _ _ _).mp q
    rw [still ((M.low_frame 0 i).trans _ xd _ ax),still zb] at u
    rwa [← t.1.unique u g,← show M.R 0 z D ↔ M.R 1 (M.liftTo 0 z) (M.liftTo 0 D)
      from (M.includeOne 0).mem _ _]
  apply (E.mem f D).mpr
  rw [move]
  exact (M.whole_frame 0).maps_mem (M.in_whole 0 x) (M.in_whole 0 D) m

def bottom (i : M.arith.X) : World (InSet (M.R 0) (M.belowSet 0 i)) :=
  ⟨_,⟨_,M.bottom_omega i⟩,
    Numeric.rank_pure (M.world 0).presentation (M.low_frame 0 i) (M.bottom_omega i)
      (M.bottom_closed i),
    Numeric.lower_omega (M.low_frame 0 i) (M.world 0).W (M.bottom_omega i)⟩

end ArrayRows.Model

end
end YarnI3
