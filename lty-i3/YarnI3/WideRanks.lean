import YarnI3.WideTop

/-! Adjacent elementary inclusions at every requested finite height. -/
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
open LTF.A.Model (S le lt num add lt_succ_self le_refl le_add_left le_add_right add_succ succ_add
  add_zero zero_add lt_of_le_of_lt lt_of_lt_of_le le_of_lt le_trans zero_le lt_succ zero_lt_succ
  succ_lt_succ lt_irrefl lt_trans lt_trichotomy)
open scoped F1PA.Sets.World LTF.HUGE.Finite
attribute [local instance] World.pa
namespace ArrayRows.Model
variable {H : Periods} (M : Model H) {n m : Nat}
variable {a b i j k : M.arith.X} {f g h : NumArg (names H)}

theorem pair_at (l : n ≤ M.extra+2) :
    Traces.Ranks (M.R (n+2)) (M.liftTo (n+1) (M.Λ n)) (M.origin n)
      (M.Λ (n+1)) (M.pilot.whole (n+1)) := by
  induction n with
  | zero => exact M.first_pair
  | succ n ih =>
    have z := ((M.mover (rowZero _) (by omega : n+3 < M.extra+6)).ranks _ _ _ _).mp (ih (by omega))
    change Traces.Ranks _ (M.J _ _ (M.liftTo _ (M.Λ n))) (M.J _ _ (M.liftTo _ (M.pilot.whole n)))
      (M.J _ _ (M.Λ (n+1))) (M.J _ _ (M.pilot.whole (n+1))) at z
    rw [M.J_up,M.J_up,M.high_move,M.high_move,M.J_whole,M.J_whole] at z
    exact z

abbrev wθ (n : Nat) := M.twice (n+1) (M.Λ n)
abbrev wV (n : Nat) := M.twice (n+1) (M.pilot.whole n)
abbrev wη (n : Nat) := M.liftTo (n+2) (M.Λ (n+1))
abbrev wW (n : Nat) := M.liftTo (n+2) (M.pilot.whole (n+1))

theorem rank_pair (l : n ≤ M.extra+2) :
    Traces.Ranks (M.R (n+3)) (M.wθ n) (M.wV n) (M.wη n) (M.wW n) :=
  ((M.includeOne (n+2)).ranks _ _ _ _).mp (M.pair_at l)

theorem omega_up (n : Nat) :
    M.liftTo n (M.world n).w = (M.world (n+1)).w :=
  F1PA.Sets.ext (M.pilot.pure _) fun x =>
    (((M.includeOne n).omegaSet _).mp (M.world n).W x).trans ((M.world (n+1)).W x).symm

theorem omega_under (n : Nat) : M.R (n+1) (M.world (n+1)).w (M.Λ n) := by
  apply (M.high_level n).ord_height (M.pilot.pure _) (M.high_limit _).1
    (F1PA.Labels.Arena.Interpretation.Full.omega_ord (M.pilot.pure _) (M.world _).W)
  rw [← M.omega_up]
  exact M.in_whole _ _

theorem wOmega (n : Nat) : M.R (n+3) (M.world (n+3)).w (M.wθ n) := by
  rw [← M.omega_up (n+2),← M.omega_up (n+1)]
  exact ((M.includeOne _).mem _ _).mp (((M.includeOne _).mem _ _).mp (M.omega_under n))

theorem wSub (l : n ≤ M.extra+2) : F1PA.Sets.Sub (M.R (n+3)) (M.wV n) (M.wW n) :=
  let a := M.rank_pair l
  a.2.2.2.1.below (M.pilot.pure _) a.2.2.1.1 a.2.2.2.2.1 a.2.1

theorem wMaps (l : n ≤ M.extra+2) (f : NumArg (names H)) :
    Maps (M.R (n+3)) (M.raisedGraph n l f) (M.wV n) (M.wW n) :=
  ((M.includeOne _).maps _ _ _).mp (M.full l f).maps

theorem wElem (l : n ≤ M.extra+2) (p : M.Protected f (by omega : n+2 < M.extra+6)) :
    Elem (M.R (n+3)) (M.raisedGraph n l f) (M.wV n) (M.wW n) :=
  ((M.includeOne _).elementary _ _ _).mp ((M.full l f).elementary _ p)

end ArrayRows.Model

end
end YarnI3
