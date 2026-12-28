import YarnI3.WideRanks

/-! Trace slices of adjacent graphs, and images of the traces under a raising row. -/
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

def localTrace (n : Nat) (l : n ≤ M.extra+2) (f : NumArg (names H)) :=
  (trace_exists (M.pilot.pure _) (M.origin n) (M.fullGraph n l f)).choose

theorem local_trace (l : n ≤ M.extra+2) (f : NumArg (names H)) :
    MemTrace (M.R (n+2)) (M.origin n) (M.fullGraph n l f) (M.localTrace n l f) :=
  (trace_exists (M.pilot.pure _) _ _).choose_spec

abbrev wTrace (n : Nat) (l : n ≤ M.extra+2) (f : NumArg (names H)) :=
  M.liftTo (n+2) (M.localTrace n l f)

theorem w_trace (l : n ≤ M.extra+2) (f : NumArg (names H)) :
    MemTrace (M.R (n+3)) (M.wV n) (M.raisedGraph n l f) (M.wTrace n l f) :=
  ((M.includeOne _).memTrace _ _ _).mp (M.local_trace l f)

theorem J_origin (l : n+3 < M.extra+6) (f : NumArg (names H)) :
    M.J f l (M.origin n) = M.origin (n+1) := by
  unfold origin
  rw [M.J_up,M.J_whole]

theorem J_trace (l : n ≤ M.extra+1) (p : M.Raises f g h) :
    M.J f (by omega : n+3 < M.extra+6) (M.localTrace n (by omega) g) =
      M.localTrace (n+1) (by omega) h := by
  let F := M.mover f (by omega : n+3 < M.extra+6)
  have v := (F.memTrace _ _ _).mp (M.local_trace (by omega : n ≤ M.extra+2) g)
  change MemTrace _ (M.J _ _ (M.origin n)) (M.J _ _ (M.fullGraph n _ g)) _ at v
  rw [M.J_origin,M.graph_application l p] at v
  exact v.unique (M.pilot.pure _) (M.local_trace _ _)


theorem w_on_old (l : n ≤ M.extra+1) (f : NumArg (names H)) (x : M.N (n+1)) :
    At (M.R (n+4)) (M.raisedGraph (n+1) (by omega) f)
      (M.liftTo (n+3) (M.twice (n+1) x))
      (M.twice (n+2) (M.J f (by omega : n+2 < M.extra+6) x)) :=
  M.up_atPair _ ((M.full (by omega : n+1 ≤ M.extra+2) f).hit x)

theorem w_on_origin (l : n ≤ M.extra+1) (f : NumArg (names H)) :
    At (M.R (n+4)) (M.raisedGraph (n+1) (by omega) f)
      (M.liftTo (n+3) (M.wV n)) (M.wV (n+1)) := by
  have e := M.w_on_old l f (M.pilot.whole n)
  rw [M.J_whole] at e
  exact e

end ArrayRows.Model

end
end YarnI3
