import YarnI3.WideTraces

/-! Application on rows induces the prescribed trace composition. The slice is small enough to be an argument of the acting graph. -/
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

theorem trace_small (l : n ≤ M.extra+2) (f : NumArg (names H)) :
    M.R (n+2) (M.localTrace n l f) (M.pilot.whole (n+1)) := by
  have p := M.pair_at l
  obtain ⟨_,mem,_,closed⟩ := p.2.2.2.1.space (M.pilot.pure _) p.2.2.1 p.2.2.2.2.1 p.2.1
  exact closed _ (fun _ h => mem _ ((M.local_trace l f).clean _ h))

theorem w_on_trace (l : n ≤ M.extra+1) (p : M.Raises f g h) :
    At (M.R (n+4)) (M.raisedGraph (n+1) (by omega) f)
      (M.liftTo (n+3) (M.wTrace n (by omega) g)) (M.wTrace (n+1) (by omega) h) := by
  have a := (M.full (by omega : n+1 ≤ M.extra+2) f).graph (by omega)
  have b := a.hit _ (M.trace_small (by omega) g)
  rw [M.J_trace l p] at b
  exact M.up_atPair _ b

theorem w_slice (l : n ≤ M.extra+1) (g : NumArg (names H)) :
    TraceSlice (M.R (n+4)) (M.liftTo (n+3) (M.wV n)) (M.wTrace (n+1) (by omega) g)
      (M.liftTo (n+3) (M.wTrace n (by omega) g)) := by
  let I := M.includeOne (n+3)
  have q := M.w_trace (by omega : n+1 ≤ M.extra+2) g
  have d := (I.sub _ _).mp (M.wSub (by omega : n ≤ M.extra+2))
  have r := (I.restriction _ _ _).mp
    ((M.full (by omega : n ≤ M.extra+2) g).nested (M.full (by omega) g))
  have t := (I.memTrace _ _ _).mp (M.w_trace (by omega : n ≤ M.extra+2) g)
  obtain ⟨x,s⟩ := slice_exists (M.pilot.pure (n+4)) (M.liftTo (n+3) (M.wV n))
    (M.wTrace (n+1) (by omega) g)
  have e := (q.slice d s r (M.wMaps _ g).1).unique (M.pilot.pure _) t
  rw [e] at s
  exact s

theorem w_compose (l : n ≤ M.extra+1) (p : M.Raises f g h)
    (a : M.Protected f (by omega : n+3 < M.extra+6)) :
    Compose (M.R (n+4)) (M.wθ (n+1)) (M.wV (n+1)) (M.wTrace (n+1) (by omega) f)
      (M.wTrace (n+1) (by omega) g) (M.wTrace (n+1) (by omega) h) := by
  let I := M.includeOne (n+3)
  have k := M.rank_pair (by omega : n ≤ M.extra+2)
  have z := M.rank_pair (by omega : n+1 ≤ M.extra+2)
  exact (M.numbers (n+4)).wide_image z.1 z.2.1 (M.wElem (by omega) a)
    (z.2.2.2.1.transitive z.2.2.1.1.1) (M.wSub (by omega)) (M.w_trace (by omega) f)
    ((I.mem _ _).mp k.2.2.2.2.1) ((I.level _ _).mp k.2.1) (M.w_on_origin l f)
    (fun _ h => h) (M.w_slice l g) (M.w_on_trace l p) (M.w_trace (by omega) h).clean
    (F1PA.Sets.Match.refl _ _)

end ArrayRows.Model

end
end YarnI3
