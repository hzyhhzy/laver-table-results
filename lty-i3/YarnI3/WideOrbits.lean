import YarnI3.WideFirst

/-! Every generator has a finite crossing in the model. The lower part of its itinerary may have externally nonstandard length. -/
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

theorem cross_upper (l : n ≤ M.extra+1) (f : NumArg (names H))
    {x : M.N (n+4)} {u : M.arith.X}
    (d : FirstDiagonal (M.R (n+4)) (M.wθ (n+1)) (M.wTrace (n+1) (by omega) f) x)
    (p : RecGraph (M.R (n+4)) (fun v => x = v)
      (At (M.R (n+4)) (M.raisedGraph (n+1) (by omega) f))
      (M.bar (n+4) u) (M.band (n+3) 0)) :
    Traces.FiniteCrossing (M.R (n+4)) (M.wθ (n+1)) (M.wV (n+1))
      (M.wTrace (n+1) (by omega) f) (M.raisedGraph (n+1) (by omega) f) := by
  have more (m : Nat) (h : m ≤ n+1) : ∃ i, RecGraph (M.R (n+4)) (fun v => x = v)
      (At (M.R (n+4)) (M.raisedGraph (n+1) (by omega) f))
      (M.bar (n+4) i) (M.band (n+3) m) := by
    induction m with
    | zero => exact ⟨_,p⟩
    | succ m ih =>
      obtain ⟨i,a⟩ := ih (by omega)
      exact ⟨_,a.next (M.pilot.pure _) (M.bar_succ _ i) (M.w_on_band l f (by omega))⟩
  obtain ⟨i,t⟩ := more (n+1) (Nat.le_refl _)
  refine .inr ⟨_,_,_,d,((M.world _).W _).mp (M.nat _ i),t,?_⟩
  rw [M.wθ_eq]
  exact irreflexive (M.pilot.pure _) _

theorem allowed_row (l : n ≤ M.extra+1) (f : NumArg (names H))
    (p : M.Protected f (by omega : n+3 < M.extra+6))
    (q : Traces.FiniteCrossing (M.R (n+4)) (M.wθ (n+1)) (M.wV (n+1))
      (M.wTrace (n+1) (by omega) f) (M.raisedGraph (n+1) (by omega) f)) :
    Traces.Allowed (M.R (n+4)) (M.wθ (n+1)) (M.wV (n+1))
      (M.wη (n+1)) (M.wTrace (n+1) (by omega) f) := by
  have e := M.rank_pair (by omega : n+1 ≤ M.extra+2)
  exact ⟨_,_,_,e.2.2.1,e.2.2.1.1.1 _ e.2.2.2.2.1,fun _ t => t,
    e.2.2.2.1,M.wElem (by omega) p,M.w_trace (by omega) f,q⟩

theorem top_allowed (l : n ≤ M.extra+1) :
    Traces.Allowed (M.R (n+4)) (M.wθ (n+1)) (M.wV (n+1))
      (M.wη (n+1)) (M.wTrace (n+1) (by omega) (rowZero _)) :=
  M.allowed_row l _ (M.protected_top _) (M.cross_upper l _ (M.first_top l)
    (RecGraph.start (M.pilot.pure _) (M.bar_empty _) rfl))

theorem generators_allowed (l : n ≤ M.extra+1) (i : M.arith.X) :
    Traces.Allowed (M.R (n+4)) (M.wθ (n+1)) (M.wV (n+1))
      (M.wη (n+1)) (M.generator n l i) := by
  unfold generator
  rcases LTF.A.Model.zero_or_succ i with rfl|⟨i,rfl⟩
  · rw [M.column_zero]; exact M.top_allowed l
  rw [M.column_succ]
  exact M.allowed_row l _ (M.protected_row (zero_lt_succ _) _)
    (M.cross_upper l _ (M.first_low l i) (M.w_low_orbit (by omega) i))

end ArrayRows.Model

end
end YarnI3
