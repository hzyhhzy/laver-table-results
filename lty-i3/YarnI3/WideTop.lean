import YarnI3.WideSyntax

/-! The top row acts as inclusion on the bottom rank. All later top maps fix an internal frame. -/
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

theorem top_bottom (x : M.N 0) :
    M.J (rowZero _) (by omega : 0+1 < M.extra+6) x = M.liftTo 0 x := by
  obtain ⟨a,w,rfl⟩ := (M.pilot.row 0).represent x
  rw [M.J_at _ _ w,M.ascend _ w]
  exact congrArg _ (Subtype.ext (M.pilot.fixed _ a.property))

theorem protected_top (l : n+2 < M.extra+6) : M.Protected (rowZero _) l := by
  induction n with
  | zero =>
    refine ⟨M.pilot.whole 0,M.whole_frame 0,?_⟩
    intro x e
    obtain ⟨y,rfl⟩ := M.from_old e
    rw [M.J_up,M.top_bottom]
  | succ n ih =>
    obtain ⟨A,p,q⟩ := ih (by omega)
    refine ⟨M.liftTo _ A,(M.includeOne _).frame (M.pilot.pure _) p,?_⟩
    intro x e
    obtain ⟨y,t,rfl⟩ := M.under_old e
    rw [M.J_up,q _ t]

theorem limit_inside (n : Nat) {x : M.N (n+1)} (p : M.R (n+1) x (M.Λ n)) :
    ∃ d, M.R (n+1) x d ∧ M.R (n+1) d (M.Λ n) ∧ Limit (M.R (n+1)) d := by
  obtain ⟨x,rfl⟩ := M.from_old ((M.high_level n).contains (M.pilot.pure _) (M.high_limit n).1.1 _ p)
  obtain ⟨d,u,k⟩ := ((M.includeOne n).largerLimit x).mpr ⟨_,p,M.high_limit n⟩
  have h := ((M.includeOne n).limit _).mp k
  exact ⟨_,((M.includeOne n).mem _ _).mp u,
    (M.high_level n).ord_height (M.pilot.pure _) (M.high_limit _).1 h.1 (M.in_whole _ _),h⟩

theorem first_pair :
    Traces.Ranks (M.R 2) (M.liftTo 1 (M.Λ 0)) (M.origin 0) (M.Λ 1) (M.pilot.whole 1) := by
  let I := M.includeOne 1
  have p := M.full (by omega : 0 ≤ M.extra+2) (rowZero _)
  refine ⟨(I.limit _).mp (M.high_limit 0),(I.level _ _).mp (M.high_level 0),M.high_limit 1,
    M.high_level 1,M.upper_gap 0,?_,_,p.elementary _ (M.protected_top (by omega)),?_⟩
  · intro a h
    obtain ⟨x,t,rfl⟩ := M.under_old h
    obtain ⟨d,u,v,w⟩ := M.limit_inside 0 t
    exact ⟨_,(I.mem _ _).mp u,(I.mem _ _).mp v,(I.limit _).mp w⟩
  intro x h
  obtain ⟨y,rfl⟩ := (M.origin_iff _ _).mp h
  have t := p.hit y
  unfold carried at t
  rw [M.top_bottom] at t
  exact t

end ArrayRows.Model

end
end YarnI3
