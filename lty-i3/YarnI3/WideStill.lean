import YarnI3.WideActions

/-! Fixed initial ranks and injectivity of the actual graph sets, including the top row. -/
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

theorem top_fixed (l : n+2 < M.extra+6) {x : M.N (n+1)} (p : M.R (n+1) x (M.bandV n 0)) :
    M.J (rowZero _) l x = M.liftTo (n+1) x := by
  induction n with
  | zero =>
    obtain ⟨a,rfl⟩ := M.from_old (n:=0) p
    rw [M.J_up,M.top_bottom]
  | succ n ih =>
    rw [← M.bandV_up (Nat.zero_le n)] at p
    obtain ⟨a,t,rfl⟩ := M.under_old p
    rw [M.J_up,ih (by omega) t]

theorem w_fix_top (l : n ≤ M.extra+1) {x : M.N (n+4)} (p : M.R (n+4) x (M.bandV (n+3) 0)) :
    At (M.R (n+4)) (M.raisedGraph (n+1) (by omega) (rowZero _)) x x := by
  rw [← M.bandV_up (Nat.zero_le (n+2)),← M.bandV_up (Nat.zero_le (n+1)),
    ← M.bandV_up (Nat.zero_le n)] at p
  obtain ⟨_,q,rfl⟩ := M.under_old p
  obtain ⟨_,r,rfl⟩ := M.under_old q
  obtain ⟨a,t,rfl⟩ := M.under_old r
  have h := M.w_on_old l (rowZero _) a
  rw [M.top_fixed _ t] at h
  exact h

theorem w_fix_low (l : n ≤ M.extra+2) (p : lt a b) {x : M.N (n+3)}
    (h : M.R (n+3) x (M.belowSet (n+3) a)) :
    At (M.R (n+3)) (M.raisedGraph n l (M.code a b)) x x := by
  rw [← M.below_up (n+2),← M.below_up (n+1),← M.below_up n] at h
  obtain ⟨_,q,rfl⟩ := M.under_old h
  obtain ⟨_,r,rfl⟩ := M.under_old q
  obtain ⟨z,t,rfl⟩ := M.under_old r
  have h := M.up_atPair _ ((M.full l (M.code a b)).hit z)
  unfold carried at h
  rw [M.J_still _ p t] at h
  exact h

theorem w_inj (l : n ≤ M.extra+2) (f : NumArg (names H)) {x y z : M.N (n+3)}
    (p : At (M.R (n+3)) (M.raisedGraph n l f) x z)
    (q : At (M.R (n+3)) (M.raisedGraph n l f) y z) : x = y := by
  have g := (M.wMaps l f).1
  obtain ⟨u,d,rfl⟩ := M.under_old (n:=n+2) (g.dom p)
  obtain ⟨v,e,rfl⟩ := M.under_old (n:=n+2) (g.dom q)
  obtain ⟨a,rfl⟩ := (M.origin_iff n _).mp d
  obtain ⟨b,rfl⟩ := (M.origin_iff n _).mp e
  have t := (g.unique (M.up_atPair _ ((M.full l f).hit a)) p).trans
    (g.unique q (M.up_atPair _ ((M.full l f).hit b)))
  have w := (M.includeOne (n+2)).injective t
  have e := (M.mover f (by omega : n+1 < M.extra+6)).injective ((M.includeOne (n+1)).injective w)
  rw [e]

end ArrayRows.Model

end
end YarnI3
