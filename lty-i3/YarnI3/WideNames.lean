import YarnI3.WideList

/-! The two-index trace array and its special top-headed column are internally definable on every arithmetic index. -/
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

open LTF.A.Model (dt_mul dt_var dt_const dp_eq dt_pair)

theorem trace_formula (l : n ≤ M.extra+2) {I : Type} {Γ : Scope I (M.N (n+3))}
    {x y : I → M.arith.X} {z : I → M.N (n+3)}
    (a : Var Γ (fun e => M.bar (n+3) (x e))) (b : Var Γ (fun e => M.bar (n+3) (y e)))
    (c : Var Γ z) :
    Local (M.R (n+3)) Γ (fun e => z e = M.wTrace n l (M.code (x e) (y e))) := by
  obtain ⟨T,p,q⟩ := M.graph_family l
  let A := M.numbers (n+3)
  apply Local.change (P:=fun e => ∃ i, M.idx (x e) (y e) = i ∧
    ∃ f, At (M.R (n+3)) T (A.bar i) f ∧ MemTrace (M.R (n+3)) (M.wV n) f (z e))
  · apply Local.existsM A
    apply Local.both (Local.arith₃ A (P:=fun i j t => M.idx i j = t)
      (dp_eq (dt_mul (dt_const _) (dt_pair (dt_var 0) (dt_var 1))) (dt_var 2))
      a.wk b.wk (Var.top A.bar))
    apply Local.ex
    exact (Local.at_ (.const _) (Var.top A.bar).wk (Var.top _)).both
      (Local.memTrace (.const _) (Var.top _) c.wk.wk)
  intro e
  constructor
  · rintro ⟨_,rfl,f,d,u⟩
    have t := p.1.unique d (q _)
    subst f
    exact u.unique A.U (M.w_trace l _)
  intro h
  exact ⟨_,rfl,_,q _,h.symm ▸ M.w_trace l _⟩

theorem trace_row_listed (l : n ≤ M.extra+2) (j : M.arith.X) :
    Wide.Listed (M.numbers (n+3)) (fun i => M.wTrace n l (M.code i j)) := by
  intro I Γ a b x y
  exact M.trace_formula l (y:=fun _ => j) x (.const _) y

open scoped Classical in
def column (i : M.arith.X) : NumArg (names H) :=
  if i = LTF.A.Model.num 0 then rowZero _ else M.code (LTF.A.Model.num 0) i

theorem column_zero : M.column (LTF.A.Model.num 0) = rowZero _ := by simp [column]

theorem column_ne (e : i ≠ LTF.A.Model.num 0) : M.column i = M.code (LTF.A.Model.num 0) i := by simp [column,e]

theorem column_succ (i : M.arith.X) : M.column (S i) = M.code (LTF.A.Model.num 0) (S i) :=
  M.column_ne (fun h => lt_irrefl _ (h ▸ zero_lt_succ i : lt (LTF.A.Model.num 0 : M.arith.X) (LTF.A.Model.num 0)))

theorem column_listed (l : n ≤ M.extra+2) :
    Wide.Listed (M.numbers (n+3)) (fun i => M.wTrace n l (M.column i)) := by
  intro I Γ a b x y
  have z := Local.eqM (M.numbers (n+3)) x (a₂:=fun _ => LTF.A.Model.num 0) (.const _)
  apply Local.change ((z.both (Local.eq y (.const (M.wTrace n l (rowZero _))))).either
    (z.neg.both (M.trace_formula l (x:=fun _ => LTF.A.Model.num 0) (.const _) x y)))
  intro e
  by_cases d : a e = LTF.A.Model.num 0
  · simp [d,M.column_zero]
  simp [d,M.column_ne d]

end ArrayRows.Model

end
end YarnI3
