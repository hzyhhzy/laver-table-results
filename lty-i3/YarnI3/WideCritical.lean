import YarnI3.WideStill
import YarnI3.WideList

/-! The entire lower critical sequence is definable by the inverse images of the first upper ordinal. Its initial segments are genuine internal orbits. -/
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

open LTF.A.Model (dt_mul dt_add dt_var dt_const dp_eq dt_pair)
theorem critical_listed (l : n ≤ M.extra+2) :
    Wide.Listed (M.numbers (n+3)) (M.κ (n+3)) := by
  intro I Γ x z a c
  obtain ⟨T,p,q⟩ := M.graph_family l
  let A := M.numbers (n+3)
  apply Local.change (P:=fun e => ∃ i, M.idx (x e) (S (x e)) = i ∧
    ∃ f, At (M.R (n+3)) T (A.bar i) f ∧ At (M.R (n+3)) f (z e) (M.band (n+2) 0))
  · apply Local.existsM A
    apply Local.both (Local.arith₃ A (P:=fun i j t => M.idx i (S j) = t)
      (dp_eq (dt_mul (dt_const _) (dt_pair (dt_var 0) (dt_add (dt_var 1) (dt_const _)))) (dt_var 2))
      a.wk a.wk (Var.top A.bar))
    apply Local.ex
    exact (Local.at_ (.const _) (Var.top A.bar).wk (Var.top _)).both
      (Local.at_ (Var.top _) c.wk.wk (.const _))
  intro e
  constructor
  · rintro ⟨_,rfl,f,d,u⟩
    have t := p.1.unique d (q _)
    subst f
    exact M.w_inj l _ u (M.w_exit l (le_refl _))
  intro h
  rw [h]
  exact ⟨_,rfl,_,q _,M.w_exit l (le_refl _)⟩

theorem w_crit_graph (l : n ≤ M.extra+2) :
    ∃ g, Fn (M.R (n+3)) g (M.world (n+3)).w ∧
      ∀ i, At (M.R (n+3)) g (M.bar (n+3) i) (M.κ (n+3) i) := by
  refine Wide.Listed.collect (A:=M.numbers (n+3)) (p:=M.κ (n+3))
    (fun x y => M.critical_listed l x y) (M.whole_frame (n+2)) ?_
  intro i
  rw [← M.critical_up (n+2)]
  exact M.in_whole _ _

theorem w_low_orbit (l : n ≤ M.extra+2) (i : M.arith.X) :
    RecGraph (M.R (n+3)) (fun u => M.κ (n+3) (LTF.A.Model.num 0) = u)
      (At (M.R (n+3)) (M.raisedGraph n l (M.code (LTF.A.Model.num 0) (S i))))
      (M.bar (n+3) (S i)) (M.band (n+2) 0) := by
  obtain ⟨_,g,t⟩ := M.w_crit_graph l
  refine RecGraph.next (M.pilot.pure _) ?_ (M.bar_succ _ i) (M.w_exit l (zero_le i))
  exact Wide.record (M.numbers (n+3)) (p:=M.κ (n+3)) g t i rfl
    (fun _ h => M.w_bump l (zero_le _) (succ_lt_succ h))

end ArrayRows.Model

end
end YarnI3
