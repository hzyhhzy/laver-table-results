import YarnI3.WideShift

/-! The row table in the offset convention of the supplied segment project. -/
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

abbrev largeRow (n : Nat) (l : n ≤ M.extra) (i o : M.arith.X) :=
  M.raisedGraph (n+2) (by omega) (M.code i (S (add i o)))

theorem many_read (l : n ≤ M.extra) :
    ∃ t, Interval.Tabulates (M.numbers (n+5)) t (M.largeRow n l) := by
  obtain ⟨g,k,r⟩ := M.graph_family (by omega : n+2 ≤ M.extra+2)
  apply Interval.regroup (M.numbers (n+5)) (M.whole_frame (n+4)) _ k
  · exact fun i o => r (Interval.index i o)
  exact fun i => (M.whole_frame _).nat_mem (((M.world _).W _).mp (M.nat _ i))

theorem many_square (l : n ≤ M.extra) (i o : M.arith.X) (x y z u v : M.N (n+5))
    (d : M.R (n+5) x (M.bandV (n+4) (n+1)))
    (p : At (M.R (n+5)) (M.largeRow n l (add i (S o)) (LTF.A.Model.num 0)) x y)
    (q : At (M.R (n+5)) (M.largeRow n l i (S o)) x z)
    (a : At (M.R (n+5)) (M.largeRow n l i o) y u)
    (b : At (M.R (n+5)) (M.largeRow n l (add i (S o)) (LTF.A.Model.num 0)) z v) : u = v := by
  unfold largeRow at p q a b
  rw [add_zero] at p b
  have k := M.back_row (M.offset_gt i o)
  rw [add_succ] at p q b
  exact M.w_square (by omega : n+1 ≤ M.extra+1) k d p q a b

theorem many_application (l : n ≤ M.extra) (i t o : M.arith.X) (p : le t o) :
    ∃ u z, Restricted (M.R (n+5)) (M.largeRow n l i (S o)) (M.belowSet (n+5) (add i t)) u ∧
      Restricted (M.R (n+5)) (M.largeRow n l (S i) o) (M.belowSet (n+5) (S (add i t))) z ∧
      At (M.R (n+5)) (M.largeRow n l (LTF.A.Model.num 0) (add i (S o))) u z := by
  have b : lt i (add i (S o)) := by rw [add_succ]; exact M.offset_gt i o
  have s := M.inner_row (zero_le i) (succ_lt_succ b)
  have q := M.J_low (by omega : n+3 < M.extra+6) (zero_le _) (M.offset_bound i p)
  have h := M.w_application l s q
  unfold largeRow
  have e : add (S i) o = add i (S o) := (succ_add i o).trans (add_succ i o).symm
  rw [zero_add,e]
  exact h

theorem many_exit (l : n ≤ M.extra) (i : M.arith.X) (x : M.N (n+5)) :
    At (M.R (n+5)) (M.largeRow n l i (LTF.A.Model.num 0)) x (M.band (n+4) 0) ↔ x = M.κ (n+5) i := by
  unfold largeRow
  rw [add_zero]
  have e := M.w_exit (by omega : n+2 ≤ M.extra+2) (le_refl i)
  exact ⟨fun t => M.w_inj (by omega) _ t e,fun h => h.symm ▸ e⟩

end ArrayRows.Model

end
end YarnI3
