import YarnI3.WideOrbits

/-! A single interpreted ZF model realizes every first trace-chain sentence up to any prescribed finite bound. -/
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

theorem top_power (l : n ≤ M.extra+1) (p : m ≤ n) :
    ∃ y, Traces.RightPower (M.R (n+4)) (M.wθ (n+1)) (M.wV (n+1))
      (M.generator n l (LTF.A.Model.num 0)) (M.bar (n+4) (LTF.A.Model.num m)) y ∧
      ¬ IdTrace (M.R (n+4)) (M.wV (n+1)) y := by
  unfold generator
  rw [M.column_zero]
  apply Wide.nontrivial (A:=M.numbers (n+4)) (M.rank_pair (by omega))
    (M.w_trace (by omega) _) (M.wElem (by omega) (M.protected_top _))
    (M.top_allowed l) (M.band (n+3)) (M.first_top l) m
  · exact fun _ q => M.band_under (Nat.le_trans q p)
  exact fun _ q => M.w_on_band l _ (by omega)

theorem realizes_trace (l : n ≤ M.extra+1) (p : m ≤ n) :
    Traces.HoldsAt (M.world (n+4)) m := by
  obtain ⟨s,q,t⟩ := M.trace_chain l (M.generators_allowed l)
  have e : M.bar (n+4) (LTF.A.Model.num m) = (LTF.A.Model.num m : (M.world (n+4)).NatIn).val :=
    congrArg Subtype.val (M.toNat_num _ _)
  unfold Traces.HoldsAt
  rw [← e]
  obtain ⟨y,h,b⟩ := M.top_power l p
  exact ⟨_,_,_,_,_,s,(M.world _).W,M.wOmega _,M.rank_pair (by omega),q,
    _,_,_,M.bar_empty _,t _,h,b⟩

theorem trace_fragment (ns : List Nat) :
    ∃ k, ∀ m ∈ ns, m ≤ k := by
  induction ns with
  | nil => exact ⟨0,by simp⟩
  | cons n ns ih =>
    obtain ⟨k,h⟩ := ih
    refine ⟨max n k,?_⟩
    intro m p
    rcases List.mem_cons.mp p with rfl|q
    · exact Nat.le_max_left _ _
    exact Nat.le_trans (h m q) (Nat.le_max_right _ _)

end ArrayRows.Model

end
end YarnI3
