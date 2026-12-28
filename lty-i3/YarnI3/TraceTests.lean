import YarnI3.TraceAxiom

/-! The two PR tests of width k+1 and k+2 follow respectively from Tr₁(k+1) and Tr₁(k+2) in every ZF model. Extract the well-order externally using only these tests. -/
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

namespace Traces
open LTF.A.Model (Ops IsPA num S lt le pow mul add le_refl lt_succ_self zero_le
  zero_lt_succ lt_trans lt_of_lt_of_le lt_of_le_of_lt le_trans le_of_lt lt_irrefl
  le_of_not_lt not_lt_of_le succ_le_of_lt pow_le_pow_two pow_lt_pow_two two_pow_pos
  lt_succ lt_trichotomy num_lt add_succ add_zero zero_add succ_add)
open F1PA.Machine (size Valid Look Power Multiple First Query Valuation)
open F1PA.Machine.Ray (K height act vk vpow)
open scoped F1PA.Sets.World LTF.HUGE.Finite
attribute [local instance] World.pa
variable {M I : Type} [Ops M] [IsPA M] {Γ : Scope I X} {θ η V W w g f x y z h : X}
  {A : F1PA.Sets.Presentation r w M} {i j a b c d n m l : M}

open YarnI3.Bounded YarnI3.Bounded.KB YarnI3.Dyadic

theorem word_valid (A : World X) (k : Nat) (u : HoldsAt A k) :
    (wordOrder (k+1)).WellOrderedIn A.rel := by
  obtain ⟨_,_,_,T,h⟩ := interpret A.presentation (num k) u
  apply well_presented (fun x => ok_node (one x) (.num (k+1)) (.var 0))
    (fun x y => ok_less (two x y) (.var 0) (.var 1)) (linear A (num (k+1)))
  intro V dv sub nonempty smaller
  obtain ⟨D,f⟩ := cut_of_local A dv
  obtain ⟨u,hu⟩ := nonempty
  have bad : Bad A D u (num 0) := by
    refine ⟨(f _).mpr hu,fun v hv => ?_⟩
    obtain ⟨w,hw,h⟩ := smaller v ((f v).mp hv.1)
    exact ⟨w,⟨(f _).mpr hw,fun j t => (LTF.A.Model.not_lt_zero j t).elim⟩,h⟩
  exact T.no_continuing (local_live A D) (T.width k h)
    (continuing (fun x h => sub x ((f x).mp h)) bad)

theorem search_valid (A : World X) (k : Nat) (u : HoldsAt A (k+1)) :
    (searchOrder k).WellOrderedIn A.rel := by
  obtain ⟨_,_,_,T,h⟩ := interpret A.presentation (num (k+1)) u
  obtain ⟨t,h⟩ := (T.charts _).first_search k h
  obtain ⟨z,g⟩ := reverse_bounded h
  apply well_presented (ok_search k) (R:=fun x y => lt y x) (fun _ _ => Iff.rfl)
    _ (reverse_founded A _ g)
  exact ⟨fun _ _ => lt_irrefl _,fun x y _ _ => (lt_trichotomy y x).imp id (Or.imp Eq.symm id),
    fun _ _ _ _ _ _ a b => lt_trans b a⟩

structure Tests : Prop where
  search : ∀ k : Nat, (searchOrder k).sound
  words : ∀ k : Nat, (wordOrder (k+1)).sound

theorem Tests.periods (R : Tests) : Periods := by
  intro b
  have found : ∃ t : Nat, First 0 b (t+1) := by
    apply Classical.byContradiction
    intro bad
    have all (x : Nat) : (searchOrder b).member x := by
      apply (member ..).mpr
      apply (ok_search ..).mpr
      rintro ⟨t,_,v⟩
      exact bad ⟨t,first_sound v⟩
    exact no_infinite (R.search b).2 (fun i => ⟨i,all i⟩) fun i =>
      (before ..).mpr (show i < i+1 from Nat.lt_succ_self _)
  obtain ⟨t,q⟩ := found
  have a := F1PA.Machine.Ray.K_query (0 : Nat) q.1.1
  have d := a.unique q.value
  rw [k_zero] at d
  exact ⟨t+1,pa_le.mp q.1.1,lt_of_le_of_lt (.inr d) (pow_lt_pow_two (lt_succ_self t))⟩

theorem Tests.wf (R : Tests) (H : Periods) : WellFounded (yarn H).lt := by
  apply (yarn H).wf_iff_no_run.mpr
  intro p h
  obtain ⟨b,_,run⟩ := from_jumps h
  exact no_run_from (R.words (b 0)) (Nat.lt_succ_self _) run

theorem Tests.existence (R : Tests) : ∃ H : Periods, WellFounded (yarn H).lt :=
  ⟨R.periods,R.wf _⟩

end Traces

end
end YarnI3
