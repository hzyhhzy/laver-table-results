import YarnI3.SumValidity
import YarnI3.SentenceProof

/-! Both universal closures prove the same single primitive recursive well-order assertion. The width is universally quantified in the object language. -/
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

open LTF.HUGE.Rows (TheoremAt plain)
open LTF.A.Model (S)
open YarnI3.Universal YarnI3.Dyadic
open scoped LTF.HUGE.Finite F1PA.Sets.World
attribute [local instance] World.pa
open LTF.A.Model (num num_lt lt_irrefl succ_ne_zero)
open Bounded.KB.Series

namespace Traces
theorem fixed_iff (k : Nat) (D : YarnI3.Presentation) :
    AtWidth k D ↔ (sentence k).Proves D :=
  (width_iff k D).trans ((sentence k).code_iff D).symm

theorem in_uniform (D : YarnI3.Presentation) (h : Proves D) : uniform.Proves D := by
  obtain ⟨k,p⟩ := (one_width D).mp h
  exact (uniform.code_iff D).mpr fun A t => (width_iff ..).mp p A (All.standard t k)

theorem uniform_reliable (R : uniform.Reliable) : Reliable :=
  fun D h => R D (in_uniform D h)

theorem proves_whole : uniform.Proves whole :=
  (uniform.code_iff whole).mpr fun A h => uniform_trace A h

end Traces

namespace SegmentTheory
open LaverReflection (joinZ impS allZ natZ notZ emptyZ)
def All (A : World X) : Prop :=
  ∀ k, NatSet A.rel k → ¬ F1PA.Sets.Empty A.rel k → HasSeg A.rel k

def allZ₁ := allZ fun k =>
  joinZ impS (natZ k) (joinZ impS (notZ (emptyZ k)) (F1PA.extra .seg k))

theorem view_all (A : World X) {i : T} {s : Nat → X} :
    View A.rel i s allZ₁ (All A) := by
  apply View.all
  intro k
  exact (view_NatSet Slot.top).imp ((view_Empty Slot.top).neg.imp (view_HasSeg Slot.top))

theorem built_all {i : T} : Syntax.Built i allZ₁ := by
  apply Syntax.all
  exact Syntax.arrow ⟨_,view_NatSet Syntax.top⟩
    (Syntax.arrow (Syntax.neg ⟨_,view_Empty Syntax.top⟩) ⟨_,view_HasSeg Syntax.top⟩)

def uniform : Sentence := ⟨allZ₁,built_all,@All,fun A _ => view_all A⟩

theorem All.succ {A : World X} (h : All A) (i : A.NatIn) : HasSeg A.rel (S i).val :=
  h _ (A.nat _) fun z => succ_ne_zero i (A.presentation.inj (z.unique A.U A.presentation.zero))

theorem All.standard {A : World X} (h : All A) (k : Nat) : HoldsAt A (k+1) := by
  unfold HoldsAt
  rw [LTF.A.Model.numeral]
  exact h.succ _

theorem fixed_iff (k : Nat) (D : YarnI3.Presentation) :
    AtWidth k D ↔ (sentence k).Proves D :=
  (width_iff k D).trans ((sentence k).code_iff D).symm

theorem in_uniform (D : YarnI3.Presentation) (h : Proves D) : uniform.Proves D := by
  obtain ⟨k,p⟩ := (one_width D).mp h
  exact (uniform.code_iff D).mpr fun A t => (width_iff ..).mp p A (All.standard t k)

theorem uniform_reliable (R : uniform.Reliable) : Reliable :=
  fun D h => R D (in_uniform D h)

theorem proves_whole : uniform.Proves whole :=
  (uniform.code_iff whole).mpr fun A h => uniform_segment A (All.succ h)

end SegmentTheory

end
end YarnI3
