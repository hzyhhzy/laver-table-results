import YarnI3.WordSpectrum

/-! The single assertion quantifying over all internal widths. Its trace condition establishes room at nonstandard indices too. -/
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

open F1PA.Machine.Ray (K_mono shift_K crit_app move Graph var con)
open LTF.A.Model (induction_on Definable dp_imp)

theorem floor_internal (z i : M) :
    lt (height (K z i)) z → le i (height (K z i)) := by
  let P := fun i => lt (height (K z i)) z → le i (height (K z i))
  have defP : Definable P :=
    dp_imp ((Graph.K z (var 0)).height.lt (con _)) ((var 0).le (Graph.K z (var 0)).height)
  apply induction_on i defP
  · exact fun _ => zero_le _
  intro k ih h
  have l := lt_of_le_of_lt (K_mono z (le_of_lt (lt_succ_self k))) h
  have p := move (vk z _) l
  rw [← crit_app (vk z _) (vk z _),shift_K z (le_refl _)] at p
  exact succ_le_of_lt (lt_of_le_of_lt (ih l) p)

theorem Chart.room {G : Surface r θ V} (C : Chart A G g)
    (l : C.letter i ≠ G.D.one) : le (S i) C.n :=
  let t := (C.letter_live _).mp l
  succ_le_of_lt (lt_of_le_of_lt (floor_internal C.n i t) t)

open Bounded Bounded.KB

theorem founded (A : World X) (k : A.NatIn) (u : AxiomAt A.rel k.val) :
    Founded A (Node (S k)) Less := by
  obtain ⟨_,_,_,T,h⟩ := interpret A.presentation k u
  intro V dv sub nonempty smaller
  obtain ⟨D,f⟩ := cut_of_local A dv
  obtain ⟨u,hu⟩ := nonempty
  have bad : Bad A D u (num 0) := by
    refine ⟨(f _).mpr hu,fun v hv => ?_⟩
    obtain ⟨w,hw,h⟩ := smaller v ((f v).mp hv.1)
    exact ⟨w,⟨(f _).mpr hw,fun j t => (LTF.A.Model.not_lt_zero j t).elim⟩,h⟩
  exact T.no_continuing (local_live A D) ((T.charts _).room h)
    (continuing (fun x h => sub x ((f x).mp h)) bad)

open LaverReflection (joinZ impS allZ natZ)

def All (A : World X) : Prop := ∀ k, NatSet A.rel k → AxiomAt A.rel k

def allZ₁ := allZ fun k => joinZ impS (natZ k) (AxiomAtZ k)

theorem view_all (A : World X) {i : T} {s : Nat → X} :
    View A.rel i s allZ₁ (All A) := by
  apply View.all
  intro k
  exact (view_NatSet Slot.top).imp (view_AxiomAt Slot.top)

theorem built_all {i : T} : Syntax.Built i allZ₁ := by
  apply Syntax.all
  exact Syntax.arrow ⟨_,view_NatSet Syntax.top⟩ ⟨_,view_AxiomAt Syntax.top⟩

def uniform : Sentence := ⟨allZ₁,built_all,@All,fun A _ => view_all A⟩

theorem all_iff (A : World X) : All A ↔ ∀ k : A.NatIn, AxiomAt A.rel k.val :=
  ⟨fun h k => h k.val (A.nat k),fun h k p => h ⟨k,(A.W _).mpr p⟩⟩

theorem All.standard {A : World X} (h : All A) (k : Nat) : HoldsAt A k :=
  (all_iff A).mp h (num k)

end Traces

end
end YarnI3
