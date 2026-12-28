import YarnI3.SerialRanks
import YarnI3.NumericCritical

/-! Every internal critical level has the same omega, satisfies ZF and reads the given nonstandard proof tapes. This uses the whole critical map and does not assume countability. -/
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

namespace FiniteLift
open scoped F1PA.Sets.World
open LTF.A.Model (num S le lt add lt_succ_self le_refl)
open ArrayRows.Model
variable {A : World X}
attribute [local instance] World.pa
attribute [local instance] World.pa

namespace Witness
variable (C : Witness A)

open Numeric

theorem outer : Frame A.rel C.v := ⟨A.U,C.l,C.data.2.1,C.data.2.2.2.1⟩

theorem frame (i : A.NatIn) : Frame A.rel (C.V i) := ⟨A.U,_,C.lim i,C.level i⟩

theorem next_member (i : A.NatIn) : A.rel (C.V i) (C.V (S i)) :=
  (C.level _).member A.U (C.lim _).1 (C.up i) (C.level _)

theorem closed (i : A.NatIn) : Closed A.rel (C.V i) :=
  closed_of_map A.presentation ⟨C.outer,C.outer,C.elem i⟩ (C.frame i) (C.frame _)
    (C.next_member i) (C.fixed i) (C.next_level i)

def incl (i : A.NatIn) : SemanticMap (Rel A.rel (C.V i)) (Rel A.rel (C.V (S i))) where
  fn x := ⟨x.val,(C.frame (S i)).trans _ (C.next_member i) _ x.property⟩
  preserves p s := C.data.adjacent_holds A.presentation (i:=i) (C.point _) (C.point _)
    (C.level _) (C.level _) s p

theorem omega_mem (i : A.NatIn) : A.rel A.w (C.V i) := by
  have v := (C.frame (S i)).omega_mem (C.next_member i) (C.frame i) A.W
  let x : InSet A.rel (C.V i) := ⟨_,(C.frame i).zero_mem A.zero_ok⟩
  have h : (∃ a, Ind (Rel A.rel (C.V i)) a) ↔ ∃ a, Ind (Rel A.rel (C.V (S i))) a := by
    apply (C.incl i).by_template (φ:=LaverReflection.exZ LaverReflection.inductiveSet)
      (i:=N 0) (a:=fun _ => x)
    · exact View.ex fun y => view_Ind Slot.top
    exact View.ex fun y => view_Ind Slot.top
  obtain ⟨a,k⟩ := h.mpr ⟨⟨A.w,v⟩,((C.frame _).ind _).mpr (omega_ind A.U A.W)⟩
  exact (C.frame i).sub a.property (fun _ m => (A.W _).mp m _ (((C.frame i).ind a).mp k))

theorem pure (i : A.NatIn) : PureZF (Rel A.rel (C.V i)) :=
  rank_pure A.presentation (C.frame i) (C.omega_mem i) (C.closed i)

theorem no_i3 (i : A.NatIn) (bad : BadReal A) (ac : ChoiceIn (Rel A.rel (C.V i))) :
    ¬ I3 (Rel A.rel (C.V i)) := by
  obtain ⟨R,rep,h⟩ := bad
  obtain ⟨c,_,m,p⟩ := Challenge.from_real rep h
  exact rank_no_i3 A.presentation (C.frame i) (C.omega_mem i) (C.closed i) c m p ac

end Witness

end FiniteLift

end
end YarnI3
