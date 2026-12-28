import YarnI3.SegmentWidths

/-! Every fixed segment width has an ordinal strictly below the first yarn, uniformly over all its well-order assertions. -/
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
namespace SegmentTheory
variable {H : Periods} (k : Nat)

def sentence : Sentence where
  text := instanceZ (k+1)
  built := built (k+1)
  test := fun A => HoldsAt A (k+1)
  meaning A _ := view_instance A (k+1)

theorem within (H : Periods) : (sentence k).Within H := by
  refine ⟨k,?_⟩
  intro J e
  refine ⟨k+5,?_⟩
  change HoldsAt (J.world (k+5)) (k+1)
  have z : J.bar (k+5) (LTF.A.Model.num (k+1)) =
      (LTF.A.Model.num (k+1) : (J.world (k+5)).NatIn).val := congrArg Subtype.val (J.toNat_num _ _)
  unfold HoldsAt
  rw [← z]
  exact J.many_segments (by omega : k ≤ J.extra) (Nat.succ_pos k) (Nat.le_refl _)

theorem uniform_cut (wf : WellFounded (yarn H).lt) (R : Reliable) :
    ∃ a : (yarn H).Point, ∀ D, ∀ p : AtWidth k D,
      D.order (R D p.proves) ≤ ((yarn H).order wf).cut a := by
  obtain ⟨a,t⟩ := (sentence k).common wf (within k H)
  exact ⟨a,fun D p => t D ((width_iff ..).mp p)⟩

theorem fragment_lt (wf : WellFounded (yarn H).lt) (R : Reliable) :
    WO.typeOf (fragment R k) < LTY H wf :=
  (sentence k).strict wf (within k H) (reliable_by_width.mp R k) (fun D => (width_iff k D).mp)

theorem strict_width (R : Reliable) : WO.typeOf (fragment R k) < PTOseg R := by
  obtain ⟨H,h⟩ := reliable_iff.mp R
  rw [← LTY_eq_PTOseg h R]
  exact fragment_lt k h R

theorem later_width (R : Reliable) : ∃ j, k < j ∧ fragment R k < fragment R j := by
  have l := strict_width k R
  rw [union_ordinal R] at l
  obtain ⟨j,a⟩ := WO.lt_sup_iff.mp (WO.type_lt.mp l)
  exact ⟨j,Nat.lt_of_not_ge (fun p => WO.lt_iff.mp a (fragment_mono R p)),a⟩

end SegmentTheory

end
end YarnI3
