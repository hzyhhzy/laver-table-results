import YarnI3.ConcreteWidth

/-! The remaining obstruction is expressed entirely in terms of a set model of ZF with the width-one segment principle and one internally represented certificate stream. -/
namespace YarnI3
open YarnI3.Dyadic F1PA.Machine Scene LTF.HUGE.Finite Label
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 9000
variable {H : Periods} {P Q T : Domain H} {W : Scene H} {i j k : W.Ix}
  {n m a q : Nat} {C : Nat → Nat → Nat} {D : W.Route i j} {E : W.Route j k}

namespace ArrayRows
variable {G : Matrix H} {b : Bool} {U V : Col}

open Concrete SortOf
variable {u : Coordinated (names H)}

namespace Model
variable (M : Model H)

open LTF.A.Model (S le lt pair mul)

open F1PA.Sets
open LTF.A.Model (add pow lt_succ_self le_refl le_add_left le_add_right add_succ succ_add
  add_zero zero_add lt_of_le_of_lt lt_of_lt_of_le le_of_lt le_trans zero_le lt_succ)
open scoped F1PA.Sets.World
open Universal

theorem segment : HasSeg (M.world 5).rel (LTF.A.Model.num 1 : (M.world 5).NatIn).val := by
  have p : M.bar 5 (LTF.A.Model.num 1) = (LTF.A.Model.num 1 : (M.world 5).NatIn).val :=
    congrArg Subtype.val (M.toNat_num 5 1)
  rw [← p]
  exact M.width_one

theorem rank_embedding : I3 (M.R 5) := i3_of_segment M.width_one

def BadReal {X : Type} (A : World X) : Prop :=
  ∃ R, Inner.Represented A R ∧ Good R

abbrev SegOne {X : Type} (A : World X) :=
  HasSeg A.rel (LTF.A.Model.num 1 : A.NatIn).val

theorem segment_bad (ok : M.arith.u.Verified) : SegOne (M.world 5) ∧ BadReal (M.world 5) :=
  ⟨M.segment,_,M.records 5,M.valid_records 5 ok⟩

theorem countermodel (wf : WellFounded (yarn H).lt) (p : Rich H) :
    ∃ (X : Type) (A : World X), SegOne A ∧ BadReal A := by
  obtain ⟨M,ok⟩ := obtain_model wf p
  exact ⟨_,_,M.segment_bad ok⟩

def ExcludeReal := ∀ {X : Type} (A : World X), SegOne A → ¬ BadReal A

theorem exclude_of_extensions
    (d : ∀ {X : Type} (A : World X), SegOne A → Nonempty (Extension A)) :
    ExcludeReal := by
  rintro X A s ⟨R,p,g⟩
  obtain ⟨e⟩ := d A s
  exact Universal.impossible _ e.reader e.choice e.large (e.reals R p) (e.Ar.good g)

theorem strict_of_segment (wf : WellFounded (yarn H).lt) (S : Sound) (e : ExcludeReal) :
    PTO S < LTY H wf := by
  apply Classical.byContradiction
  intro no
  obtain ⟨X,A,s,g⟩ := countermodel wf (rich_of_not_lt wf S no)
  exact e A s g

theorem target_of_segment (wf : WellFounded (yarn H).lt)
    (e : ExcludeReal) : Target := by
  apply target_of_not_rich wf
  intro p
  obtain ⟨X,A,s,g⟩ := countermodel wf p
  exact e A s g

end Model

end ArrayRows

end
end YarnI3
