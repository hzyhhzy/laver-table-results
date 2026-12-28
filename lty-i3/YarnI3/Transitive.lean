import YarnI3.Between

/-! The induced inclusion is transitive and its entire image is an element of the next set model. -/
namespace YarnI3
open F1PA.Labels F1PA.Labels.Board
open LTF.B LTF.B.Fm
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 9000
variable {X Y Z : Type} {B : Board X} {C : Board Y} {f : X → Y} {n : Nat}

namespace RowModel
open Rows
variable (M : RowModel B) (N : RowModel C)

theorem represent (x : M.Set) : ∃ a, B.W a ∧ M.val a = x := M.collapse.onto x
theorem same {a b : X} (p : B.W a) (q : B.W b) :
    M.val a = M.val b ↔ B.Sim a b := M.collapse.eq p q
theorem in_set {a b : X} (p : B.W a) (q : B.W b) :
    M.mem (M.val a) (M.val b) ↔ B.Member a b := M.collapse.mem p q

variable (I : B.Inclusion C f)
abbrev inc := M.send N I.elem

theorem old_elements {a : M.Set} {v : N.Set} (k : N.mem v (M.inc N I a)) :
    ∃ x, M.mem x a ∧ M.inc N I x = v := by
  obtain ⟨b,p,rfl⟩ := M.represent a
  obtain ⟨w,q,rfl⟩ := N.represent v
  have h := M.sent I.elem N p
  unfold inc at k
  rw [h,N.in_set q ((I.elem.well _).mp p)] at k
  obtain ⟨u,d,g,s⟩ := I.representative p k
  refine ⟨M.val u,(M.in_set g p).mpr ⟨u,d,M.rich.refl _⟩,?_⟩
  exact (M.sent I.elem N g).trans ((N.same q ((I.elem.well _).mp g)).mpr s).symm

theorem exists_image : ∃ t, ∀ v, N.mem v t ↔ ∃ a, M.inc N I a = v := by
  obtain ⟨b,p,c⟩ := I.universe_set
  refine ⟨N.val b,fun v => ?_⟩
  obtain ⟨w,q,rfl⟩ := N.represent v
  rw [N.in_set q p,c]
  constructor
  · rintro ⟨a,g,s⟩
    exact ⟨M.val a,(M.sent I.elem N g).trans ((N.same q ((I.elem.well _).mp g)).mpr s).symm⟩
  rintro ⟨x,e⟩
  obtain ⟨a,g,rfl⟩ := M.represent x
  exact ⟨a,g,(N.same q ((I.elem.well _).mp g)).mp (e.symm.trans (M.sent I.elem N g))⟩

def whole := (M.exists_image N I).choose

theorem range (v : N.Set) : N.mem v (M.whole N I) ↔ ∃ a, M.inc N I a = v :=
  (M.exists_image N I).choose_spec v

theorem transitive {v w : N.Set} (h : N.mem v w) (k : N.mem w (M.whole N I)) :
    N.mem v (M.whole N I) := by
  obtain ⟨x,rfl⟩ := (M.range N I w).mp k
  obtain ⟨y,_,e⟩ := M.old_elements N I h
  exact (M.range N I _).mpr ⟨y,e⟩

end RowModel

end
end YarnI3
