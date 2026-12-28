import YarnI3.Transitive

/-! An elementary inclusion of adjacent cuts reflects arbitrary subsets of old sets. -/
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

variable (I : B.Inclusion C f)
theorem pullback {x : M.Set} {y : N.Set}
    (h : ∀ z, N.mem z y → N.mem z (M.inc N I x)) :
    ∃ a, M.inc N I a = y := by
  obtain ⟨u,g,rfl⟩ := M.represent x
  obtain ⟨v,p,rfl⟩ := N.represent y
  have e : C.Subset v (f u) := by
    apply (N.collapse.sub N.rich p ((I.elem.well _).mp g)).mp
    intro z k
    have b := h z k
    unfold inc at b
    rw [M.sent I.elem N g] at b
    exact b
  obtain ⟨a,m,s⟩ := I.subset_old g e
  exact ⟨M.val a,(M.sent I.elem N m).trans ((N.same p ((I.elem.well _).mp m)).mpr s).symm⟩

theorem inc_mem (x y : M.Set) :
    M.mem x y ↔ N.mem (M.inc N I x) (M.inc N I y) := M.sends_mem I.elem N _ _

theorem inc_inj {x y : M.Set} (h : M.inc N I x = M.inc N I y) : x = y :=
  faithful I.elem h

end RowModel

end
end YarnI3
