import YarnI3.Subformulas

/-! Uniform definitions of equality and membership at the quotient, including arguments outside W. -/
namespace YarnI3
open F1PA.Labels F1PA.Labels.Board
open LTF.B LTF.B.Fm
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 9000
variable {X Y Z : Type} {B : Board X} {C : Board Y} {f : X → Y} {n : Nat}


namespace RowModel
open Rows
variable {M : RowModel B} {N : RowModel C}

def Rel₂ (M : RowModel B) (D : X → X → Prop) (x y : X) :=
  ∃ a b, M.Rel x a ∧ M.Rel y b ∧ D a b

theorem rel₂ (D : X → X → Prop) (x y : X) :
    M.Rel₂ D x y ↔ D (M.norm x).val (M.norm y).val := by
  simp only [Rel₂,rel]
  exact ⟨fun ⟨a,b,h,k,d⟩ => h ▸ k ▸ d, fun d => ⟨_,_,rfl,rfl,d⟩⟩

theorem rel_match (t : N.o = f M.o) : InLine B C f M.Rel N.Rel := by
  intro n a b c d h k
  cases h <;> cases k <;> unfold Rel W Bad <;> rw [t] <;> mirror_formula

theorem rel_pair (t : N.o = f M.o) {p : X → X → Prop} {q : Y → Y → Prop}
    (m : InLine B C f p q) : InLine B C f (M.Rel₂ p) (N.Rel₂ q) := by
  intro n a b c d h k
  unfold Rel₂
  apply Mirror.ex
  apply Mirror.ex
  exact .both (rel_match t (down (down h)) (.pos 1))
    (.both (rel_match t (down (down k)) (.pos 0)) (m (.pos 1) (.pos 0)))

theorem eq_match (t : N.o = f M.o) :
    InLine B C f (fun x y => M.val x = M.val y) (fun x y => N.val x = N.val y) := by
  have e : ∀ {X : Type} {B : Board X} (D : RowModel B),
      (fun x y => D.val x = D.val y) = D.Rel₂ B.Sim :=
    fun D => funext fun x => funext fun y => propext ((D.eq x y).trans (rel₂ ..).symm)
  rw [e M,e N]
  apply rel_pair t
  intro n a b c d h k
  cases h <;> cases k <;> unfold Sim Bisim Matches Board.rel <;> mirror_formula

theorem mem_match (t : N.o = f M.o) :
    InLine B C f (fun x y => M.mem (M.val x) (M.val y))
      (fun x y => N.mem (N.val x) (N.val y)) := by
  have e : ∀ {X : Type} {B : Board X} (D : RowModel B),
      (fun x y => D.mem (D.val x) (D.val y)) = D.Rel₂ B.Member :=
    fun D => funext fun x => funext fun y => propext ((D.member x y).trans (rel₂ ..).symm)
  rw [e M,e N]
  apply rel_pair t
  intro n a b c d h k
  cases h <;> cases k <;> unfold Member Sim Bisim Matches Board.rel <;> mirror_formula

end RowModel

end
end YarnI3
