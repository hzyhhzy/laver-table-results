import YarnI3.BasicFixed

/-! Uniform treatment of unary and binary standard matrices. Additional parameters are assigned by arbitrary set-valued environments. -/
namespace YarnI3
open F1PA.Labels F1PA.Labels.Board
open LTF.B LTF.B.Fm
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 9000
variable {X Y Z : Type} {B : Board X} {C : Board Y} {f : X → Y} {n : Nat}


namespace RowModel
open Rows
variable (M : RowModel B) (I : B.Inclusion C f)

def image : RowModel C := ⟨I.big,f M.o,(I.elem.well _).mp M.good⟩

def valueAt (s : Nat → M.Set) (p : Fm) (two : Bool) (x y : M.Set) :=
  Holds M.mem (if two then setAt (setAt s 0 x) 1 y else setAt s 0 x) p

include I

theorem matrix (s : Nat → M.Set) (p : Fm) (two : Bool) :
    ∃ Q : Y → Y → Prop, InLine B C f (M.collapse.pull (M.valueAt s p two)) Q := by
  have lift (i : Nat) : ∃ x : X, M.val x = s i := by
    obtain ⟨x,_,h⟩ := M.collapse.onto (s i)
    exact ⟨_,h⟩
  let r := fun i => (M.image I).val (f (lift i).choose)
  refine ⟨(M.image I).collapse.pull ((M.image I).valueAt r p two),?_⟩
  intro n a b c d h k
  unfold Collapse.pull valueAt
  apply formula (M := M) (N := M.image I) rfl
  intro i
  have q : Match (n := n) M (M.image I) f (fun _ => s i) (fun _ => r i) :=
    ⟨_,_,.lit (lift i).choose,fun _ => (lift i).choose_spec.symm,fun _ => rfl⟩
  cases two <;> by_cases u : i = 0 <;> by_cases v : i = 1 <;>
    simp only [Bool.false_eq_true,↓reduceIte,setAt,u,v,Nat.one_ne_zero,Nat.zero_ne_one] at q ⊢ <;>
    first | exact Match.by_label h | exact Match.by_label k | exact q

theorem split (s : Nat → M.Set) (p : Fm) (a : M.Set) :
    ∃ b, ∀ x, M.mem x b ↔ M.mem x a ∧ Holds M.mem (setAt s 0 x) p := by
  obtain ⟨_,e⟩ := M.matrix I s p false
  exact M.collapse.separate M.rich _ (line e I).2.1 a

theorem collect (s : Nat → M.Set) (p : Fm) (a : M.Set)
    (h : ∀ x, M.mem x a → ∃ y, M.valueAt s p true x y ∧ ∀ z, M.valueAt s p true x z → z = y) :
    ∃ b, ∀ y, M.mem y b ↔ ∃ x, M.mem x a ∧ M.valueAt s p true x y := by
  obtain ⟨_,e⟩ := M.matrix I s p true
  exact M.collapse.replace I _ (line e I).1 (line e I).2.2 a h

end RowModel

end
end YarnI3
