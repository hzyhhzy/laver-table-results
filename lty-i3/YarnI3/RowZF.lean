import YarnI3.RowMatrices

/-! Separation and replacement with free parameters in the exact PureZF syntax, without a standardness assumption on the natural numbers of the quotient. -/
namespace YarnI3
open F1PA.Labels F1PA.Labels.Board
open LTF.B LTF.B.Fm
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 9000
variable {X Y Z : Type} {B : Board X} {C : Board Y} {f : X → Y} {n : Nat}


namespace RowModel
open LTF.HUGE.Standard LTF.B.ZFHelpers
variable (M : RowModel B) (I : B.Inclusion C f)
include I

omit I in
private theorem bound {p : Fm} {i} (h : p.free i = true) : i < span p := by
  apply Classical.byContradiction
  intro hn
  rw [above (Nat.le_of_not_gt hn)] at h
  contradiction

theorem separationFor (p : Fm) : TrueIn M.mem (separation p) := by
  intro s
  simp only [separation,Holds,holds_exF,holds_iffF,holds_andF]
  intro a
  obtain ⟨b,h⟩ := M.split I s p a
  refine ⟨b,fun x => ?_⟩
  have e : Holds M.mem (setAt (setAt (setAt s (span p + 2) a) (span p + 2 + 1) b) 0 x) p ↔
      Holds M.mem (setAt s 0 x) p := by
    apply holds_congr
    intro i hi
    have := bound hi
    simp [setAt,show i ≠ span p + 2 + 1 by omega,show i ≠ span p + 2 by omega]
  rw [e]
  simpa [setAt] using h x

theorem replacementFor (p : Fm) : TrueIn M.mem (replacement p) := by
  intro s
  simp only [replacement,uniqueOutput,Holds,holds_exF,holds_iffF,holds_andF]
  intro a h
  have g : ∀ x, M.mem x a → ∃ y, M.valueAt s p true x y ∧
      ∀ z, M.valueAt s p true x z → z = y := by
    intro x m
    obtain ⟨y,k,t,e,v⟩ := h x (by simpa [setAt] using m)
    have l : t = y := by simpa [setAt] using e
    subst t
    refine ⟨y,?_,fun z w => ?_⟩
    · refine (holds_congr p ?_).mp k
      intro i hi
      have := bound hi
      simp [setAt,show i ≠ span p + 2 by omega]
    have q := v z
    have d : M.valueAt s p true x z → z = y := by
      intro u
      have r := q (by
        refine (holds_congr p ?_).mp u
        intro i hi
        have := bound hi
        by_cases j : i = 1
        · simp [setAt,j]
        simp [setAt,j,show i ≠ span p + 2 by omega,show i ≠ span p + 4 by omega])
      simpa [setAt] using r
    exact d w
  obtain ⟨b,k⟩ := M.collect I s p a g
  refine ⟨b,fun y => ?_⟩
  refine Iff.trans ?_ ((k y).trans ?_)
  · simp [setAt]
  apply exists_congr
  intro x
  apply and_congr
  · simp [setAt]
  refine holds_congr p ?_
  intro i hi
  have := bound hi
  by_cases j : i = 1
  · simp [setAt,j]
  simp [setAt,j,show i ≠ span p + 2 by omega,show i ≠ span p + 2 + 1 by omega]

theorem zf : PureZF M.mem :=
  ⟨checked_fixed (M.collapse.basic I (M.val M.o)),M.separationFor I,M.replacementFor I⟩

end RowModel

end
end YarnI3
