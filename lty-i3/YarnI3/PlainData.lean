import YarnI3.PlainParse

/-! Interpret the seven fixed axioms and the two full schemes. Parameters outside positions 0 and 1 are kept, including when the input matrix has bound variables. -/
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

namespace Plain
open F1PA.Reading
open LTF.HUGE.Standard (Valid TrueIn Proved)
open LTF.HUGE.Rows (TheoremAt plain)
open LTF.B.FromTape.Source (equal member negS impS allS)
open LTF.A.Model (num)
open scoped LTF.HUGE.Finite F1PA.Sets.World
attribute [local instance] World.pa

open LTF.B.ZFHelpers (span above replacement uniqueOutput)

private theorem bound {p : Fm} {i} (h : p.free i = true) : i < span p :=
  Nat.lt_of_not_le fun u => by rw [above u] at h; contradiction

theorem image (U : PureZF r) (s : Nat → X) (p : Fm) (a : X)
    (g : ∀ x, r x a → ∃ y, Holds r (setAt (setAt s 0 x) 1 y) p ∧
      ∀ z, Holds r (setAt (setAt s 0 x) 1 z) p → z = y) :
    ∃ b, ∀ y, r y b ↔ ∃ x, r x a ∧ Holds r (setAt (setAt s 0 x) 1 y) p := by
  have u := U.replacementFor p s
  simp only [replacement,uniqueOutput,Holds,holds_exF,holds_iffF,holds_andF] at u
  specialize u a
  have v := u (by
    intro x h
    obtain ⟨y,t,k⟩ := g x (by simpa [setAt] using h)
    refine ⟨y,?_,y,by simp [setAt],fun z f => ?_⟩
    · refine (holds_congr p ?_).mp t
      intro i hi
      have := bound hi
      simp [setAt,show i ≠ span p + 2 by omega]
    have l : z = y := by
      apply k
      refine (holds_congr p ?_).mp f
      intro i hi
      have := bound hi
      by_cases j : i = 1
      · simp [setAt,j]
      simp [setAt,j,show i ≠ span p + 2 by omega,show i ≠ span p + 4 by omega]
    simpa [setAt] using l)
  obtain ⟨b,h⟩ := v
  refine ⟨b,fun y => ?_⟩
  refine Iff.trans ?_ ((h y).trans ?_)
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

theorem basic (A : World X) : Interpretation.Basic A.rel := by
  refine ⟨fun _ _ => F1PA.Sets.ext A.U,F1PA.Sets.empty A.U A.w,F1PA.Sets.pair A.U,
    F1PA.Sets.union A.U,power_set A.U,⟨A.w,?_⟩,?_⟩
  · obtain ⟨o,z⟩ := F1PA.Sets.empty A.U A.w
    refine ⟨⟨o,A.W.zero A.U z,z⟩,fun x h => ?_⟩
    obtain ⟨y,q⟩ := F1PA.Sets.succ A.U x
    exact ⟨y,A.W.next A.U h q,q⟩
  intro x h
  obtain ⟨y,l⟩ := Classical.not_forall.mp h
  exact foundation A.U (Classical.not_not.mp l)

theorem data (A : World X) : (natural A).ZFData .seg := by
  refine ⟨(natural A).fixed_ok (basic A),?_,?_⟩
  · intro p _ _ s _ a
    change ∃ b, ∀ u, A.rel u b ↔ A.rel u a ∧ Holds A.rel (put s 0 u) (Plain.parse p)
    simp only [assignment]
    apply F1PA.Sets.cut A.U a (i:=N 0) (s:=s) (φ:=fun _ => N (Plain.parse p).code)
    exact fun x => ⟨_,rfl,Iff.rfl⟩
  intro p _ _ s _ a
  simp only [natural,assignment]
  exact image A.U s (Plain.parse p) a

end Plain

end
end YarnI3
