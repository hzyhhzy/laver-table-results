import YarnI3.NumericEnv

/-! One truth equation on natural formula codes. A malformed outer constructor has no true case. Both arguments are positive. -/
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

namespace Numeric
open LTF.A.Model (Ops IsPA num add S mul lt le pair pow le_refl le_trans zero_le lt_succ_self)
open LTF.B.FromTape.Source (equal member impS negS allS)
open F1PA.Reading (Interpretation put here away)
variable {M I : Type} [Ops M] {w v k u b f g x y z l D V j a q : X} {Γ : Scope I X}
  {A : F1PA.Sets.Presentation r w M}

def Step (A : F1PA.Sets.Presentation r w M) (D : X) (P N : M → X → Prop) (h : M) (f : X) :=
  (∃ i j, h = equal i j ∧ ∃ x, At r f (A.bar i) x ∧ At r f (A.bar j) x) ∨
  (∃ i j, h = member i j ∧ ∃ x y, At r f (A.bar i) x ∧ At r f (A.bar j) y ∧ r x y) ∨
  (∃ p, h = negS p ∧ N p f) ∨
  (∃ p q, h = impS p q ∧ (N p f ∨ P q f)) ∨
  (∃ i p, h = allS i p ∧ ∀ g, (Maps r g w D ∧ Agree r (A.bar i) f g) → P p g)

variable {P N Q L : M → X → Prop} {h : M}

theorem step_mono (p : ∀ a b, P a b → Q a b) (n : ∀ a b, N a b → L a b) :
    Step A D P N h f → Step A D Q L h f := by
  rintro (a|a|⟨k,e,t⟩|⟨i,j,e,t⟩|⟨i,k,e,t⟩)
  · exact .inl a
  · exact .inr (.inl a)
  · exact .inr (.inr (.inl ⟨k,e,n _ _ t⟩))
  · exact .inr (.inr (.inr (.inl ⟨i,j,e,t.imp (n _ _) (p _ _)⟩)))
  · exact .inr (.inr (.inr (.inr ⟨i,k,e,fun g a => p _ _ (t g a)⟩)))

variable [IsPA M]

theorem step_below (p : ∀ a, lt a h → ∀ b, Maps r b w D → (P a b ↔ Q a b))
    (n : ∀ a, lt a h → ∀ b, Maps r b w D → (N a b ↔ L a b))
    (m : Maps r f w D) : Step A D P N h f ↔ Step A D Q L h f := by
  unfold Step
  refine or_congr Iff.rfl (or_congr Iff.rfl (or_congr ?_ (or_congr ?_ ?_)))
  · apply exists_congr; intro a; apply and_congr_right; rintro rfl
    exact n a (F1PA.ZF.smallFirst 2 a []) f m
  · apply exists_congr; intro a; apply exists_congr; intro b; apply and_congr_right; rintro rfl
    exact or_congr (n a (F1PA.ZF.smallFirst 3 a [b]) f m) (p b (F1PA.ZF.smallSecond 3 a b) f m)
  · apply exists_congr; intro i; apply exists_congr; intro a; apply and_congr_right; rintro rfl
    apply forall_congr'; intro b; apply imp_congr_right; intro u
    exact p a (F1PA.ZF.smallSecond 4 i a) b u.1

variable {i j k : M}

local macro "reduce_step" : tactic =>
  `(tactic| simp [Step,equal,member,impS,allS,negS,LTF.H.pack,F1PA.Internal.pair_eq,
    LTF.A.Model.num_inj,and_assoc])

theorem step_eq : Step A D P N (equal i j) f ↔
    ∃ x, At r f (A.bar i) x ∧ At r f (A.bar j) x := by reduce_step
theorem step_mem : Step A D P N (member i j) f ↔
    ∃ x y, At r f (A.bar i) x ∧ At r f (A.bar j) y ∧ r x y := by reduce_step
theorem step_neg : Step A D P N (negS h) f ↔ N h f := by reduce_step
theorem step_imp : Step A D P N (impS h k) f ↔ N h f ∨ P k f := by reduce_step
theorem step_all : Step A D P N (allS i h) f ↔
    ∀ g, (Maps r g w D ∧ Agree r (A.bar i) f g) → P h g := by reduce_step

end Numeric

end
end YarnI3
