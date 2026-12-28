import YarnI3.NumericInterpretation

/-! Read the semantic side conditions of nonstandard Hilbert proof lines using only sets and natural numbers. -/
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

namespace Solution
variable [IsPA M] (h : Solution A D a b) (nat : ∀ i, r (A.bar i) D)
variable {e : M → InSet r D} {p q i j m l : M}
include h

theorem valid_iff (p : M) : (h.model nat).TrueAtAll p ↔
    ∀ f, Maps r f w D → At r a (A.bar p) f := by
  constructor
  · intro t f k
    obtain ⟨e,u⟩ := realizes_of_maps A k
    exact (h.at_code nat u p).mp (t e ⟨_,u⟩)
  rintro t e ⟨f,u⟩
  exact (h.at_code nat u p).mpr (t f u.1)

theorem independent_iff (p i : M) : (h.model nat).Independent p i ↔
    ∀ f, Maps r f w D → ∀ g, (Maps r g w D ∧ Agree r (A.bar i) f g) →
      (At r a (A.bar p) g ↔ At r a (A.bar p) f) := by
  constructor
  · intro t f k g v
    obtain ⟨e,u⟩ := realizes_of_maps A k
    obtain ⟨x,m⟩ := u.all_changes v
    rw [← h.at_code nat m,← h.at_code nat u]
    exact t e ⟨_,u⟩ x
  rintro t e ⟨f,u⟩ x
  obtain ⟨g,v,m⟩ := u.change i x
  rw [h.at_code nat m,h.at_code nat u]
  exact t f u.1 g ⟨v.1,v.2.1⟩

theorem subst_iff (p i j q : M) : (h.model nat).Subst p i j q ↔
    ∀ f, Maps r f w D → ∀ x, At r f (A.bar j) x →
      ∀ g, Reset r w D f (A.bar i) x g → (At r a (A.bar q) f ↔ At r a (A.bar p) g) := by
  constructor
  · intro t f k x v g l
    obtain ⟨e,u⟩ := realizes_of_maps A k
    have z := k.1.unique v (u.2 j)
    subst x
    rw [← h.at_code nat u,← h.at_code nat (u.changed (x:=e j) l)]
    exact t e ⟨_,u⟩
  rintro t e ⟨f,u⟩
  obtain ⟨g,v,m⟩ := u.change i (e j)
  rw [h.at_code nat m,h.at_code nat u]
  exact t f u.1 _ (u.2 j) g v

theorem names_iff (m i p : M) : (h.model nat).Names m i p ↔
    lt i (num 2) ∧ ∀ f, Maps r f w D → At r f (A.bar i) (A.bar m) → At r a (A.bar p) f := by
  refine and_congr Iff.rfl ?_
  constructor
  · intro t f k v
    obtain ⟨e,u⟩ := realizes_of_maps A k
    exact (h.at_code nat u p).mp (t e ⟨_,u⟩ (Subtype.ext (k.1.unique (u.2 i) v)))
  rintro t e ⟨f,u⟩ l
  have z : (e i).val = A.bar m := congrArg Subtype.val l
  exact (h.at_code nat u p).mpr (t _ u.1 (z ▸ u.2 i))

end Solution

end Numeric

end
end YarnI3
