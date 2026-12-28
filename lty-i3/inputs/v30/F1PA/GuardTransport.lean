import F1PA.BoundQueries
/-! The bound is stored before the matrix variable is introduced.
The outer existential determining the bound can use any equal name. -/
namespace F1PA.Reading.Transport
open LTF.A.Model F1PA.Reading.Matrix
open LTF.A.Model.Sequence (Prov tag)
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 6300
variable {M : Type} [Ops M] [IsPA M]
variable {a b c d e f g h i j k l m n p q r s t u v w x y z : M}
variable {D : Diagram M} {A : Agenda M} {T : Trials M} {H : A.Feasible T}

namespace Chart
variable {C : Chart D} (R : C.Arithmetic H)


def bind (a h y x : M) := Store.write (Store.write a (S h) y) h x

theorem prior (a h y : M) : Initial h a (Store.write a (S h) y) :=
  (Initial.refl h a).set _ _ (.inl (lt_succ_self _))

include C in
theorem set_equiv (e : D.same.r x y) (p a i : M) :
    D.test p (Store.write a i x) ↔ D.test p (Store.write a i y) := by
  apply D.stable
  intro j
  rw [C.entry]
  by_cases f : j = i
  · subst j
    rw [Store.top,Store.top]
    exact e
  rw [Store.keep _ _ _ _ f,Store.keep _ _ _ _ f]
  exact D.same.refl _

include C in
theorem bound_once (l : ∀ b, Initial h a b →
    (D.test f b ↔ D.same.r (Store.read b (S h)) y)) (p : M) :
    D.test (ZCode.ex (S h) (ZCode.conj f p)) a ↔ D.test p (Store.write a (S h) y) := by
  rw [C.ex]
  have k : ∀ x, D.test f (Store.write a (S h) x) ↔ D.same.r x y := by
    intro x
    rw [l _ (prior a h x),Store.top]
  constructor
  · rintro ⟨x,u⟩
    obtain ⟨v,t⟩ := (conj ..).mp u
    exact (C.set_equiv ((k _).mp v) ..).mp t
  exact fun t => ⟨_,(conj ..).mpr ⟨(k _).mpr (D.same.refl _),t⟩⟩

include R in
theorem guard (a h y x : M) :
    D.test (Tr.guardF h) (bind a h y x) ↔ C.numName x ∧ D.edge x y := by
  rw [Tr.guardF,conj,R.guard,C.mem,bind,Store.top,
    Store.keep _ _ _ _ (Ne.symm (apart (lt_succ_self _))),Store.top]

include R in
theorem universal (l : ∀ b, Initial h a b →
    (D.test f b ↔ D.same.r (Store.read b (S h)) y)) (g : M) :
    D.test (ZCode.ex (S h) (ZCode.conj f (ZCode.all h (ZCode.imp (Tr.guardF h) g)))) a ↔
    ∀ x, C.numName x → D.edge x y → D.test g (bind a h y x) := by
  rw [C.bound_once l,C.all]
  apply forall_congr'
  intro x
  change D.test _ (bind a h y x) ↔ _
  rw [imp,guard R]
  exact ⟨fun e i j => e ⟨i,j⟩,fun e k => e k.1 k.2⟩

include R in
theorem existential (l : ∀ b, Initial h a b →
    (D.test f b ↔ D.same.r (Store.read b (S h)) y)) (g : M) :
    D.test (ZCode.ex (S h) (ZCode.conj f (ZCode.ex h (ZCode.conj (Tr.guardF h) g)))) a ↔
    ∃ x, C.numName x ∧ D.edge x y ∧ D.test g (bind a h y x) := by
  rw [C.bound_once l,C.ex]
  apply exists_congr
  intro x
  change D.test _ (bind a h y x) ↔ _
  rw [conj,guard R,and_assoc]

theorem instantiate (r : C.Correct (S h) v g H) (k : C.Named h a) (nx : C.numName x) (y : M) :
    Persists H (fun w => ∀ s, C.Slot w h a s →
      (Holds v (pair (C.val w x) s) ↔ D.test g (bind a h y x))) := by
  apply (r.2 _ (C.named_push k nx (prior _ _ y))).map
  exact fun w t s u => t _ (C.slot_push u _ (prior a h y))

end Chart

end
end F1PA.Reading.Transport

