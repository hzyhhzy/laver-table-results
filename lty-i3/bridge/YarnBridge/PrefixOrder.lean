import YarnBridge.Collect
import YarnHu.YarnChoice.Restriction

/-! Only the restriction map of a projection matters for its generic and alignment. Restrictions in distinct bounded frames agree by uniqueness of the trimmed graph. -/
namespace YarnBridge
open F1PA.Sets
open LTF.HUGE.Standard (PureZF)
open LTF.B LTF.B.Fm
open LaverReflection (N T Z)
open LTF.CHOICE
open YarnI3 YarnI3.FiniteLift
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 10000
variable {X Y U : Type} {r : X → X → Prop} {s : Y → Y → Prop} {t : U → U → Prop}

open Lift
variable {P Q R : Poset r} {a b c : X} {B : Base r}

theorem poset_eq (h : P.base = Q.base) (g : P.graph = Q.graph) : P = Q := by
  cases P
  cases Q
  cases h
  cases g
  rfl

def Prefix (a : X) (π : Projection P.order Q.order) :=
  ∀ q : Q.Cond, Stock.Trim r a q.val (π.down q).val

namespace Prefix
variable {π ψ : Projection P.order Q.order} {σ : Projection Q.order R.order}
  {τ : Projection P.order R.order}

theorem one (B : Base r) (t : Prefix a π) (u : Prefix a ψ) (p : Q.Cond) :
    π.down p = ψ.down p := Subtype.ext ((t p).unique B.toSets (u p))

theorem agree (B : Base r) (t : Prefix a π) (u : Prefix a ψ) {f : P.Cond → Q.Cond}
    {p : Q.Cond} (h : Aligned π f p) : Aligned ψ f p := by
  intro q x k m
  rw [← one B t u] at m
  exact h q x k m

theorem same (B : Base r) (t : Prefix a π) (u : Prefix a ψ) (H : Q.Cond → Prop) :
    π.project H = ψ.project H := by
  funext p
  apply propext
  exact exists_congr fun q => and_congr Iff.rfl (by rw [one B t u q])

theorem comp (B : Base r) (t : Prefix a π) (u : Prefix b σ) (v : Prefix a τ)
    (m : Sub r a b) (p : R.Cond) : π.down (σ.down p) = τ.down p :=
  Subtype.ext (((u p).comp (t _) m).unique B.toSets (v p))

theorem nested (B : Base r) (t : Prefix a π) (u : Prefix b σ) (v : Prefix a τ)
    (m : Sub r a b) (H : R.Cond → Prop) :
    π.project (σ.project H) = τ.project H := by
  funext p
  apply propext
  constructor
  · rintro ⟨q,⟨z,h,k⟩,l⟩
    exact ⟨z,h,by rw [← comp B t u v m z]; exact P.order.trans (π.mono k) l⟩
  rintro ⟨z,h,k⟩
  exact ⟨σ.down z,⟨z,h,Q.order.refl _⟩,by rw [comp B t u v m]; exact k⟩

theorem stored (B : Base r) (t : Prefix a π) : ∃ f, Stored π f := by
  have d : Collapse.Formula r (Stock.Trim r a) :=
    fun {_} [_] {_ _} n m => Stock.trimFormula r (.param a) n m
  obtain ⟨g,_,h⟩ := B.toSets.pack d Q.base P.base
  refine ⟨g,fun p x => (h _ _).trans ?_⟩
  constructor
  · exact fun l => (t p).unique B.toSets l.2.2
  rintro rfl
  exact ⟨p.property,(π.down p).property,t p⟩

theorem context (B : Base r) (t : Prefix a π) {H : Q.Cond → Prop} (J : Q.Context H) :
    P.Context (π.project H) := by
  obtain ⟨_,e⟩ := stored B t
  exact ⟨B.rows,B.sep,groundProject J.gen B.sep e⟩

theorem triple (T : YarnChoice.Triple B P Q R π σ a b c) :
    Prefix a π ∧ Prefix b σ := by
  cases T with
  | segment F limits _ ab bc _ _ => exact ⟨F.trimBetween limits ab,F.trimBetween limits bc⟩
end Prefix

end
end YarnBridge
