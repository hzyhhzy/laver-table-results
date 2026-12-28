import F1PA.OldRankStep
/-! Only four Tarski–Vaught witness properties are needed.
All formulas in this file are standard, while their assignments
can be arbitrary elements of a membership model. -/
namespace F1PA.Sets.OldRank
open LTF.HUGE.Standard (PureZF)
open LTF.HUGE.Standard.Template
open LTF.B (Fm holds_iffF holds_exF holds_andF)
open LTF.B.Fm (Holds setAt)
open LaverReflection (T Z N)
noncomputable section
set_option maxRecDepth 6000
set_option maxHeartbeats 2400000
variable {X : Type} {r : X → X → Prop} {x y z a b c d e f g h k i j l m n o p s t u v w Y V : X}


def Elementary (r : X → X → Prop) (Y : X) :=
  (∃ x, r x Y) ∧ ∀ (p : Fm) (s : Nat → InSet r Y),
    Holds (Rel r Y) s p ↔ Holds r (fun i => (s i).val) p

def Bounds (r : X → X → Prop) (x a : X) :=
  Ordinal r a ∧ ∃ b, Level r a b ∧ Sub r x b

structure Witness (r : X → X → Prop) (Y : X) : Prop where
  zero : ∃ x, r x Y ∧ Empty r x
  successor : ∀ x, r x Y → ∃ y, r y Y ∧ Succ r x y
  level : ∀ i, r i Y → (∃ a, Level r i a) → ∃ a, r a Y ∧ Level r i a
  bounds : ∀ x, r x Y → (∃ a, Bounds r x a) → ∃ a, r a Y ∧ Bounds r x a

namespace Elementary
variable (E : Elementary r Y)
include E

theorem realize {P : X → Prop} (a : r x Y) {φ : Z}
    (v : ∀ y, View r (N 2) (setAt (fun _ => x) 0 y) φ (P y))
    (h : ∃ y, P y) : ∃ y, r y Y ∧ P y := by
  obtain ⟨y,k⟩ := h
  obtain ⟨p,c,t⟩ := v y
  let u : Nat → InSet r Y := fun _ => ⟨x,a⟩
  have e := E.2 (LTF.B.ZFHelpers.exF 0 p) u
  rw [holds_exF,holds_exF] at e
  obtain ⟨z,g⟩ := e.mpr ⟨y,t.mpr k⟩
  have j := (E.2 p _).mp g
  have l : (fun i => (setAt u 0 z i).val) = setAt (fun _ => x) 0 z.val := by
    funext i
    by_cases b : i = 0 <;> simp [setAt,b,u]
  rw [l] at j
  exact ⟨z.val,z.property,((v z.val).atForm c).mp j⟩

theorem witness (U : PureZF r) : Witness r Y := by
  refine ⟨?_,?_,?_,?_⟩
  · obtain ⟨x,h⟩ := E.1
    exact E.realize h (φ:=LaverReflection.emptyZ (N 0))
      (fun _ => view_Empty ⟨by decide,rfl⟩) (empty U x)
  · intro x h
    exact E.realize h (φ:=LaverReflection.succZ (N 1) (N 0))
      (fun _ => view_Succ ⟨by decide,rfl⟩ ⟨by decide,rfl⟩) (succ U x)
  · intro i h
    exact E.realize h (φ:=LaverReflection.level (N 1) (N 0))
      (fun _ => view_Level ⟨by decide,rfl⟩ ⟨by decide,rfl⟩)
  intro x h
  apply E.realize h (φ:=LaverReflection.joinZ LaverReflection.andS
    (LaverReflection.ordinal (N 0)) (LaverReflection.exZ fun b =>
      LaverReflection.joinZ LaverReflection.andS (LaverReflection.level (N 0) b)
        (LaverReflection.subSet (N 1) b)))
  intro a
  have ax : Slot (N 2) (setAt (fun _ => x) 0 a) (N 0) a := ⟨by decide,rfl⟩
  have xx : Slot (N 2) (setAt (fun _ => x) 0 a) (N 1) x := ⟨by decide,rfl⟩
  apply View.both (view_Ordinal ax)
  apply View.ex
  intro b
  exact (view_Level ax.wk Slot.top).both (view_Sub xx.wk Slot.top)

end Elementary
end
end F1PA.Sets.OldRank
