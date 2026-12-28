import YarnI3.CarrySyntax

/-! Relativizing a standard formula to a set, with index zero reserved for the set parameter. Restrictions of semantic maps remain elementary on the two set structures. -/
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

namespace SemanticMap

def boundTo : Fm → Fm
  | .eq i j => .eq (i+1) (j+1)
  | .mem i j => .mem (i+1) (j+1)
  | .neg p => .neg (boundTo p)
  | .imp p q => .imp (boundTo p) (boundTo q)
  | .all i p => .all (i+1) (.imp (.mem (i+1) 0) (boundTo p))

def inside {b : X} (a : Nat → InSet r b) : Nat → X
  | 0 => b
  | i+1 => (a i).val

theorem set_inside {b : X} (a : Nat → InSet r b) (i : Nat) (x : InSet r b) :
    inside (setAt a i x) = setAt (inside a) (i+1) x.val := by
  funext j
  cases j with
  | zero => simp [inside,setAt]
  | succ j => by_cases h : i = j <;> simp [inside,setAt,h,Ne.symm]

theorem bound_holds {b : X} (p : Fm) (a : Nat → InSet r b) :
    Holds (Rel r b) a p ↔ Holds r (inside a) (boundTo p) := by
  induction p generalizing a with
  | eq i j => exact Subtype.ext_iff
  | mem => exact Iff.rfl
  | neg p ih => exact not_congr (ih a)
  | imp p q h g => exact imp_congr (h a) (g a)
  | all i p ih =>
    change (∀ x, Holds (Rel r b) (setAt a i x) p) ↔
      ∀ x, r (setAt (inside a) (i+1) x (i+1)) (setAt (inside a) (i+1) x 0) →
        Holds r (setAt (inside a) (i+1) x) (boundTo p)
    have k (x : X) :
        r (setAt (inside a) (i+1) x (i+1)) (setAt (inside a) (i+1) x 0) ↔ r x b := by
      simp [setAt,inside]
    simp only [k]
    constructor
    · intro h x l
      have t := (ih _).mp (h ⟨x,l⟩)
      rw [set_inside] at t
      exact t
    intro h x
    apply (ih _).mpr
    rw [set_inside]
    exact h _ x.property

variable (D : SemanticMap r s)

def onSet (b : X) : SemanticMap (Rel r b) (Rel s (D.fn b)) where
  fn x := ⟨D.fn x.val,(D.mem _ _).mp x.property⟩
  preserves p a := by
    rw [bound_holds,D.preserves,bound_holds]
    have h : (fun i => D.fn (inside a i)) =
        inside (fun j => (⟨D.fn (a j).val,(D.mem _ _).mp (a j).property⟩ : InSet s (D.fn b))) := by
      funext i
      cases i <;> rfl
    rw [h]

theorem reflect_elementary {b : X} (m : ∃ y, r y b) (p : OldRank.Elementary s (D.fn b)) :
    OldRank.Elementary r b := by
  refine ⟨m,?_⟩
  intro q a
  exact ((D.onSet b).preserves q a).trans ((p.2 q _).trans
    (D.preserves q (fun i => (a i).val)).symm)

end SemanticMap

end
end YarnI3
