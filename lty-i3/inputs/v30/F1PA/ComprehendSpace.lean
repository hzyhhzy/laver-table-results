import F1PA.FromObservations
/-! §§15–17. Ambient labels and cut parameters can be disjoint sorts
in X. A block Z is the sort of admissible parameter tuples for ONE
fixed outer formula, not a truth predicate with a variable code. -/
namespace F1PA.Labels
open F1PA.Reading
open LTF.A.Model
open Board
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 6500
variable {X Y Z M I J : Type} {n : Nat}
namespace Cut

structure Space (X : Type) where
  child : X → X → Prop
  read : X → X → X → Prop
  below : X → X → Prop
  closed : ∀ x y c, child y x → below x c → below y c
  h : X → X

structure Block (A : Space X) (Z : Type) where
  good : X → Z → Prop
  test : X → Z → X → X → Prop
  move : Z → Z

abbrev Slots (I : Type) (X : Type) := (I → X) → Prop
inductive Up (Γ : Slots I X) : Slots (I × X) X where
  | here : Up Γ (fun t => t.2)
  | prev {x : I → X} (v : Γ x) : Up Γ (fun t => x t.1)

/-- Ambient formulas, with the single parameter block unbound.
No function for the shift occurs in their language. -/
inductive Local {A : Space X} (E : Block A Z) : {I : Type} →
    Slots I X → (I → Z → Prop) → Prop where
  | eq {I : Type} {Γ : Slots I X} {a b : I → X} : Γ a → Γ b → Local E Γ (fun i _ => a i = b i)
  | mem {I : Type} {Γ : Slots I X} {a b : I → X} : Γ a → Γ b → Local E Γ (fun i _ => A.child (a i) (b i))
  | low {I : Type} {Γ : Slots I X} {a b : I → X} : Γ a → Γ b → Local E Γ (fun i _ => A.below (a i) (b i))
  | tri {I : Type} {Γ : Slots I X} {a b c : I → X} : Γ a → Γ b → Γ c → Local E Γ (fun i _ => A.read (a i) (b i) (c i))
  | valid {I : Type} {Γ : Slots I X} {a : I → X} : Γ a → Local E Γ (fun i p => E.good (a i) p)
  | extra {I : Type} {Γ : Slots I X} {c a b : I → X} : Γ c → Γ a → Γ b → Local E Γ (fun i p => E.test (c i) p (a i) (b i))
  | neg {I : Type} {Γ : Slots I X} {P : I → Z → Prop} : Local E Γ P → Local E Γ (fun i p => ¬ P i p)
  | both {I : Type} {Γ : Slots I X} {P Q : I → Z → Prop} : Local E Γ P → Local E Γ Q → Local E Γ (fun i p => P i p ∧ Q i p)
  | either {I : Type} {Γ : Slots I X} {P Q : I → Z → Prop} : Local E Γ P → Local E Γ Q → Local E Γ (fun i p => P i p ∨ Q i p)
  | arr {I : Type} {Γ : Slots I X} {P Q : I → Z → Prop} : Local E Γ P → Local E Γ Q → Local E Γ (fun i p => P i p → Q i p)
  | iff {I : Type} {Γ : Slots I X} {P Q : I → Z → Prop} : Local E Γ P → Local E Γ Q → Local E Γ (fun i p => P i p ↔ Q i p)
  | ex {I : Type} {Γ : Slots I X} {P : I → X → Z → Prop} :
      Local E (Up Γ) (fun t p => P t.1 t.2 p) → Local E Γ (fun i p => ∃ x, P i x p)
  | all {I : Type} {Γ : Slots I X} {P : I → X → Z → Prop} :
      Local E (Up Γ) (fun t p => P t.1 t.2 p) → Local E Γ (fun i p => ∀ x, P i x p)

variable {A : Space X} {E : Block A Z} {Γ : Slots I X}
theorem Local.change {P Q : I → Z → Prop} (h : Local E Γ P) (k : ∀ i p, P i p ↔ Q i p) :
    Local E Γ Q := (show P = Q from funext fun i => funext fun p => propext (k i p)) ▸ h

/-- The indices may be nonstandard elements of M. The
cut sequence and the shift need agree only on the specified prefix. -/
structure Chain (A : Space X) (M : Type) [Ops M] where
  y : M → X
  last : M
  next : ∀ i, lt i last → A.h (y i) = y (S i)
  grow : ∀ i, lt i last → ∀ x, A.below x (y i) → A.below x (y (S i))
  fix : ∀ x, A.below x (y (num 0)) → A.h x = x

inductive Two : Slots (X × X) X where
  | fst : Two Prod.fst
  | snd : Two Prod.snd

inductive One : Slots X X where
  | self : One id
  | lit (x : X) : One (fun _ => x)

inductive Pair : Slots (X × X) X where
  | fst : Pair Prod.fst
  | snd : Pair Prod.snd
  | lit (x : X) : Pair (fun _ => x)

structure Laws [Ops M] (K : Chain A M) (E : Block A Z) : Prop where
  shift : ∀ {I : Type} {Γ : Slots I X} {P : I → Z → Prop}, Local E Γ P →
    ∀ i j, (∀ x, Γ x → A.h (x i) = x j) → ∀ p, P i p ↔ P j (E.move p)
  shiftBlock : ∀ {P : X × X → Z → Prop}, Local E Two P → ∀ a b,
    (∀ p, P (a,b) p) → ∀ p, P (A.h a,A.h b) p
  definable : ∀ {P : X × X → Z → Prop}, Local E Two P →
    Definable (fun i => ∀ p, P (K.y i,K.y (S i)) p)
  fixed : ∀ p, E.good (K.y (num 0)) p → E.move p = p
  unary : ∀ {P : X → Z → Prop}, Local E One P → ∀ p, ∃ t, A.below t (K.y (S (num 0))) ∧
    ∀ x, A.child x t ↔ A.below x (K.y (num 0)) ∧ P x p
  binary : ∀ {P : X × X → Z → Prop}, Local E Pair P → ∀ p s,
    A.below s (K.y (num 0)) → ∃ t, A.below t (K.y (S (num 0))) ∧
      ∀ x y, A.child x s → A.child y s → (A.read t x y ↔ P (x,y) p)

end Cut
end
end F1PA.Labels
