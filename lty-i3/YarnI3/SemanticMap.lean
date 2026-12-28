import YarnI3.Between
import F1PA.OldRankFrame

/-! Parameter-preserving maps of the ordinary first order set language, and a satisfaction lemma for a surjective change of carrier. -/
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

structure SemanticMap (r : X → X → Prop) (s : Y → Y → Prop) where
  fn : X → Y
  preserves : ∀ (p : Fm) (a : Nat → X),
    Holds r a p ↔ Holds s (fun i => fn (a i)) p

namespace SemanticMap
variable (D : SemanticMap r s)

def comp (E : SemanticMap s t) : SemanticMap r t :=
  ⟨fun x => E.fn (D.fn x),fun p a => (D.preserves p a).trans (E.preserves p _)⟩

theorem by_template {φ : Z} {i : T} {a : Nat → X} {p q : Prop}
    (u : View r i a φ p) (v : View s i (fun j => D.fn (a j)) φ q) : p ↔ q := by
  obtain ⟨f,k,h⟩ := u
  exact h.symm.trans ((D.preserves f a).trans (v.atForm k))

def vec (x y : X) (i : Nat) := if i = 0 then x else y

theorem injective {x y : X} (h : D.fn x = D.fn y) : x = y :=
  (D.preserves (.eq 0 1) (vec x y)).mpr h

theorem mem (x y : X) : r x y ↔ s (D.fn x) (D.fn y) :=
  D.preserves (.mem 0 1) (vec x y)

theorem bijective {f : X → Y} (e : ∀ ⦃x y⦄, f x = f y → x = y)
    (m : ∀ x y, r x y ↔ s (f x) (f y)) (o : ∀ y, ∃ x, f x = y)
    (p : Fm) (a : Nat → X) : Holds r a p ↔ Holds s (fun i => f (a i)) p := by
  induction p generalizing a with
  | eq i j => exact ⟨fun k => congrArg _ k,fun k => e k⟩
  | mem i j => exact m _ _
  | neg p ih => exact not_congr (ih a)
  | imp p q ih jh => exact imp_congr (ih a) (jh a)
  | all i p ih =>
    have b (x : X) : Holds r (setAt a i x) p ↔
        Holds s (setAt (fun j => f (a j)) i (f x)) p := by
      rw [ih]
      have w : (fun j => f (setAt a i x j)) = setAt (fun j => f (a j)) i (f x) := by
        funext j
        by_cases v : j = i <;> simp [v,setAt]
      rw [w]
    constructor
    · intro k y
      obtain ⟨x,rfl⟩ := o y
      exact (b _).mp (k _)
    exact fun k x => (b _).mpr (k _)

theorem range {b : Y} (g : ∀ y, s y b ↔ ∃ x, D.fn x = y) (z : X) :
    OldRank.Elementary s b := by
  let f : X → InSet s b := fun x => ⟨_,(g _).mpr ⟨x,rfl⟩⟩
  have onto (y : InSet s b) : ∃ x, f x = y := by
    obtain ⟨x,h⟩ := (g _).mp y.property
    exact ⟨x,Subtype.ext h⟩
  refine ⟨⟨_,(f z).property⟩,fun p a => ?_⟩
  let u i := (onto (a i)).choose
  have h : a = fun i => f (u i) := funext fun i => (onto (a i)).choose_spec.symm
  rw [h]
  have e : ∀ ⦃x y⦄, f x = f y → x = y := fun _ _ k => D.injective (congrArg Subtype.val k)
  exact (bijective (s := Rel s b) e D.mem onto p u).symm.trans (D.preserves p u)

end SemanticMap

end
end YarnI3
