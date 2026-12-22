import Almost.Family
import Mathlib.SetTheory.Cardinal.Regular

noncomputable section
open Cardinal Set Ordinal
open scoped Classical
namespace ThreeHuge
universe u

/-- A statement entirely on the initial ordinal τ. Every U d is concentrated
on the subsets of d.  The first two order types may be imposed already at ν.
The last two clauses say that the order types of the seeds at the separate
levels strictly approach the image of ν in the direct limit. -/
structure AlmostThreeHugeMeasure (κ μ ν τ : Cardinal.{u})
    (U : Points τ → Ultra (Set (Points τ))) : Prop
    extends Almost.Coherent U where
  uncountable : ℵ₀ < κ
  one : κ < μ
  two : μ < ν
  three : ν < τ
  inaccessible : τ.IsInaccessible
  complete : ∀ d, ∀ (α : Type u), #α < κ →
    ∀ A : α → Set (Set (Points τ)), (∀ i, (U d).many (A i)) →
    (U d).many fun x => ∀ i, x ∈ A i
  fine : ∀ d i, i < d → (U d).many fun x => i ∈ x
  normal : ∀ d, ∀ A : Points τ → Set (Set (Points τ)),
    (∀ i, i < d → (U d).many (A i)) → (U d).many (fun x => ∀ i ∈ x, x ∈ A i)
  types : ∀ d, Standard.pos d = ν.ord → (U d).many fun x =>
    typeLT ↥(x ∩ below τ μ) = κ.ord ∧ typeLT ↥x = μ.ord
  size : ∀ d, (U d).many fun x => typeLT ↥x < ν.ord
  catchUp : ∀ d, ∀ f : Set (Points τ) → Points ν, ∃ t, d ≤ t ∧
    (U t).many fun x => Standard.pos (f (x ∩ Iio d)) < typeLT ↥x

/-- An almost 3-huge cardinal in the normal fine tower convention. -/
def AH3 : Prop := ∃ κ μ ν τ : Cardinal.{u}, ∃ U, AlmostThreeHugeMeasure κ μ ν τ U
end ThreeHuge
