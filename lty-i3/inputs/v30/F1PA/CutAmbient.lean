import F1PA.CutReadout
import F1PA.Comprehend
/-! The interpretation in the final board is fixed once and for all
by the same collapse as the one used for the proof tape. -/
namespace F1PA.Labels
open F1PA.Sets F1PA.Reading Board LTF.A.Model
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 6500
variable {X Z M : Type} {r : Z → Z → Prop} {U V z : Z} {a b c d x y : X}
namespace Arena
variable {H : Arena X}

def ambient (D : Collapse (H.part c) r) (z : Z) : Interpretation H r := by
  classical
  exact ⟨fun x => ∃ p : H.below x c, (H.part c).W ⟨x,p⟩,
    fun x => if p : H.below x c then D.toSet ⟨x,p⟩ else z⟩

namespace Interpretation
variable {K : Interpretation H r}

/-- Agreement on W, equality and membership, without assuming the
existence of the region as a set. This also applies at the last cut. -/
structure Agreement (K : Interpretation H r) (c : X) : Prop where
  well : ∀ x : H.Cut c, (H.part c).W x ↔ K.good x.val
  eq : ∀ x y : H.Cut c, K.good x.val → K.good y.val →
    (K.val x.val = K.val y.val ↔ (H.part c).Sim x y)
  mem : ∀ x y : H.Cut c, K.good x.val → K.good y.val →
    (r (K.val x.val) (K.val y.val) ↔ (H.part c).Member x y)

theorem base (D : Collapse (H.part c) r) (z : Z) : (ambient D z).Agreement c := by
  classical
  have h : ∀ x : H.Cut c, (H.part c).W x ↔ (ambient D z).good x.val :=
    fun x => ⟨fun t => ⟨x.property,t⟩,fun ⟨_,p⟩ => p⟩
  have e : ∀ x : H.Cut c, (ambient D z).val x.val = D.toSet x := by
    intro x
    simp only [ambient,dite_eq_left x.property]
  refine ⟨h,?_,?_⟩
  · intro x y m n
    rw [e x,e y]
    exact D.eq ((h _).mpr m) ((h _).mpr n)
  intro x y m n
  rw [e x,e y]
  exact D.mem ((h _).mpr m) ((h _).mpr n)

def embed (h : H.Within a b) (x : H.Cut a) : H.Cut b := ⟨x.val,h x.val x.property⟩

structure Neighbor (H : Arena X) (a b : X) : Prop where
  inside : H.Within a b
  inclusion : (H.part a).Inclusion (H.part b) (embed inside)

theorem Agreement.prev (B : K.Agreement b) (p : Neighbor H a b) : K.Agreement a := by
  have i := p.inclusion.elem
  exact ⟨fun x => (i.well x).trans (B.well _),
    fun x y m n => (B.eq (embed p.inside x) (embed p.inside y) m n).trans (i.sim x y).symm,
    fun x y m n => (B.mem (embed p.inside x) (embed p.inside y) m n).trans (i.mem x y).symm⟩
end Interpretation
end Arena
end
end F1PA.Labels
