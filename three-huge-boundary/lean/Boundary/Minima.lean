import Boundary.Descent

/-!
Compare actual least critical points. These sets of cardinals live in
the metatheory, and each member has the stated set-sized witness.
-/
namespace ThreeHuge
open Cardinal Set
universe u

def fullPoints : Set Cardinal.{u} :=
  {κ | ∃ μ ν τ U, ThreeHugeMeasure κ μ ν τ U}

def almostPoints : Set Cardinal.{u} :=
  {κ | ∃ μ ν τ W, AlmostThreeHugeMeasure κ μ ν τ W}

theorem below_full {κ : Cardinal.{u}} (u : κ ∈ fullPoints) :
    ∀ ξ, ξ < κ → ∃ δ ∈ almostPoints, ξ < δ ∧ δ < κ := by
  obtain ⟨μ,ν,τ,U,v⟩ := u
  intro ξ hx
  obtain ⟨δ,a,b,w⟩ := v.lower_towers.2 ξ hx
  exact ⟨δ,⟨κ,μ,ν,w⟩,a,b⟩

theorem least_points (h : H3.{u}) :
    ∃ a b, IsLeast almostPoints.{u} a ∧ IsLeast fullPoints.{u} b ∧ a < b := by
  have s : fullPoints.{u}.Nonempty := h
  let b := wellFounded_lt.min fullPoints s
  have hb : IsLeast fullPoints b :=
    ⟨wellFounded_lt.min_mem _ _,fun _ he => wellFounded_lt.min_le he⟩
  have big : ℵ₀ < b := by
    obtain ⟨_,_,_,_,v⟩ := hb.1
    exact v.uncountable
  obtain ⟨c,ok,_,lt⟩ := below_full hb.1 ℵ₀ big
  have t : almostPoints.{u}.Nonempty := ⟨c,ok⟩
  let a := wellFounded_lt.min almostPoints t
  have ha : IsLeast almostPoints a :=
    ⟨wellFounded_lt.min_mem _ _,fun _ he => wellFounded_lt.min_le he⟩
  exact ⟨a,b,ha,hb,(ha.2 ok).trans_lt lt⟩

#print axioms least_points
end ThreeHuge
