import StandardSchemes

/-! # Projection of the upper measure to a model of the lower theory -/
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace Q5Bounds.StandardReading
open Cardinal Ordinal Set ThreeHuge ThreeHuge.Standard MeasurePresentation
universe u

theorem project_two {κ μ ν τ : Cardinal.{u}} {U : Ultra (Set (Points τ))}
    (h : ThreeHugeMeasure κ μ ν τ U) : TwoHugeMeasure κ ν := by
  have nt : ν.ord < typeLT (Points τ) := by
    rw [type_toType]
    exact ord_lt_ord.mpr h.three
  obtain ⟨s,hs⟩ := typein_surj (· < ·) nt
  obtain ⟨e,he,hr,hp⟩ := line (τ:=ν) (s:=s) hs
  let take (x : Set (Points τ)) := e ⁻¹' x
  have whole (x : Set (Points τ)) : e '' take x = x ∩ below τ ν := by
    ext y
    have hy : y ∈ range e ↔ y ∈ below τ ν := by
      rw [hr]
      change y < s ↔ pos y < ν.ord
      rw [← pos_lt,show pos s = ν.ord from hs]
    exact ⟨by rintro ⟨i,t,rfl⟩; exact ⟨t,hy.mp ⟨i,rfl⟩⟩,by
      rintro ⟨b,t⟩
      obtain ⟨i,rfl⟩ := hy.mpr t
      exact ⟨i,b,rfl⟩⟩
  have part (x : Set (Points τ)) : e '' (take x ∩ below ν μ) = x ∩ below τ μ := by
    ext y
    constructor
    · rintro ⟨i,⟨t,l⟩,rfl⟩
      exact ⟨t,show pos (e i) < μ.ord from (hp i).trans_lt l⟩
    · rintro ⟨t,l⟩
      have r : y ∈ e '' take x := by
        rw [whole]
        exact ⟨t,(show pos y < μ.ord from l).trans (ord_lt_ord.mpr h.two)⟩
      obtain ⟨i,b,rfl⟩ := r
      exact ⟨i,⟨b,show pos i < μ.ord from (hp i).symm.trans_lt l⟩,rfl⟩
  refine ⟨μ,h.one,h.two,push U take,?_,?_,?_,?_⟩
  · intro α hα A m
    exact h.complete α hα (fun a => take ⁻¹' (A a)) m
  · exact fun i => h.fine (e i)
  · intro A p
    let R (y : Points τ) : Set (Set (Points τ)) := fun x => ∀ i, e i = y → take x ∈ A i
    have many (y : Points τ) : U.many (R y) := by
      by_cases l : y ∈ range e
      · obtain ⟨i,rfl⟩ := l
        exact U.mono (p i) fun _ a j t => (he.injective t).symm ▸ a
      · exact U.pure fun _ i t => (l ⟨i,t⟩).elim
    exact U.mono (h.normal R many) fun _ a i b => a (e i) b i rfl
  · refine U.mono h.types ?_
    intro x t
    have a := image_type e he (take x ∩ below ν μ)
    have b := image_type e he (take x)
    rw [part] at a
    rw [whole] at b
    exact ⟨a.symm.trans t.1,b.symm.trans t.2.1⟩

theorem h2_of_h3 (h : H3.{u}) : H2.{u} := by
  obtain ⟨κ,μ,ν,τ,U,H⟩ := h
  exact ⟨κ,ν,H.uncountable,H.one.trans H.two,project_two H⟩

theorem models_of_h3 (h : H3.{u}) : Models V.{u} Q5.Lower.ZFCtwoHuge :=
  models_iff.mpr (h2_of_h3 h)

#print axioms h2_of_h3
#print axioms models_of_h3
end Q5Bounds.StandardReading
end