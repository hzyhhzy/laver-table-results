import Almost.Extend
import ThreeHuge.Standard

noncomputable section
open Cardinal Set
open scoped Classical
set_option linter.unusedSectionVars false
namespace ThreeHuge.Almost
universe u


/-- A coherent family of ultrafilters on the proper initial segments of A.
The ambient powerset is fixed, and each ultrafilter is concentrated on its
own initial segment. -/
structure Coherent {A : Type u} [LinearOrder A] (U : A → Ultra (Set A)) : Prop where
  here : ∀ d, (U d).many fun x => x ⊆ Iio d
  proj : ∀ d t, d ≤ t → ∀ P : Set A → Prop,
    ((U d).many P ↔ (U t).many fun x => P (x ∩ Iio d))

namespace Coherent
variable {A : Type u} [LinearOrder A] {U : A → Ultra (Set A)}

def cylinders (U : A → Ultra (Set A)) : Set (Set (Set A)) :=
  {Y | ∃ d, ∃ P : Set A → Prop, (U d).many P ∧ ∀ x, P (x ∩ Iio d) → x ∈ Y}

theorem base [Nonempty A] (C : Coherent U) : Base (cylinders U) := by
  refine ⟨?_,?_,?_,?_⟩
  · let d : A := Classical.arbitrary A
    exact ⟨d,_,(U d).top,fun x _ => mem_univ x⟩
  · rintro ⟨d,P,h,p⟩
    obtain ⟨x,hx⟩ := (U d).exists_mem ((C.proj _ _ le_rfl P).mp h)
    exact p x hx
  · rintro _ _ ⟨d,P,h,p⟩ q
    exact ⟨d,P,h,fun x u => q (p x u)⟩
  · rintro _ _ ⟨d,P,h,p⟩ ⟨e,Q,g,q⟩
    let t := max d e
    have a : d ≤ t := le_max_left _ _
    have b : e ≤ t := le_max_right _ _
    refine ⟨t,_,(U t).both ((C.proj d t a P).mp h) ((C.proj e t b Q).mp g),?_⟩
    intro x hx
    change P (x ∩ Iio t ∩ Iio d) ∧ Q (x ∩ Iio t ∩ Iio e) at hx
    rw [inter_assoc,inter_eq_self_of_subset_right (Iio_subset_Iio a),
      inter_assoc,inter_eq_self_of_subset_right (Iio_subset_Iio b)] at hx
    exact ⟨p x hx.1,q x hx.2⟩

/-- Extend only the filter of cylinders. In particular this statement
does not posit a single normal measure on the powerset of the last cardinal. -/
theorem glue [Nonempty A] (C : Coherent U) : ∃ W : Ultra (Set A),
    ∀ d, ∀ P : Set A → Prop, (W.many (fun x => P (x ∩ Iio d)) ↔ (U d).many P) := by
  obtain ⟨W,h⟩ := C.base.extend
  have give (d : A) (P : Set A → Prop) (p : (U d).many P) :
      W.many fun x => P (x ∩ Iio d) :=
    h {x | P (x ∩ Iio d)} ⟨d,P,p,fun _ e => e⟩
  refine ⟨W,fun d P => ⟨fun b => (U d).by_contra fun n => ?_,give _ _⟩⟩
  exact W.not_both b (give d _ n)
end Coherent

def push {A B : Type u} (W : Ultra A) (f : A → B) : Ultra B where
  many p := W.many fun x => p (f x)
  top := W.top
  no := W.no
  mono h e := W.mono h fun i => e (f i)
  both h k := W.both h k
  ultra p := W.ultra (fun i => p (f i))

end ThreeHuge.Almost
