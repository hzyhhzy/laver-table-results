import Mathlib.SetTheory.Cardinal.Regular
import ThreeHuge.Standard

noncomputable section
open Cardinal Set
open scoped Classical
set_option linter.unusedSectionVars false
namespace ThreeHuge.Almost
universe u
variable {O : Type u} [LinearOrder O] [OrderTop O] [OrderBot O] [WellFoundedLT O]


open Ordinal Standard

theorem large_of_inaccessible {d : O} {τ : Cardinal.{u}} (u : pos d = τ.ord)
    (p : τ.IsInaccessible) : Large d := by
  have h := initial u p.aleph0_lt
  have he : width d = τ := by rw [← card_pos,u,card_ord]
  refine ⟨h,?_,?_⟩
  · intro i hi f
    let g : Iio i → Ordinal := fun j => pos (f j).val
    have hg : ∀ j, g j < τ.ord := fun j => (pos_lt.mpr (f j).property).trans_eq u
    have hx := iSup_add_one_lt_of_lt_cof (((h.init i hi).trans_eq he).trans_le p.le_cof_ord) hg
    have hd := hx.trans_eq u.symm
    obtain ⟨z,eq⟩ := typein_surj ((· < ·) : O → O → Prop)
      (hd.trans (typein_lt_type _ d))
    exact ⟨z,pos_lt.mp (eq.trans_lt hd),fun j => pos_lt.mp ((lt_iSup_add_one g j).trans_eq eq.symm)⟩
  · intro i hi
    rw [mk_set,he]
    exact p.isStrongPrelimit ((h.init _ hi).trans_eq he)

variable {ι : Type u} {U : Ultra ι} {D : ι → Set O} {k l m : O}

/-- The middle cardinal is inaccessible already by the measure at m. -/
structure Pair (U : Ultra ι) (D : ι → Set O) (k l m : O) : Prop where
  first : Initial k
  second : Initial l
  third : Initial m
  kl : k < l
  lm : l < m
  normal : Normal U (Iio m) D
  complete : ∀ d, d < k → ∀ P : Iio d → ι → Prop, (∀ i, U.many (P i)) →
    U.many (fun x => ∀ i, P i x)
  shape : U.many fun x => HasType (D x ∩ Iio l) k ∧ HasType (D x) l

namespace Pair
variable (v : Pair U D k l m)
include v

theorem gaps : U.many fun x => ∃ r, r < k ∧ D x ∩ Iio k = Iio r := by
  have ks := v.kl.trans v.lm
  have init : U.many fun x => ∀ i ∈ D x, i < k → ∀ j, j < i → j ∈ D x := by
    apply v.normal.diag
    intro i hi
    by_cases lt : i < k
    · have e := v.complete i lt (fun j x => j.val ∈ D x) (fun j =>
        v.normal.fine _ ((show j.val < i from j.property).trans (lt.trans ks)))
      exact U.mono e fun _ h _ j hj => h ⟨j,hj⟩
    exact U.pure fun _ h => (lt h).elim
  exact U.mono₃ v.shape (v.normal.fine _ ks) init (fun _ hs hk ht => Huge.gap hs.1 v.kl hk ht)

theorem seed : ∃ r : ι → Iio k, ∀ i, i < k → U.many (fun x => i < (r x).val) := by
  obtain ⟨_,e⟩ := U.exists_mem v.gaps
  obtain ⟨d,hd,_⟩ := e
  letI : Nonempty (Iio k) := ⟨⟨d,hd⟩⟩
  have hv : U.many fun x => ∃ i : Iio k, D x ∩ Iio k = Iio i.val := by
    apply U.mono v.gaps
    rintro x ⟨r,hr,he⟩
    exact ⟨⟨r,hr⟩,he⟩
  obtain ⟨r,hr⟩ := U.exists_choice hv
  refine ⟨r,fun i hi => ?_⟩
  apply U.mono₂ hr (v.normal.fine i (hi.trans (v.kl.trans v.lm)))
  intro x e h
  exact (Set.ext_iff.mp e i).mp ⟨h,hi⟩

theorem critical_large : Large k := by
  obtain ⟨r,hr⟩ := v.seed
  refine ⟨v.first,?_,?_⟩
  · intro d hd f
    have e := v.complete d hd (fun i x => (f i).val < (r x).val)
      (fun i => hr _ (f i).property)
    obtain ⟨x,hx⟩ := U.exists_mem e
    exact ⟨(r x).val,(r x).property,hx⟩
  · intro d hd
    apply lt_of_not_ge
    rintro ⟨f⟩
    let A : Set (Iio d) := {i | U.many (fun x => i ∈ f (r x))}
    have st : U.many fun x => f (r x) = A := by
      have h : ∀ i, U.many fun x => (i ∈ f (r x) ↔ i ∈ A) := by
        intro i
        by_cases he : i ∈ A
        · exact U.mono (show U.many (fun x => i ∈ f (r x)) from he)
            fun _ hx => iff_of_true hx he
        · exact U.mono ((U.ultra (fun x => i ∈ f (r x))).resolve_left he)
            fun _ hx => iff_of_false hx he
      exact U.mono (v.complete d hd _ h) fun _ hx => Set.ext hx
    obtain ⟨x,hx⟩ := U.exists_mem st
    obtain ⟨y,hy,lt⟩ := U.together st (hr _ (r x).property)
    exact lt.ne (congrArg Subtype.val (f.injective (hx.trans hy.symm)))

theorem large : Large m := by
  have hl := (v.normal.inside v.lm.le).reflect
    (U.mono v.shape fun _ h => h.1) v.critical_large v.second
  exact v.normal.reflect (U.mono v.shape fun _ h => h.2) hl v.third

end Pair
end ThreeHuge.Almost
