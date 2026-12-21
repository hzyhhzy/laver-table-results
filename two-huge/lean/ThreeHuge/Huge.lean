import ThreeHuge.Order
import ThreeHuge.Size

noncomputable section
open Cardinal
open scoped Classical
set_option linter.unusedSectionVars false
namespace ThreeHuge
universe u
variable {O : Type u} [LinearOrder O] [OrderTop O] [OrderBot O] [WellFoundedLT O]

open Set

variable {ι : Type u} {U : Ultra ι} {D : ι → Set O} {k l m s : O}

/-- The order-type concentration used in the measure definition. -/
structure Shape (B : Set O) (k l m : O) : Prop where
  first : HasType (B ∩ Iio l) k
  second : HasType (B ∩ Iio m) l
  third : HasType B m

/-- The measure version with arbitrary index type. Taking ι = P(s)
and D the inclusion of subsets gives the standard version. -/
structure Huge (U : Ultra ι) (D : ι → Set O) (k l m s : O) : Prop where
  first : Initial k
  second : Initial l
  third : Initial m
  last : Initial s
  kl : k < l
  lm : l < m
  ms : m < s
  endpt : Tree.Last s
  normal : Normal U (Iio s) D
  complete : ∀ d, d < k → ∀ P : Iio d → ι → Prop, (∀ i, U.many (P i)) →
    U.many (fun x => ∀ i, P i x)
  shape : U.many fun x => Shape (D x) k l m

namespace Huge

theorem gap {B : Set O} (h : HasType (B ∩ Iio l) k) (kl : k < l) (hk : k ∈ B)
    (init : ∀ i ∈ B, i < k → ∀ j, j < i → j ∈ B) :
    ∃ r, r < k ∧ B ∩ Iio k = Iio r := by
  have ex : ∃ i, i < k ∧ i ∉ B := by
    by_contra hn
    have full : B ∩ Iio k = Iio k :=
      subset_antisymm inter_subset_right (fun i hi => ⟨Classical.byContradiction fun h => hn ⟨i,hi,h⟩,hi⟩)
    obtain ⟨q⟩ := h
    let x : ↥(B ∩ Iio l) := ⟨k,hk,kl⟩
    have ht : HasType ((B ∩ Iio l) ∩ Iio k) k := by
      rw [inter_assoc,inter_eq_self_of_subset_right (Iio_subset_Iio kl.le),full]
      exact ⟨OrderIso.refl _⟩
    exact (show (q.symm x).val < k from (q.symm x).property).ne (order_value q x ht)
  let A := {i | i < k ∧ i ∉ B}
  let r := wellFounded_lt.min A ex
  have hr : r < k ∧ r ∉ B := wellFounded_lt.min_mem A ex
  refine ⟨r,hr.1,Set.ext ?_⟩
  intro i
  constructor
  · rintro ⟨hi,hik⟩
    rcases lt_trichotomy i r with hl|he|hg
    · exact hl
    · exact (hr.2 (he ▸ hi)).elim
    · exact (hr.2 (init i hi hik r hg)).elim
  · intro hl
    have ht := (show i < r from hl).trans hr.1
    exact ⟨Classical.byContradiction fun hn =>
      (show i < r from hl).not_ge (WellFounded.min_le wellFounded_lt
        (show i ∈ A from ⟨ht,hn⟩)),ht⟩

variable (v : Huge U D k l m s)
include v

theorem gaps : U.many fun x => ∃ r, r < k ∧ D x ∩ Iio k = Iio r := by
  have ks := v.kl.trans (v.lm.trans v.ms)
  have init : U.many fun x => ∀ i ∈ D x, i < k → ∀ j, j < i → j ∈ D x := by
    apply v.normal.diag
    intro i hi
    by_cases lt : i < k
    · have e := v.complete i lt (fun j x => j.val ∈ D x) (fun j =>
        v.normal.fine _ ((show j.val < i from j.property).trans (lt.trans ks)))
      exact U.mono e fun _ h _ j hj => h ⟨j,hj⟩
    exact U.pure fun _ h => (lt h).elim
  exact U.mono₃ v.shape (v.normal.fine _ ks) init (fun _ hs hk ht => gap hs.first v.kl hk ht)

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
  apply U.mono₂ hr (v.normal.fine i (hi.trans (v.kl.trans (v.lm.trans v.ms))))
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

theorem large : Large s := by
  have hl := (v.normal.inside (v.lm.trans v.ms).le).reflect
    (U.mono v.shape fun _ h => h.first) v.critical_large v.second
  have hm := (v.normal.inside v.ms.le).reflect (U.mono v.shape fun _ h => h.second) hl v.third
  exact v.normal.reflect (U.mono v.shape fun _ h => h.third) hm v.last

end Huge
end ThreeHuge
