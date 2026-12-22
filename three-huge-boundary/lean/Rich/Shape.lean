import ThreeHuge.Huge

noncomputable section
open Cardinal
open scoped Classical
set_option linter.unusedSectionVars false
namespace ThreeHuge
universe u
variable {O : Type u} [LinearOrder O] [OrderTop O] [OrderBot O] [WellFoundedLT O]

open Set

variable {ι : Type u} {U : Ultra ι} {D : ι → Set O} {k l w m s : O}

/-- The order-type concentration used in the measure definition. -/
structure Shape4 (B : Set O) (k l w m : O) : Prop where
  first : HasType (B ∩ Iio l) k
  second : HasType (B ∩ Iio w) l
  third : HasType (B ∩ Iio m) w
  fourth : HasType B m

/-- The measure version with arbitrary index type. Taking ι = P(s)
and D the inclusion of subsets gives the standard version. -/
structure Huge4 (U : Ultra ι) (D : ι → Set O) (k l w m s : O) : Prop where
  first : Initial k
  second : Initial l
  third : Initial w
  fourth : Initial m
  last : Initial s
  kl : k < l
  lw : l < w
  wm : w < m
  ms : m < s
  endpt : Tree.Last s
  normal : Normal U (Iio s) D
  complete : ∀ d, d < k → ∀ P : Iio d → ι → Prop, (∀ i, U.many (P i)) →
    U.many (fun x => ∀ i, P i x)
  shape : U.many fun x => Shape4 (D x) k l w m

namespace Huge4


variable (v : Huge4 U D k l w m s)
include v

theorem gaps : U.many fun x => ∃ r, r < k ∧ D x ∩ Iio k = Iio r := by
  have ks := v.kl.trans (v.lw.trans (v.wm.trans v.ms))
  have init : U.many fun x => ∀ i ∈ D x, i < k → ∀ j, j < i → j ∈ D x := by
    apply v.normal.diag
    intro i hi
    by_cases lt : i < k
    · have e := v.complete i lt (fun j x => j.val ∈ D x) (fun j =>
        v.normal.fine _ ((show j.val < i from j.property).trans (lt.trans ks)))
      exact U.mono e fun _ h _ j hj => h ⟨j,hj⟩
    exact U.pure fun _ h => (lt h).elim
  exact U.mono₃ v.shape (v.normal.fine _ ks) init (fun _ hs hk ht => Huge.gap hs.first v.kl hk ht)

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
  apply U.mono₂ hr (v.normal.fine i (hi.trans (v.kl.trans (v.lw.trans (v.wm.trans v.ms)))))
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
  have hl := (v.normal.inside (v.lw.trans (v.wm.trans v.ms)).le).reflect
    (U.mono v.shape fun _ h => h.first) v.critical_large v.second
  have hw := (v.normal.inside (v.wm.trans v.ms).le).reflect (U.mono v.shape fun _ h => h.second) hl v.third
  have hm := (v.normal.inside v.ms.le).reflect (U.mono v.shape fun _ h => h.third) hw v.fourth
  exact v.normal.reflect (U.mono v.shape fun _ h => h.fourth) hm v.last

end Huge4
end ThreeHuge
