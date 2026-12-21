import SuperData
import SuperReading

/-! # The two images on a fixed well-order

Fineness and diagonal intersection force the image cuts to be initial
ordinals. The gap and seed argument for the critical point is the
two-image version of ThreeHuge.Huge.
-/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical
open Cardinal Ordinal ThreeHuge ThreeHuge.Standard Set
universe u v w
namespace Q5Bounds.Targets

variable {ι O : Type u} [LinearOrder O] [WellFoundedLT O] [OrderBot O] [OrderTop O]
variable {U : Ultra ι} {D : ι → Set O} {k l s : O}

structure Duo (U : Ultra ι) (D : ι → Set O) (k l s : O) : Prop where
  first : Initial k
  kl : k < l
  ls : l < s
  normal : Normal U (Iio s) D
  complete : ∀ d, d < k → ∀ P : Iio d → ι → Prop, (∀ a, U.many (P a)) →
    U.many fun i => ∀ a, P a i
  shape : U.many fun i => HasType (D i ∩ Iio l) k ∧ HasType (D i) l

theorem position {B : Set O} (h : HasType B k) : typeLT ↥B = pos k := by
  obtain ⟨e⟩ := h
  exact e.toRelIsoLT.ordinalType_congr.symm

theorem samePoint (e : pos k = pos l) : k = l :=
  le_antisymm (le_of_not_gt fun l => (pos_lt.mpr l).ne e.symm)
    (le_of_not_gt fun l => (pos_lt.mpr l).ne e)

theorem initOrd (h : Initial k) : pos k = (width k).ord := by
  refine le_antisymm (le_of_not_gt ?_) (ord_card_le (pos k))
  intro l
  obtain ⟨z,hz⟩ := typein_surj ((· < ·) : O → O → Prop) (l.trans (typein_lt_type _ k))
  change pos z = (width k).ord at hz
  have small := h.init z (pos_lt.mp (hz.trans_lt l))
  have eq : width z = width k := by rw [← card_pos,hz,card_ord]
  exact small.ne eq

theorem imageInitial (n : Normal U (Iio l) D) (hk : Initial k) (kl : k < l)
    (h : U.many fun i => HasType (D i) k) : Initial l := by
  refine ⟨hk.unct.trans_le (mk_le_mk_of_subset (Iio_subset_Iio kl.le)),?_⟩
  intro t tl
  by_contra bad
  obtain ⟨f⟩ := (Cardinal.le_def _ _).mp (le_of_not_gt bad)
  have c := n.diag (fun i y => ∀ h : y < l, (f ⟨y,h⟩).val ∈ D i) (by
    intro y hy
    exact U.mono (n.fine (f ⟨y,hy⟩).val
      ((show (f ⟨y,hy⟩).val < t from (f ⟨y,hy⟩).property).trans tl)) fun _ p _ => p)
  obtain ⟨i,⟨⟨q⟩,ht⟩,hc⟩ := U.together (U.both h (n.fine t tl)) c
  let r : D i := ⟨t,ht⟩
  obtain ⟨e⟩ := HasType.restrict q r
  let g : D i → ↥(D i ∩ Iio r.val) := fun y =>
    let z := f ⟨y.val,n.sub i y.property⟩
    ⟨z.val,hc y.val y.property (n.sub i y.property),z.property⟩
  have inj : Function.Injective g := by
    intro a b he
    have d : f ⟨a.val,n.sub i a.property⟩ = f ⟨b.val,n.sub i b.property⟩ :=
      Subtype.ext (congrArg (fun x : ↥(D i ∩ Iio r.val) => x.val) he)
    exact Subtype.ext (congrArg (fun x : Iio l => x.val) (f.injective d))
  exact (hk.init (q.symm r).val (q.symm r).property).not_ge
    (mk_le_of_injective (e.symm.injective.comp (inj.comp q.injective)))

namespace Duo

variable (v : Duo U D k l s)
include v

theorem second : Initial l :=
  imageInitial (v.normal.inside v.ls.le) v.first v.kl (U.mono v.shape fun _ h => h.1)

theorem last : Initial s :=
  imageInitial v.normal v.second v.ls (U.mono v.shape fun _ h => h.2)

theorem complete_small {A : Type u} (h : #A < width k) (P : A → ι → Prop)
    (p : ∀ a, U.many (P a)) : U.many fun i => ∀ a, P a i := by
  obtain ⟨d,hd,m⟩ := segment h
  obtain ⟨e⟩ := Cardinal.eq.mp m
  have r := v.complete d hd (fun a => P (e.symm a)) fun _ => p _
  exact U.mono r fun _ h a => by simpa only [e.symm_apply_apply] using h (e a)

theorem gaps : U.many fun x => ∃ r, r < k ∧ D x ∩ Iio k = Iio r := by
  have ks := v.kl.trans v.ls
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
  apply U.mono₂ hr (v.normal.fine i (hi.trans (v.kl.trans v.ls)))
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
  have hl := (v.normal.inside v.ls.le).reflect
    (U.mono v.shape fun _ h => h.1) v.critical_large v.second
  exact v.normal.reflect (U.mono v.shape fun _ h => h.2) hl v.last

#print axioms large
end Duo
end Q5Bounds.Targets
