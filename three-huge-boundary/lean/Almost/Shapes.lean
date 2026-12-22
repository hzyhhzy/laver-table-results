import Almost.Chart
import Almost.Tower

noncomputable section
open Cardinal Set
open scoped Classical
set_option linter.unusedSectionVars false
namespace ThreeHuge.Almost.Chart
universe u
variable {O : Type u} [LinearOrder O] [OrderTop O] [OrderBot O] [WellFoundedLT O]

open Ordinal Standard
variable {κ μ ν τ : Cardinal.{u}} {U : Points τ → Ultra (Set (Points τ))} {s : O}

variable (C : Chart κ μ ν U s) {k l m : O}

theorem hit {m : O} {d : Points τ} (h : C.e d = m) {x : Set (Points τ)}
    (hx : x ⊆ Iio d) : C.D x ∩ Iio m = C.D x := by
  rw [← h,C.cut,inter_eq_self_of_subset_left hx]

theorem image_cut (x : Set (Points τ)) (hl : pos l = μ.ord) :
    C.D x ∩ Iio l = C.D (x ∩ ThreeHuge.below τ μ) := by
  ext a
  constructor
  · rintro ⟨⟨i,hi,rfl⟩,lt⟩
    exact ⟨i,⟨hi,(C.ep i).symm.trans_lt ((pos_lt.mpr lt).trans_eq hl)⟩,rfl⟩
  · rintro ⟨i,⟨hi,hlt⟩,rfl⟩
    exact ⟨⟨i,hi,rfl⟩,pos_lt.mp ((C.ep i).trans_lt (hlt.trans_eq hl.symm))⟩

theorem normal {d : Points τ} (h : C.e d = m) :
    Normal (U d) (Iio m) (fun x => C.D x ∩ Iio m) := by
  refine ⟨fun _ => inter_subset_right,?_,?_⟩
  · intro i hi
    obtain ⟨j,rfl⟩ := C.find ((show i < m from hi).trans (h.symm.trans_lt (C.below d)))
    have q := C.he.lt_iff_lt.mp ((show C.e j < m from hi).trans_eq h.symm)
    exact (U d).mono (C.v.fine d j q) fun x hx => ⟨⟨j,hx,rfl⟩,hi⟩
  · intro P v
    have t := C.v.normal d (fun i => {x | P x (C.e i)}) (fun i hi =>
      v (C.e i) ((C.he hi).trans_eq h))
    apply (U d).mono t
    rintro x hx _ ⟨⟨i,hi,rfl⟩,_⟩
    exact hx i hi

theorem shape {d : Points τ} (h : C.e d = m) (hk : pos k = κ.ord)
    (hl : pos l = μ.ord) (hm : pos m = ν.ord) :
    (U d).many fun x => HasType (C.D x ∩ Iio l) k ∧ HasType (C.D x) l := by
  have hd := (C.ep d).symm.trans ((congrArg pos h).trans hm)
  apply (U d).mono (C.v.types d hd)
  rintro x ⟨a,b⟩
  refine ⟨typed ?_,typed ?_⟩
  · rw [C.image_cut x hl]
    exact (image_type C.e C.he _).trans (a.trans hk.symm)
  · exact (image_type C.e C.he _).trans (b.trans hl.symm)

include C in
theorem pair (kl : k < l) (lm : l < m) (ms : m < s)
    (hk : pos k = κ.ord) (hl : pos l = μ.ord) (hm : pos m = ν.ord) :
    Large m := by
  obtain ⟨d,h⟩ := C.find ms
  have v := C.v.uncountable.trans C.v.one
  have u := initial hk C.v.uncountable
  have w : Pair (U d) (fun x => C.D x ∩ Iio m) k l m := by
    refine ⟨u,initial hl v,initial hm (v.trans C.v.two),kl,lm,C.normal h,?_,?_⟩
    · intro i hi A g
      have ht := u.init i hi
      rw [← card_pos k,hk,card_ord] at ht
      exact C.v.complete d _ ht A g
    · apply (U d).mono₂ (C.shape h hk hl hm) (C.v.here d)
      intro x hx here
      rw [C.hit h here]
      exact hx
  exact w.large

theorem standardPart (lm : l < m) (ms : m < s)
    (hk : pos k = κ.ord) (hl : pos l = μ.ord) (hm : pos m = ν.ord) :
    C.H.many fun x => HasType (x ∩ Iio l) k ∧ HasType (x ∩ Iio m) l := by
  obtain ⟨d,h⟩ := C.find ms
  have a := C.atLevel d (fun x => HasType (x ∩ Iio l) k ∧ HasType x l)
  rw [h] at a
  simp only [inter_assoc,inter_eq_self_of_subset_right (Iio_subset_Iio lm.le)] at a
  exact a.mpr (C.shape h hk hl hm)

theorem smallAt (hm : pos m = ν.ord) (i : O) (hi : i < s) :
    C.H.many fun x => ∃ t, t < m ∧ HasType (x ∩ Iio i) t := by
  obtain ⟨d,rfl⟩ := C.find hi
  apply (C.atLevel d (fun x => ∃ t, t < m ∧ HasType x t)).mpr
  apply (U d).mono (C.v.size d)
  intro x hx
  have lt := hx.trans_eq hm.symm
  obtain ⟨t,ht⟩ := typein_surj ((· < ·) : O → O → Prop)
    (lt.trans (typein_lt_type _ m))
  exact ⟨t,pos_lt.mp (ht.trans_lt lt),typed ((image_type C.e C.he x).trans ht.symm)⟩

theorem cofinal (hm : pos m = ν.ord) (f : Set O → O) (p : Based s f)
    (q : ∀ x, f x < m) :
    ∃ i, i < s ∧ C.H.many (fun x => ∃ t, f x < t ∧ HasType (x ∩ Iio i) t) := by
  obtain ⟨d,hd,a⟩ := p
  obtain ⟨e,rfl⟩ := C.find hd
  have rep (x : Set (Points τ)) : ∃ i : Points ν, pos i = pos (f (C.D x)) := by
    apply typein_surj
    rw [type_toType]
    exact (pos_lt.mpr (q _)).trans_eq hm
  choose g hg using rep
  obtain ⟨t,et,b⟩ := C.v.catchUp e g
  have z := Based.widen a (C.he.monotone et)
  refine ⟨C.e t,C.below t,?_⟩
  have h := C.atLevel t (fun x => ∃ w, f x < w ∧ HasType x w)
  simp only [z] at h
  apply h.mpr
  apply (U t).mono₂ b (C.v.size t)
  intro x hx small
  rw [hg,← C.cut,a] at hx
  obtain ⟨i,hi⟩ := typein_surj ((· < ·) : O → O → Prop)
    ((small.trans_eq hm.symm).trans (typein_lt_type _ m))
  exact ⟨i,pos_lt.mp (hx.trans_eq hi.symm),typed ((image_type C.e C.he x).trans hi.symm)⟩

end ThreeHuge.Almost.Chart
