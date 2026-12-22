import ThreeHuge.Measure

noncomputable section
open Cardinal
open scoped Classical
set_option linter.unusedSectionVars false
namespace ThreeHuge
universe u
variable {O : Type u} [LinearOrder O] [OrderTop O] [OrderBot O] [WellFoundedLT O]

open Set
/-- Having the given order type as an initial segment of our ordinal line. -/
def HasType (D : Set O) (a : O) := Nonempty (Iio a ≃o D)

variable {a b s : O} {D : Set O}

theorem segment_le (f : Iio a → O) (hf : StrictMono f) (i : Iio a) : i.val ≤ f i := by
  induction i using (show WellFounded ((· < ·) : Iio a → Iio a → Prop) from wellFounded_lt).induction with
  | h i ih =>
    apply le_of_not_gt
    intro he
    let j : Iio a := ⟨f i,he.trans i.property⟩
    have l : j < i := he
    exact (hf l).not_ge (ih j l)

theorem HasType.unique (ha : HasType D a) (hb : HasType D b) : a = b := by
  obtain ⟨f⟩ := ha
  obtain ⟨g⟩ := hb
  let h := f.trans g.symm
  apply le_antisymm
  · apply le_of_not_gt
    intro l
    let i : Iio a := ⟨b,l⟩
    exact (show (h i).val < b from (h i).property).not_ge
      (segment_le (fun j => (h j).val) (fun _ _ e => h.strictMono e) i)
  · apply le_of_not_gt
    intro l
    let i : Iio b := ⟨a,l⟩
    exact (show (h.symm i).val < a from (h.symm i).property).not_ge
      (segment_le (fun j => (h.symm j).val) (fun _ _ e => h.symm.strictMono e) i)

theorem HasType.restrict (q : Iio a ≃o D) (x : D) :
    HasType (D ∩ Iio x.val) (q.symm x).val := by
  let f : Iio (q.symm x).val → ↥(D ∩ Iio x.val) := fun i => by
    let y : Iio a := ⟨i.val,(show i.val < (q.symm x).val from i.property).trans
      (q.symm x).property⟩
    exact ⟨(q y).val, (q y).property, show q y < x from
      (q.strictMono (show y < q.symm x from i.property)).trans_eq (q.apply_symm_apply x)⟩
  let g : ↥(D ∩ Iio x.val) → Iio (q.symm x).val := fun i =>
    ⟨(q.symm ⟨i.val,i.property.1⟩).val, show q.symm ⟨i.val,i.property.1⟩ < q.symm x from
      q.symm.strictMono i.property.2⟩
  refine ⟨⟨⟨f,g,?_,?_⟩,?_⟩⟩
  · intro i
    apply Subtype.ext
    dsimp [g,f]
    rw [q.symm_apply_apply]
  · intro i
    apply Subtype.ext
    dsimp [g,f]
    rw [q.apply_symm_apply]
  · intro i j
    exact q.le_iff_le

theorem order_value (q : Iio a ≃o D) (x : D) (hx : HasType (D ∩ Iio x.val) b) :
    (q.symm x).val = b := (HasType.restrict q x).unique hx

variable {ι : Type u} {U : Ultra ι} {d : ι → Set O}

theorem Normal.inside (v : Normal U (Iio s) d) (hb : b ≤ s) :
    Normal U (Iio b) (fun i => d i ∩ Iio b) := by
  have q := v.restrict (Iio b)
  rwa [Set.inter_eq_self_of_subset_right (Iio_subset_Iio hb)] at q

theorem Normal.unbounded (v : Normal U (Iio b) d)
    (f : Iio s → Iio b) (hs : s < b) (h : ∀ z : Iio b, ∃ i, z ≤ f i) :
    U.many fun x => ∀ z ∈ d x, ∃ i : Iio s, i.val ∈ d x ∧ z ≤ (f i).val ∧ (f i).val ∈ d x := by
  refine v.diag _ ?_
  intro z hz
  obtain ⟨i,hz'⟩ := h ⟨z,hz⟩
  exact U.mono₂ (v.fine i.val ((show i.val < s from i.property).trans hs))
    (v.fine (f i) (f i).property) fun _ hi hl => ⟨i,hi,hz',hl⟩

theorem Normal.reflect_reg (v : Normal U (Iio b) d)
    (ht : U.many fun x => HasType (d x) a) (ha : Large a)
    (hs : s < b) (f : Iio s → Iio b) : ∃ z, z < b ∧ ∀ i, (f i).val < z := by
  by_contra hn
  have h : ∀ z : Iio b, ∃ i, z ≤ f i := by
    intro z
    by_contra e
    exact hn ⟨z,z.property,fun i => lt_of_not_ge (fun l => e ⟨i,l⟩)⟩
  obtain ⟨x,⟨⟨q⟩,hx⟩,hw⟩ := U.together (U.both ht (v.fine s hs)) (v.unbounded f hs h)
  let r := q.symm ⟨s,hx⟩
  obtain ⟨e⟩ := HasType.restrict q ⟨s,hx⟩
  have cn : ∀ i : Iio r.val, ∃ j : Iio a,
      (f ⟨(e i).val,(e i).property.2⟩).val ∈ d x →
      (q j).val = (f ⟨(e i).val,(e i).property.2⟩).val := by
    intro i
    let u := f ⟨(e i).val,(e i).property.2⟩
    by_cases h' : u.val ∈ d x
    · exact ⟨q.symm ⟨u.val,h'⟩,fun _ => congrArg Subtype.val (q.apply_symm_apply _)⟩
    exact ⟨r,fun e => (h' e).elim⟩
  choose g hg using cn
  obtain ⟨t,ht',hb⟩ := ha.regular _ r.property g
  let y := q ⟨t,ht'⟩
  obtain ⟨i,hi,hy,hl⟩ := hw _ y.property
  let j := e.symm ⟨i.val,hi,i.property⟩
  have hvi : (⟨(e j).val,(e j).property.2⟩ : Iio s) = i :=
    Subtype.ext (by have q' := congrArg Subtype.val (e.apply_symm_apply ⟨i.val,hi,i.property⟩); exact q')
  have hj := hg j
  rw [hvi] at hj
  have low : (q (g j)).val < y.val := q.strictMono (show g j < ⟨t,ht'⟩ from hb j)
  exact low.not_ge (hy.trans_eq (hj hl).symm)


theorem Normal.reflect_strong (v : Normal U (Iio b) d)
    (ht : U.many fun x => HasType (d x) a) (ha : Large a) (hs : s < b) :
    #(Set (Iio s)) < width b := by
  apply lt_of_not_ge
  rintro ⟨f⟩
  have h : U.many fun x => ∀ i ∈ d x, ∀ j ∈ d x, ∀ hi : i < b, ∀ hj : j < b, i ≠ j →
      ∃ k : Iio s, k.val ∈ d x ∧ ¬(k ∈ f ⟨i,hi⟩ ↔ k ∈ f ⟨j,hj⟩) := by
    apply v.diag₂ v
    intro i hi j hj
    by_cases e : i = j
    · exact U.pure fun _ _ _ hn => (hn e).elim
    have diff : ∃ k, ¬ (k ∈ f ⟨i,hi⟩ ↔ k ∈ f ⟨j,hj⟩) := by
      by_contra hh
      apply e
      exact congrArg Subtype.val (f.injective (Set.ext (fun k =>
        Classical.byContradiction (fun hk => hh ⟨k,hk⟩))))
    obtain ⟨k,hk⟩ := diff
    exact U.mono (v.fine k.val ((show k.val < s from k.property).trans hs))
      (fun _ he _ _ _ => ⟨k,he,hk⟩)
  obtain ⟨x,⟨⟨q⟩,hx⟩,hw⟩ := U.together (U.both ht (v.fine s hs)) h
  let r := q.symm ⟨s,hx⟩
  obtain ⟨e⟩ := HasType.restrict q ⟨s,hx⟩
  let g : Iio a → Set (Iio r.val) := fun i =>
    {k | (⟨(e k).val,(e k).property.2⟩ : Iio s) ∈
      f ⟨(q i).val,v.sub _ (q i).property⟩}
  have inj : Function.Injective g := by
    intro i j hij
    apply q.injective
    apply Subtype.ext
    by_contra ne
    obtain ⟨k,hk,hn⟩ := hw _ (q i).property _ (q j).property
      (v.sub _ (q i).property) (v.sub _ (q j).property) ne
    let l := e.symm ⟨k.val,hk,k.property⟩
    have hvl : (⟨(e l).val,(e l).property.2⟩ : Iio s) = k :=
      Subtype.ext (by have q' := congrArg Subtype.val (e.apply_symm_apply ⟨k.val,hk,k.property⟩); exact q')
    have m := Set.ext_iff.mp hij l
    dsimp [g] at m
    rw [hvl] at m
    exact hn m
  exact (ha.strong _ r.property).not_ge (mk_le_of_injective inj)

theorem Normal.reflect (v : Normal U (Iio b) d)
    (ht : U.many fun x => HasType (d x) a) (ha : Large a) (hb : Initial b) :
    Large b :=
  ⟨hb,fun _ hs => v.reflect_reg ht ha hs,fun _ hs => v.reflect_strong ht ha hs⟩

end ThreeHuge
