import ThreeHuge.Ext

noncomputable section
open Cardinal
open scoped Classical
set_option linter.unusedSectionVars false
namespace ThreeHuge
universe u
variable {O : Type u} [LinearOrder O] [OrderTop O] [OrderBot O] [WellFoundedLT O]


open Set
abbrev width (s : O) := #(Iio s)

/-- A cardinal cut in an arbitrary well-order used as an ordinal line. -/
structure Initial (s : O) : Prop where
  unct : ℵ₀ < width s
  init : ∀ i, i < s → width i < width s

/-- Pointwise version of regular strong limit. These properties will be
*proved* from the measure, rather than assumed for the final theorem. -/
structure Large (s : O) : Prop extends Initial s where
  regular : ∀ d, d < s → ∀ f : Iio d → Iio s, ∃ z, z < s ∧ ∀ i, (f i).val < z
  strong : ∀ d, d < s → #(Set (Iio d)) < width s

variable {s : O}

/-- A small type can be indexed by a proper initial segment. -/
theorem segment {ι : Type u} (h : #ι < width s) : ∃ d, d < s ∧ #ι = width d := by
  let r : O → O → Prop := (· < ·)
  have ht : (#ι).ord < Ordinal.typein r s := by
    apply (ord_lt_ord.mpr h).trans_le
    rw [ord_le,Ordinal.card_typein]
    exact le_rfl
  obtain ⟨d,hd⟩ := Ordinal.typein_surj r (ht.trans (Ordinal.typein_lt_type r s))
  have hds : d < s := (Ordinal.typein_lt_typein r).mp (hd.trans_lt ht)
  exact ⟨d,hds,by
    have e := congrArg Ordinal.card hd
    rw [Ordinal.card_typein,card_ord] at e
    exact e.symm⟩

theorem Large.bound (h : Large s) {ι : Type u} (hi : #ι < width s) (f : ι → O)
    (hf : ∀ i, f i < s) : ∃ z, z < s ∧ ∀ i, f i < z := by
  obtain ⟨d,hd,eq⟩ := segment hi
  obtain ⟨e⟩ := Cardinal.eq.mp eq
  obtain ⟨z,hz,hlt⟩ := h.regular d hd (fun a => ⟨f (e.symm a),hf _⟩)
  refine ⟨z,hz,fun i => ?_⟩
  simpa using hlt (e i)

theorem Large.next (h : Large s) {a : O} (ha : a < s) : ∃ b, b < s ∧ a < b := by
  obtain ⟨z,hz,h'⟩ := h.bound (ι:=PUnit.{u+1})
    (by rw [mk_punit]; exact one_lt_aleph0.trans h.unct) (fun _ => a) (fun _ => ha)
  exact ⟨z,hz,h' PUnit.unit⟩

theorem Large.pow (h : Large s) {ι : Type u} (hi : #ι < width s) :
    #(Set ι) < width s := by
  obtain ⟨d,hd,eq⟩ := segment hi
  simpa only [mk_set,eq,width] using h.strong d hd

theorem Large.union (h : Large s) {ι α : Type u} {U : ι → Set α} (hi : #ι < width s)
    (hu : ∀ i, #(U i) < width s) : #(⋃ i, U i) < width s := by
  choose d hd he using fun i => segment (hu i)
  obtain ⟨z,hz,hlt⟩ := h.bound hi d hd
  refine (mk_iUnion_le U).trans_lt (mul_lt_of_lt h.unct.le hi ?_)
  refine lt_of_le_of_lt (ciSup_le' fun i => ?_) (h.init z hz)
  rw [he i]
  exact mk_le_mk_of_subset (Iio_subset_Iio (hlt i).le)

theorem Large.union_le (h : Large s) {ι α : Type u} {U : ι → Set α} (hi : #ι ≤ width s)
    (hu : ∀ i, #(U i) ≤ width s) : #(⋃ i, U i) ≤ width s :=
  (mk_iUnion_le U).trans (mul_le_of_le h.unct.le hi (ciSup_le' hu))

end ThreeHuge
