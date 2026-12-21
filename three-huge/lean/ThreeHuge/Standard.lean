import ThreeHuge.Conclusion

/-! The usual measure hypothesis on the powerset of the last cardinal.
The order line used internally and its two extra coordinates are constructed
in this file. The statement of H3 uses none of that infrastructure. -/
noncomputable section
open Cardinal Set Ordinal
open scoped Classical
namespace ThreeHuge
universe u
variable {κ μ ν τ : Cardinal.{u}}

/-- The initial ordinal of τ, as a type in the same universe. -/
abbrev Points (τ : Cardinal.{u}) := τ.ord.ToType

/-- The subset of τ consisting of the positions strictly below ξ. -/
def below (τ ξ : Cardinal.{u}) : Set (Points τ) :=
  {x | typein ((· < ·) : Points τ → Points τ → Prop) x < ξ.ord}

/-- The exact measure assumptions. U is an ultrafilter on the index set P(τ).
Here x ranges over subsets of τ. -/
structure ThreeHugeMeasure (κ μ ν τ : Cardinal.{u}) (U : Ultra (Set (Points τ))) : Prop where
  uncountable : ℵ₀ < κ
  one : κ < μ
  two : μ < ν
  three : ν < τ
  complete : ∀ (α : Type u), #α < κ →
    ∀ A : α → Set (Set (Points τ)), (∀ i, U.many (A i)) → U.many fun x => ∀ i, x ∈ A i
  fine : ∀ i : Points τ, U.many fun x => i ∈ x
  normal : ∀ A : Points τ → Set (Set (Points τ)), (∀ i, U.many (A i)) →
    U.many fun x => ∀ i ∈ x, x ∈ A i
  types : U.many fun x =>
    typeLT ↥(x ∩ below τ μ) = κ.ord ∧
    typeLT ↥(x ∩ below τ ν) = μ.ord ∧
    typeLT ↥x = ν.ord

/-- There exists a 3-huge cardinal, with the normal fine measure convention. -/
def H3 : Prop := ∃ κ μ ν τ : Cardinal.{u}, ∃ U, ThreeHugeMeasure κ μ ν τ U

namespace Standard
variable {O : Type u} [LinearOrder O] [WellFoundedLT O]

def pos (x : O) := typein ((· < ·) : O → O → Prop) x

theorem pos_lt {x y : O} : pos x < pos y ↔ x < y := typein_lt_typein _

theorem card_pos (x : O) : (pos x).card = width x := rfl

theorem initial {x : O} (hx : pos x = κ.ord) (hc : ℵ₀ < κ) : Initial x := by
  have eq : width x = κ := by rw [← card_pos, hx,card_ord]
  refine ⟨hc.trans_eq eq.symm,fun i hi => ?_⟩
  rw [eq,← card_pos,← lt_ord,← hx]; exact pos_lt.mpr hi

theorem point {x : O} (h : κ.ord < pos x) : ∃ y, y < x ∧ pos y = κ.ord := by
  obtain ⟨y,hy⟩ := typein_surj ((· < ·) : O → O → Prop)
    (h.trans (typein_lt_type _ x))
  exact ⟨y,pos_lt.mp (hy.trans_lt h),hy⟩

theorem typed {B : Set O} {x : O} (ht : typeLT ↥B = pos x) : HasType B x := by
  have he : typeLT ↥(Iio x) = typeLT ↥B := ht.symm
  obtain ⟨e⟩ := type_eq.mp he
  exact ⟨OrderIso.ofRelIsoLT e⟩

theorem image_type {A : Type u} [LinearOrder A] [WellFoundedLT A] (e : A → O)
    (he : StrictMono e) (B : Set A) : typeLT ↥(e '' B) = typeLT ↥B := by
  let f : B → ↥(e '' B) := fun x => ⟨e x.val,x.val,x.property,rfl⟩
  have hf : Function.Bijective f := by
    constructor
    · intro x y h
      exact Subtype.ext (he.injective (congrArg Subtype.val h))
    · rintro ⟨y,x,hx,rfl⟩
      exact ⟨⟨x,hx⟩,rfl⟩
  let g : ↥B ≃o ↥(e '' B) :=
    ⟨Equiv.ofBijective f hf,fun {_ _} => he.le_iff_le⟩
  exact (g.toRelIsoLT.ordinalType_congr).symm

theorem line {s : O} (hs : pos s = τ.ord) :
    ∃ e : Points τ → O, StrictMono e ∧ range e = Iio s ∧
      ∀ i, pos (e i) = pos i := by
  have h : typeLT (Points τ) = typeLT ↥(Iio s) := (type_toType _).trans hs.symm
  obtain ⟨f⟩ := type_eq.mp h
  let g : Points τ ≃o ↥(Iio s) := OrderIso.ofRelIsoLT f
  let e : Points τ → O := fun i => (g i).val
  have he : StrictMono e := fun _ _ hi => g.strictMono hi
  have hr : range e = Iio s := by
    ext y
    constructor
    · rintro ⟨i,rfl⟩; exact (g i).property
    · intro h
      exact ⟨g.symm ⟨y,h⟩,congrArg Subtype.val (g.apply_symm_apply ⟨y,h⟩)⟩
  refine ⟨e,he,hr,?_⟩
  intro i
  have eq : e '' (Iio i) = Iio (e i) := by
    ext y
    constructor
    · rintro ⟨k,hk,rfl⟩; exact he hk
    · intro hy
      have hmem : y ∈ range e := by
        rw [hr]; exact (show y < e i from hy).trans (g i).property
      obtain ⟨k,rfl⟩ := hmem
      exact ⟨k,he.lt_iff_lt.mp hy,rfl⟩
  have z := image_type e he (Iio i)
  rw [eq] at z
  exact z


variable {U : Ultra (Set (Points τ))}

theorem on_line [OrderBot O] [OrderTop O] {s : O} (hs : pos s = τ.ord)
    (ls : Tree.Last s) (v : ThreeHugeMeasure κ μ ν τ U) : ∃ n, Q5 n := by
  obtain ⟨e,he,er,ep⟩ := line hs
  obtain ⟨m,ms,hm⟩ := point ((ord_lt_ord.mpr v.three).trans_eq hs.symm)
  obtain ⟨l,lm,hl⟩ := point ((ord_lt_ord.mpr v.two).trans_eq hm.symm)
  obtain ⟨k,kl,hk⟩ := point ((ord_lt_ord.mpr v.one).trans_eq hl.symm)
  let D : Set (Points τ) → Set O := fun x => e '' x
  have cut (x : Set (Points τ)) {ξ : Cardinal.{u}} {z : O} (hz : pos z = ξ.ord) :
      D x ∩ Iio z = e '' (x ∩ below τ ξ) := by
    ext a
    constructor
    · rintro ⟨⟨i,hi,rfl⟩,lt⟩
      exact ⟨i,⟨hi,(ep i).symm.trans_lt ((pos_lt.mpr lt).trans_eq hz)⟩,rfl⟩
    · rintro ⟨i,⟨hi,hlt⟩,rfl⟩
      exact ⟨⟨i,hi,rfl⟩,pos_lt.mp ((ep i).trans_lt (hlt.trans_eq hz.symm))⟩
  have normal : Normal U (Iio s) D := by
    refine ⟨fun x a hx => ?_,?_,?_⟩
    · rw [← er]
      exact Set.image_subset_range _ _ hx
    · intro a ha
      rw [← er] at ha
      obtain ⟨i,rfl⟩ := ha
      exact U.mono (v.fine i) fun x hx => ⟨i,hx,rfl⟩
    · intro F h
      have t := v.normal (fun i => {x | F x (e i)})
        (fun i => h _ (by rw [← er]; exact mem_range_self i))
      apply U.mono t
      rintro x hx _ ⟨i,hi,rfl⟩
      exact hx i hi
  have u := initial hk v.uncountable
  have v₂ := v.uncountable.trans v.one
  have v₃ := v₂.trans v.two
  have hv : Huge U D k l m s := by
    refine ⟨u,initial hl v₂,initial hm v₃,initial hs (v₃.trans v.three),
      kl,lm,ms,ls,normal,?_,?_⟩
    · intro d hd A h
      have hd' := u.init d hd
      rw [← card_pos k,hk,card_ord] at hd'
      exact v.complete _ hd' A h
    · apply U.mono v.types
      rintro x ⟨e₁,e₂,e₃⟩
      refine ⟨typed ?_,typed ?_,typed ?_⟩
      · rw [cut x hl,image_type e he, e₁,hk]
      · rw [cut x hm,image_type e he, e₂,hl]
      · exact (image_type e he x).trans (e₃.trans hm.symm)
  exact hv.q5
end Standard

theorem q5_of_three_huge_measure {U : Ultra (Set (Points τ))}
    (v : ThreeHugeMeasure κ μ ν τ U) : ∃ n, Q5 n := by
  let o := Order.succ τ.ord
  let O := (Order.succ o).ToType
  have ht : o < typeLT O := by rw [type_toType]; exact Order.lt_succ _
  let t : O := enum ((· < ·) : O → O → Prop) ⟨o,ht⟩
  have top : ∀ a : O, a ≤ t := fun a => le_enum_succ a
  have e : Standard.pos t = o := typein_enum _ _
  letI : OrderTop O := { top := t, le_top := top }
  letI : Nonempty O := ⟨t⟩
  letI : OrderBot O := WellFoundedLT.toOrderBot O
  obtain ⟨s,st,hs⟩ := Standard.point (κ:=τ) ((Order.lt_succ τ.ord).trans_eq e.symm)
  refine Standard.on_line hs ⟨st,?_⟩ v
  intro z hz
  have h : Standard.pos z < Order.succ τ.ord :=
    (Standard.pos_lt.mpr (show z < t from hz)).trans_eq e
  exact le_of_not_gt fun l => (Order.lt_succ_iff.mp h).not_gt
    (hs.symm.trans_lt (Standard.pos_lt.mpr l))

/-- A 3-huge cardinal suffices for the existence of q(5). -/
theorem q5_of_H3 (h : H3.{u}) : ∃ n, Q5 n := by
  obtain ⟨_,_,_,_,_,v⟩ := h
  exact q5_of_three_huge_measure v

#print axioms ThreeHuge.q5_of_H3
end ThreeHuge
