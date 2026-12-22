import ThreeHuge.Standard
import Rich.Height

/-! The usual measure hypothesis on the powerset of the last cardinal.
The order line used internally and its two extra coordinates are constructed
in this file. The statement of H4 uses none of that infrastructure. -/
noncomputable section
open Cardinal Set Ordinal
open scoped Classical
namespace ThreeHuge
universe u
variable {κ μ ν ρ τ : Cardinal.{u}}
/-- The exact measure assumptions. U is an ultrafilter on the index set P(τ).
Here x ranges over subsets of τ. -/
structure FourHugeMeasure (κ μ ν ρ τ : Cardinal.{u}) (U : Ultra (Set (Points τ))) : Prop where
  uncountable : ℵ₀ < κ
  one : κ < μ
  two : μ < ν
  three : ν < ρ
  four : ρ < τ
  complete : ∀ (α : Type u), #α < κ →
    ∀ A : α → Set (Set (Points τ)), (∀ i, U.many (A i)) → U.many fun x => ∀ i, x ∈ A i
  fine : ∀ i : Points τ, U.many fun x => i ∈ x
  normal : ∀ A : Points τ → Set (Set (Points τ)), (∀ i, U.many (A i)) →
    U.many fun x => ∀ i ∈ x, x ∈ A i
  types : U.many fun x =>
    typeLT ↥(x ∩ below τ μ) = κ.ord ∧
    typeLT ↥(x ∩ below τ ν) = μ.ord ∧
    typeLT ↥(x ∩ below τ ρ) = ν.ord ∧
    typeLT ↥x = ρ.ord

/-- There exists a 4-huge cardinal, with the normal fine measure convention. -/
def H4 : Prop := ∃ κ μ ν ρ τ : Cardinal.{u}, ∃ U, FourHugeMeasure κ μ ν ρ τ U

namespace Standard
variable {O : Type u} [LinearOrder O] [WellFoundedLT O]


variable {U : Ultra (Set (Points τ))}

theorem on_line4 [OrderBot O] [OrderTop O] {s : O} (hs : pos s = τ.ord)
    (ls : Tree.Last s) (v : FourHugeMeasure κ μ ν ρ τ U) : ∃ a : Tree O, Tree.Room a := by
  obtain ⟨e,he,er,ep⟩ := line hs
  obtain ⟨m,ms,hm⟩ := point ((ord_lt_ord.mpr v.four).trans_eq hs.symm)
  obtain ⟨w,wm,hw⟩ := point ((ord_lt_ord.mpr v.three).trans_eq hm.symm)
  obtain ⟨l,lw,hl⟩ := point ((ord_lt_ord.mpr v.two).trans_eq hw.symm)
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
  have v₄ := v₃.trans v.three
  have hv : Huge4 U D k l w m s := by
    refine ⟨u,initial hl v₂,initial hw v₃,initial hm v₄,initial hs (v₄.trans v.four),
      kl,lw,wm,ms,ls,normal,?_,?_⟩
    · intro d hd A h
      have hd' := u.init d hd
      rw [← card_pos k,hk,card_ord] at hd'
      exact v.complete _ hd' A h
    · apply U.mono v.types
      rintro x ⟨e₁,e₂,e₃,e₄⟩
      refine ⟨typed ?_,typed ?_,typed ?_,typed ?_⟩
      · rw [cut x hl,image_type e he, e₁,hk]
      · rw [cut x hw,image_type e he, e₂,hl]
      · rw [cut x hm,image_type e he, e₃,hw]
      · exact (image_type e he x).trans (e₄.trans hm.symm)
  exact Tree.generator4 hv
end Standard

theorem H4.suffices {goal : Prop} (h : H4.{u}) (b : ∀ {O : Type u} [LinearOrder O]
    [OrderTop O] [OrderBot O] [WellFoundedLT O] {a : Tree O}, Tree.Room a → goal) : goal := by
  obtain ⟨κ,μ,ν,ρ,τ,U,v⟩ := h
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
  have ls : Tree.Last s := by
    refine ⟨st,?_⟩
    intro z hz
    have h : Standard.pos z < Order.succ τ.ord :=
      (Standard.pos_lt.mpr (show z < t from hz)).trans_eq e
    exact le_of_not_gt fun l => (Order.lt_succ_iff.mp h).not_gt
      (hs.symm.trans_lt (Standard.pos_lt.mpr l))
  obtain ⟨a,ha⟩ := Standard.on_line4 hs ls v
  exact b ha
#print axioms H4.suffices
end ThreeHuge
