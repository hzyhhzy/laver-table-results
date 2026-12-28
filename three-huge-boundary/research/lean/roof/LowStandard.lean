import LowMeasure

/-! A normal fine measure with a variable last order type. -/
noncomputable section
open Cardinal Set Ordinal
open scoped Classical
namespace ThreeHuge.Slice
universe u
variable {κ μ ν ρ τ : Cardinal.{u}}

/-- At the last coordinate require only that the upper ordinal is
regular strong limit and that the specified cut is within reach.
The last order type may be strictly below the third iterate. -/
structure PartialMeasure (r : Target) (κ μ ν ρ τ : Cardinal.{u}) (U : Ultra (Set (Points τ))) : Prop where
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
  regular : ∀ (α : Type u), #α < τ → ∀ f : α → Points τ, ∃ z, ∀ i, f i < z
  strong : ∀ (α : Type u), #α < τ → #(Set α) < τ
  types : U.many fun x =>
    typeLT ↥(x ∩ below τ μ) = κ.ord ∧
    typeLT ↥(x ∩ below τ ν) = μ.ord ∧
    typeLT ↥(x ∩ below τ ρ) = ν.ord ∧
    ∃ k t : Points τ, Standard.pos k = κ.ord ∧ Standard.pos t = typeLT ↥x ∧
      ν.ord < Standard.pos t ∧ Standard.pos t ≤ ρ.ord ∧ Reaches r x k t

def Hyp (r : Target) : Prop := ∃ κ μ ν ρ τ : Cardinal.{u}, ∃ U, PartialMeasure r κ μ ν ρ τ U

open Standard
variable {O : Type u} [LinearOrder O] [WellFoundedLT O] {r : Target}
variable {U : Ultra (Set (Points τ))}

theorem on_line [OrderBot O] [OrderTop O] {s : O} (hs : pos s = τ.ord)
    (ls : Tree.Last s) (v : PartialMeasure r κ μ ν ρ τ U) : ∃ a : Tree O, Tree.CutData a r := by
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
  have i := initial hs (v₄.trans v.four)
  have sizes (z : O) (hz : z < s) : #(Iio z) < τ := by
    have b := i.init z hz
    rwa [←card_pos s,hs,card_ord] at b
  have big : Large s := by
    refine ⟨i,?_,?_⟩
    · intro z hz f
      have cov (x : Iio z) : ∃ y, e y = (f x).val := by
        change (f x).val ∈ range e
        rw [er];exact (f x).property
      choose g hg using cov
      obtain ⟨b,hb⟩ := v.regular _ (sizes _ hz) g
      refine ⟨e b,?_,fun j => (hg j).symm.trans_lt (he (hb j))⟩
      change e b ∈ Iio s;rw [←er];exact mem_range_self b
    · intro z hz
      rw [←card_pos s,hs,card_ord]
      exact v.strong _ (sizes _ hz)
  have hv : Tree.WindowMeasure U D k l w m s r := by
    refine ⟨big,kl,lw,wm,ms,ls,normal,?_,?_⟩
    · intro d hd A h
      have hd' := u.init d hd
      rw [← card_pos k,hk,card_ord] at hd'
      exact v.complete _ hd' A h
    · apply U.mono v.types
      rintro x ⟨e₁,e₂,e₃,a,t,ka,ta,wt,tm,reach⟩
      have ke : e a = k := by
        have z := (ep a).trans (ka.trans hk.symm)
        exact le_antisymm (le_of_not_gt (fun h => (pos_lt.mpr h).ne z.symm))
          (le_of_not_gt (fun h => (pos_lt.mpr h).ne z))
      refine ⟨e t,⟨typed ?_,typed ?_,typed ?_,typed ?_,?_,?_⟩,?_⟩
      · rw [cut x hl,image_type e he,e₁,hk]
      · rw [cut x hw,image_type e he,e₂,hl]
      · rw [cut x hm,image_type e he,e₃,hw]
      · exact (image_type e he x).trans (ta.symm.trans (ep t).symm)
      · exact pos_lt.mp (hw.trans_lt (wt.trans_eq (ep t).symm))
      · exact le_of_not_gt (fun h => tm.not_gt (hm.symm.trans_lt ((pos_lt.mpr h).trans_eq (ep t))))
      · rw [←ke];exact liftTarget he ep er reach
  exact hv.produce

theorem Hyp.suffices {goal : Prop} (h : Hyp.{u} r) (b : ∀ {O : Type u} [LinearOrder O]
    [OrderTop O] [OrderBot O] [WellFoundedLT O] {a : Tree O}, Tree.CutData a r → goal) : goal := by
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
  obtain ⟨a,ha⟩ := on_line hs ls v
  exact b ha

#print axioms Hyp.suffices
end ThreeHuge.Slice
