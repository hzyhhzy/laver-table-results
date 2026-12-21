import SuperReflect

/-! # A proper class of super-2-huge cardinals

For a fixed critical point, unboundedness of second images and
unboundedness of first images are equivalent. All quantification is
over the current set universe. The measure convention is Pair.
-/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical
open Cardinal Ordinal ThreeHuge ThreeHuge.Standard Set
universe u v w
namespace Q5Bounds.Targets

variable {κ μ ρ τ : Cardinal.{u}}

/-- Two different second images above the same first image already give
arbitrarily high first images *below* the larger of the two second images. -/
theorem Pair.repeatTarget (p : Pair κ μ τ) (q : Pair κ μ ρ) (h : ρ < τ)
    {β : Ordinal.{u}} (hβ : β < τ.ord) :
    ∃ m t : Cardinal.{u}, β < m.ord ∧ t < τ ∧ Pair κ m t := by
  let O := (Order.succ τ.ord).ToType
  have ht : τ.ord < typeLT O := by rw [type_toType]; exact Order.lt_succ _
  let s : O := enum ((· < ·) : O → O → Prop) ⟨τ.ord,ht⟩
  have hs : pos s = τ.ord := typein_enum _ _
  letI : OrderTop O := { top := s, le_top := fun a => le_enum_succ a }
  letI : Nonempty O := ⟨s⟩
  letI : OrderBot O := WellFoundedLT.toOrderBot O
  obtain ⟨l,_,hl⟩ := point ((ord_lt_ord.mpr p.two).trans_eq hs.symm)
  obtain ⟨k,_,hk⟩ := point ((ord_lt_ord.mpr p.one).trans_eq hl.symm)
  obtain ⟨w,hw,pw⟩ := point ((ord_lt_ord.mpr h).trans_eq hs.symm)
  obtain ⟨_,_,v⟩ := p.duo hk hl hs
  obtain ⟨_,_,u⟩ := q.duo hk hl pw
  obtain ⟨b,hb⟩ := typein_surj ((· < ·) : O → O → Prop) (hβ.trans ht)
  change pos b = β at hb
  have bs := pos_lt.mp (hb.trans_lt (hβ.trans_eq hs.symm))
  obtain ⟨y,_,d,ds,by',test⟩ := v.cofinal hw u.spot b bs
  obtain ⟨_,m⟩ := test.duo v.first
  have kt : width k = κ := by rw [← card_pos k,hk,card_ord]
  refine ⟨width y,width d,?_,?_,kt ▸ m.pair⟩
  · exact hb.symm.trans_lt ((pos_lt.mpr by').trans_eq (initOrd m.second))
  · exact ord_lt_ord.mp ((initOrd m.last).symm.trans_lt ((pos_lt.mpr ds).trans_eq hs))

/-- A set of possible first images cannot carry unbounded second images:
choose one witness from every nonempty fibre, then surpass all of them. -/
theorem Last.first (p : Last κ) : First κ := by
  intro β
  let I := (Order.succ β).ToType
  have select : ∀ i : I, ∃ w : Cardinal.{u},
      (∃ t, Pair κ (pos i).card t) → Pair κ (pos i).card w := by
    intro i
    by_cases h : ∃ t, Pair κ (pos i).card t
    · exact ⟨h.choose,fun _ => h.choose_spec⟩
    exact ⟨0,fun a => (h a).elim⟩
  choose f hf using select
  obtain ⟨l,t,h,pair⟩ := p (max β (⨆ i : I, (f i).ord))
  have bt : β < t.ord := (le_max_left _ _).trans_lt h
  by_cases bl : β < l.ord
  · exact ⟨l,t,bl,pair⟩
  have lt : l.ord < typeLT I := by
    rw [type_toType]
    exact Order.lt_succ_iff.mpr (le_of_not_gt bl)
  obtain ⟨i,hi⟩ := typein_surj ((· < ·) : I → I → Prop) lt
  change pos i = l.ord at hi
  have prev : Pair κ l (f i) := by
    have e := hf i
    rw [hi,card_ord] at e
    exact e ⟨t,pair⟩
  have ft : f i < t := ord_lt_ord.mp
    ((Ordinal.le_iSup (fun i => (f i).ord) i).trans_lt ((le_max_right _ _).trans_lt h))
  obtain ⟨m,w,bm,_,u⟩ := pair.repeatTarget prev ft bt
  exact ⟨m,w,bm,u⟩

theorem first_iff_last (κ : Cardinal.{u}) : First κ ↔ Last κ :=
  ⟨First.last,Last.first⟩

theorem many_iff_last : ManyFirst.{u} ↔ ManyLast.{u} := by
  constructor
  · intro h α
    obtain ⟨κ,hκ,p⟩ := h α
    exact ⟨κ,hκ,p.last⟩
  intro h α
  obtain ⟨κ,hκ,p⟩ := h α
  exact ⟨κ,hκ,p.first⟩

#print axioms first_iff_last
#print axioms many_iff_last
end Q5Bounds.Targets

namespace Q5Bounds.StandardReading
open Targets Q5.Lower

theorem super_models_iff : Models V.{u} ZFCsuperTwo ↔ ManyFirst.{u} :=
  super_models_last.trans many_iff_last.symm

#print axioms super_models_iff
end Q5Bounds.StandardReading
