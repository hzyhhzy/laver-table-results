import Almost.Regularity

noncomputable section
open Cardinal Set
open scoped Classical
set_option linter.unusedSectionVars false
namespace ThreeHuge.Almost
universe u


open Ordinal Standard
variable {κ μ ν τ : Cardinal.{u}} {O : Type u} [LinearOrder O] [WellFoundedLT O]

theorem inaccessible_of_large [OrderTop O] [OrderBot O] {s : O}
    (hs : pos s = τ.ord) (h : Large s) : τ.IsInaccessible := by
  have he : width s = τ := by rw [← card_pos,hs,card_ord]
  refine ⟨h.unct.trans_eq he,?_,?_⟩
  · have ty : typeLT ↥(Iio s) = τ.ord := hs
    rw [← ty,cof_type]
    apply Order.le_cof_iff.mpr
    intro y hy
    apply le_of_not_gt
    intro lt
    obtain ⟨z,hz,up⟩ := h.bound (lt.trans_eq he.symm)
      (fun i : y => i.val.val) (fun i => i.val.property)
    obtain ⟨i,hi,w⟩ := hy ⟨z,hz⟩
    exact (up ⟨i,hi⟩).not_ge w
  · intro x hx
    obtain ⟨d,hd,q⟩ := point ((ord_lt_ord.mpr hx).trans_eq hs.symm)
    have b := (h.strong _ hd).trans_eq he
    rw [mk_set] at b
    change 2 ^ width d < τ at b
    rw [← card_pos,q,card_ord] at b
    exact b

variable {U : Ultra (Set (Points τ))}

theorem inaccessible_on_line [OrderBot O] [OrderTop O] {s : O} (hs : pos s = τ.ord)
    (ls : Tree.Last s) (v : ThreeHugeMeasure κ μ ν τ U) :
    κ.IsInaccessible ∧ μ.IsInaccessible ∧ ν.IsInaccessible ∧ τ.IsInaccessible := by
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
  have g := (hv.normal.inside (hv.lm.trans hv.ms).le).reflect
    (U.mono hv.shape fun _ h => h.first) hv.critical_large hv.second
  have g' := (hv.normal.inside hv.ms.le).reflect (U.mono hv.shape fun _ h => h.second) g hv.third
  exact ⟨inaccessible_of_large hk hv.critical_large,inaccessible_of_large hl g,
    inaccessible_of_large hm g',inaccessible_of_large hs hv.large⟩

theorem four_inaccessible {U : Ultra (Set (Points τ))}
    (v : ThreeHugeMeasure κ μ ν τ U) :
    κ.IsInaccessible ∧ μ.IsInaccessible ∧ ν.IsInaccessible ∧ τ.IsInaccessible := by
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
  refine inaccessible_on_line hs ⟨st,?_⟩ v
  intro z hz
  have h : Standard.pos z < Order.succ τ.ord :=
    (Standard.pos_lt.mpr (show z < t from hz)).trans_eq e
  exact le_of_not_gt fun l => (Order.lt_succ_iff.mp h).not_gt
    (hs.symm.trans_lt (Standard.pos_lt.mpr l))

theorem inaccessible_of_measure (v : ThreeHugeMeasure κ μ ν τ U) : τ.IsInaccessible :=
  (four_inaccessible v).2.2.2

end ThreeHuge.Almost
