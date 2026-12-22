import Almost.Shapes
import Almost.Period

noncomputable section
open Cardinal Set
open scoped Classical
set_option linter.unusedSectionVars false
namespace ThreeHuge.Almost
universe u
variable {O : Type u} [LinearOrder O] [OrderTop O] [OrderBot O] [WellFoundedLT O]

open Ordinal Standard
variable {κ μ ν τ : Cardinal.{u}} {U : Points τ → Ultra (Set (Points τ))} {s : O}

theorem fromLine (hs : pos s = τ.ord) (ls : Tree.Last s)
    (v : AlmostThreeHugeMeasure κ μ ν τ U) : ∃ n, Q5 n := by
  obtain ⟨e,he,er,ep⟩ := line hs
  obtain ⟨m,ms,hm⟩ := point ((ord_lt_ord.mpr v.three).trans_eq hs.symm)
  obtain ⟨l,lm,hl⟩ := point ((ord_lt_ord.mpr v.two).trans_eq hm.symm)
  obtain ⟨k,kl,hk⟩ := point ((ord_lt_ord.mpr v.one).trans_eq hl.symm)
  haveI : Nonempty (Points τ) := by
    have q : m ∈ range e := by rw [er]; exact ms
    exact ⟨q.choose⟩
  obtain ⟨W,hW⟩ := v.toCoherent.glue
  let C : Chart κ μ ν U s := ⟨v,hs,e,he,er,ep,W,hW⟩
  have u := initial hk v.uncountable
  have shape := C.standardPart lm ms hk hl hm
  have cert : Tower C.seed := by
    refine ⟨k,l,m,kl,lm,ms,ls,u,C.pair kl lm ms hk hl hm,?_,
      C.H.mono shape (fun _ t => t.1),C.H.mono shape (fun _ t => t.2),
      C.smallAt hm,C.cofinal hm⟩
    intro i hi
    have h := u.init i hi
    rw [← card_pos k,hk,card_ord] at h
    exact C.complete h
  exact cert.q5

end ThreeHuge.Almost

namespace ThreeHuge
open Ordinal
universe u
variable {κ μ ν τ : Cardinal.{u}}

theorem q5_of_almost_three_huge_measure {U : Points τ → Ultra (Set (Points τ))}
    (v : AlmostThreeHugeMeasure κ μ ν τ U) : ∃ n, Q5 n := by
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
  refine Almost.fromLine hs ⟨st,?_⟩ v
  intro z hz
  have h : Standard.pos z < Order.succ τ.ord :=
    (Standard.pos_lt.mpr (show z < t from hz)).trans_eq e
  exact le_of_not_gt fun l => (Order.lt_succ_iff.mp h).not_gt
    (hs.symm.trans_lt (Standard.pos_lt.mpr l))

/-- An almost 3-huge cardinal suffices for the existence of q(5). -/
theorem q5_of_AH3 (h : AH3.{u}) : ∃ n, Q5 n := by
  obtain ⟨_,_,_,_,_,v⟩ := h
  exact q5_of_almost_three_huge_measure v

#print axioms ThreeHuge.q5_of_AH3
end ThreeHuge
