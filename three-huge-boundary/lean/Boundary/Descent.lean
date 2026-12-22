import Boundary.Levels

noncomputable section
open Cardinal Set Ordinal
open scoped Classical
set_option linter.unusedSectionVars false
namespace ThreeHuge.Descent
open Standard Almost
universe u
variable {κ μ ν τ : Cardinal.{u}} {U : Ultra (Set (Points τ))}


theorem ordinal_of_initial {α : Type u} [LinearOrder α] [WellFoundedLT α]
    {b : α} (h : Initial b) : pos b = (width b).ord := by
  refine le_antisymm (le_of_not_gt ?_) (ord_card_le (pos b))
  intro lt
  obtain ⟨z,e⟩ := typein_surj ((· < ·) : α → α → Prop)
    (lt.trans (typein_lt_type _ b))
  change pos z = (width b).ord at e
  have small := h.init z (pos_lt.mp (e.trans_lt lt))
  exact small.ne (by rw [← card_pos z,e,card_ord])

namespace Collapse
variable (C : Collapse κ μ ν τ U)

/-- A single large set of seeds gives all the clauses of the tower
simultaneously. The final ordinal in the reflected tower is ν. -/
theorem descend {k l m : Points τ}
    (hk : pos k = κ.ord) (hl : pos l = μ.ord) (hm : pos m = ν.ord) :
    U.many fun x =>
      AlmostThreeHugeMeasure (width (C.p x k)) κ μ ν (C.filterAt x) := by
  have kl : k < l := pos_lt.mp (hk.trans_lt ((ord_lt_ord.mpr C.v.one).trans_eq hl.symm))
  have f := U.both (C.smaller hk) (U.both (C.ordered kl) (C.stages hl hm))
  have g := U.both C.coherent (U.both (C.complete hk) (U.both C.fine C.diagonal))
  have h := U.both (C.types hk hl hm) (U.both (C.size hl hm) (C.catchUp hl hm))
  apply U.mono₃ f g h
  rintro x ⟨init,lt,t,_⟩ ⟨c,a,b,d⟩ ⟨ty,size,catchUp⟩
  have tiny : width (C.p x k) < κ := by
    have q := (initial t C.v.uncountable).init _ lt
    rwa [← card_pos (C.p x l),t,card_ord] at q
  refine ⟨c,init.unct,tiny,C.v.one,C.v.two,(four_inaccessible C.v).2.2.1,
    a,b,d,?_,size,catchUp⟩
  rw [← ordinal_of_initial init]
  exact ty

end Collapse
end ThreeHuge.Descent

namespace ThreeHuge
open Descent Standard Almost
universe u
variable {κ μ ν τ : Cardinal.{u}} {U : Ultra (Set (Points τ))}

/-- The critical points of these lower towers are unbounded in κ.
The three upper parameters are exactly κ, μ and ν. -/
theorem ThreeHugeMeasure.lower_towers (v : ThreeHugeMeasure κ μ ν τ U) :
    τ.IsInaccessible ∧ ∀ ξ : Cardinal.{u}, ξ < κ →
      ∃ δ, ξ < δ ∧ δ < κ ∧ ∃ W, AlmostThreeHugeMeasure δ κ μ ν W := by
  obtain ⟨C⟩ := exists_collapse v
  obtain ⟨m,hm⟩ := typein_surj ((· < ·) : Points τ → Points τ → Prop)
    ((ord_lt_ord.mpr v.three).trans_eq (type_toType _).symm)
  obtain ⟨l,_,hl⟩ := point ((ord_lt_ord.mpr v.two).trans_eq hm.symm)
  obtain ⟨k,_,hk⟩ := point ((ord_lt_ord.mpr v.one).trans_eq hl.symm)
  refine ⟨inaccessible_of_measure v,fun ξ hx => ?_⟩
  obtain ⟨i,hi,ei⟩ := point ((ord_lt_ord.mpr hx).trans_eq hk.symm)
  obtain ⟨x,t,init,eq,lt⟩ := U.together (C.descend hk hl hm)
    (U.both (C.smaller hk) (U.both (C.p_fixes hk hi) (C.ordered hi)))
  have b := init.init _ lt
  rw [← card_pos (C.p x i),eq,ei,card_ord] at b
  exact ⟨_,b,t.one,_,t⟩

/-- A lower tower whose full parameter list is bounded by an inaccessible
cardinal. Only the set-sized tower statement is used by the q(5) proof. -/
theorem H3_implies_bounded_AH3 (h : H3.{u}) :
    ∃ δ κ μ ν τ : Cardinal.{u}, τ.IsInaccessible ∧ ν < τ ∧
      ∃ W, AlmostThreeHugeMeasure δ κ μ ν W := by
  obtain ⟨κ,μ,ν,τ,U,v⟩ := h
  obtain ⟨r,f⟩ := v.lower_towers
  obtain ⟨δ,_,_,w⟩ := f _ v.uncountable
  exact ⟨δ,κ,μ,ν,τ,r,v.three,w⟩

#print axioms ThreeHugeMeasure.lower_towers
#print axioms H3_implies_bounded_AH3
end ThreeHuge
