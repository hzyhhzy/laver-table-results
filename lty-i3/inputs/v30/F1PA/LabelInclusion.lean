import F1PA.LabelMirror
/-! §17. An elementary inclusion of ordinary label segments gives a
transitive copy of the old set model inside the new one. -/
namespace F1PA.Labels
open F1PA.Reading
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 6500
variable {X Y M : Type} {x y z a b c d u v s t p q w : X}

namespace Board
variable {B : Board X} {C : Board Y} {f : X → Y}

/-- The last condition is a unary row comprehension on an old row,
using one new label as a parameter. -/
structure Inclusion (B : Board X) (C : Board Y) (f : X → Y) : Prop where
  small : B.Rich
  big : C.Rich
  elem : B.Elementary C f B.child C.child
  transitive : ∀ x y, C.child y (f x) → ∃ z, y = f z
  whole : ∃ t, C.Exact t (fun u => ∃ x, u = f x)
  trace : ∀ x y, ∃ t, B.Exact t (fun u => B.child u x ∧ C.Member (f u) y)

def Old (B : Board X) (f : X → Y) (y : Y) := ∃ x, B.W x ∧ y = f x

namespace Inclusion
variable (I : Inclusion B C f)
include I

theorem representative {v : Y} (p : B.W x) (h : C.Member v (f x)) :
    ∃ u, B.child u x ∧ B.W u ∧ C.Sim v (f u) := by
  obtain ⟨y,r,s⟩ := h
  obtain ⟨u,rfl⟩ := I.transitive x y r
  have d := (I.elem.extra _ _).mpr r
  exact ⟨u,d,I.small.hereditary p d,s⟩

/-- The row itself need not consist of literal images up to equality of
sets. We first obtain literal images as labels by cutting with W. -/
theorem universe_row : ∃ t, C.W t ∧ C.Exact t (B.Old f) := by
  obtain ⟨s,r⟩ := I.whole
  obtain ⟨t,k⟩ := I.big.cut s _ C.w_formula
  refine ⟨t,good (fun u h => ((k u).mp h).2),fun u => (k u).trans ?_⟩
  change C.child u s ∧ C.W u ↔ _
  rw [r u]
  constructor
  · rintro ⟨⟨x,rfl⟩,w⟩
    exact ⟨x,(I.elem.well x).mpr w,rfl⟩
  rintro ⟨x,w,rfl⟩
  exact ⟨⟨x,rfl⟩,(I.elem.well x).mp w⟩

theorem universe_set : ∃ t, C.W t ∧ ∀ u,
    C.Member u t ↔ ∃ x, B.W x ∧ C.Sim u (f x) := by
  obtain ⟨t,w,d⟩ := I.universe_row
  refine ⟨t,w,fun u => ⟨?_,?_⟩⟩
  · rintro ⟨v,k,e⟩
    obtain ⟨x,p,rfl⟩ := (d _).mp k
    exact ⟨x,p,e⟩
  rintro ⟨x,p,e⟩
  exact ⟨_,(d _).mpr ⟨x,p,rfl⟩,e⟩

/-- A new subset of an old set has an old representative. Only the
trace on actual children must be formed in the old segment. -/
theorem subset_old {y : Y} (p : B.W x) (r : C.Subset y (f x)) :
    ∃ t, B.W t ∧ C.Sim y (f t) := by
  obtain ⟨t,k⟩ := I.trace x y
  have wt : B.W t := good fun u v => I.small.hereditary p ((k _).mp v).1
  refine ⟨t,wt,I.big.ext ?_⟩
  intro z
  constructor
  · intro w
    obtain ⟨u,e,_,g⟩ := I.representative p (r z w)
    have h := (k u).mpr ⟨e,I.big.congr g (I.big.refl _) w⟩
    exact ⟨_,(I.elem.extra _ _).mp h,g⟩
  intro m
  obtain ⟨u,e,_,g⟩ := I.representative wt m
  exact I.big.congr (I.big.symm g) (I.big.refl _) ((k u).mp e).2

theorem power (p : B.W x) : B.HasPower x := by
  apply (I.elem.power x).mpr
  obtain ⟨s,w,r⟩ := I.universe_row
  have d : C.unary (fun u => C.Subset u (f x)) := by
    unfold unary Subset Member Sim Bisim Matches rel
    row_formula
  obtain ⟨t,k⟩ := I.big.cut s _ d
  refine ⟨t,good (fun u h => I.big.hereditary w ((k u).mp h).1),fun z _ => ⟨?_,?_⟩⟩
  · rintro ⟨u,h,e⟩ v m
    exact ((k _).mp h).2 v (I.big.congr (I.big.refl _) e m)
  intro m
  obtain ⟨a,g,e⟩ := I.subset_old p m
  refine ⟨_,(k (f a)).mpr ⟨(r _).mpr ⟨a,g,rfl⟩,?_⟩,e⟩
  exact fun v h => m _ (I.big.congr (I.big.refl _) (I.big.symm e) h)

end Inclusion
end Board

end
end F1PA.Labels

