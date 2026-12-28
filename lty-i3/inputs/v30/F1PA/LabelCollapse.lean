import F1PA.LabelReplacement
/-! Passing from label rows to a membership structure. The map may be
totalized arbitrarily away from W. Every use below has a W proof. -/
namespace F1PA.Labels
open F1PA.Reading
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 6500
variable {X Y M : Type} {x y z a b c d u v s t p q w : X}

open F1PA.Sets (Empty Sub Pair Ind)
open Board

structure Collapse (B : Board X) (r : Y → Y → Prop) where
  toSet : X → Y
  onto : ∀ a, ∃ x, B.W x ∧ toSet x = a
  eq : ∀ {x y}, B.W x → B.W y → (toSet x = toSet y ↔ B.Sim x y)
  mem : ∀ {x y}, B.W x → B.W y → (r (toSet x) (toSet y) ↔ B.Member x y)

namespace Collapse
variable {B : Board X} {r : Y → Y → Prop}
variable (D : Collapse B r) (H : B.Rich)

theorem element {i : Y} (p : B.W x) (h : r i (D.toSet x)) :
    ∃ a, B.W a ∧ B.Member a x ∧ D.toSet a = i := by
  obtain ⟨a,e,rfl⟩ := D.onto i
  exact ⟨a,e,(D.mem e p).mp h,rfl⟩

include D H
theorem ext (i j : Y) (e : ∀ k, r k i ↔ r k j) : i = j := by
  obtain ⟨x,p,rfl⟩ := D.onto i
  obtain ⟨y,q,rfl⟩ := D.onto j
  exact (D.eq p q).mpr (H.simple_ext p q fun z w =>
    (D.mem w p).symm.trans ((e _).trans (D.mem w q)))

theorem empty (i : Y) : ∃ o, Empty r o := by
  obtain ⟨x,_,_⟩ := D.onto i
  obtain ⟨o,w,d⟩ := H.empty x
  refine ⟨D.toSet o,?_⟩
  intro j h
  obtain ⟨y,_,t,_⟩ := D.element w h
  exact d y t

theorem pair (i j : Y) : ∃ k, Pair r k i j := by
  obtain ⟨x,p,rfl⟩ := D.onto i
  obtain ⟨y,q,rfl⟩ := D.onto j
  obtain ⟨a,w,d⟩ := H.pairing p q
  refine ⟨D.toSet a,?_⟩
  intro k
  obtain ⟨z,t,rfl⟩ := D.onto k
  rw [D.mem t w,D.eq t p,D.eq t q,d]

theorem unions (i : Y) : ∃ a, ∀ z, r z a ↔ ∃ j, r j i ∧ r z j := by
  obtain ⟨x,p,rfl⟩ := D.onto i
  obtain ⟨a,w,d⟩ := H.unions p
  refine ⟨D.toSet a,fun k => ?_⟩
  obtain ⟨z,t,rfl⟩ := D.onto k
  rw [D.mem t w,d]
  constructor
  · rintro ⟨u,h,g⟩
    have l := H.mem_good p h
    exact ⟨_,(D.mem l p).mpr h,(D.mem t l).mpr g⟩
  rintro ⟨j,h,g⟩
  obtain ⟨u,l,rfl⟩ := D.onto j
  exact ⟨u,(D.mem l p).mp h,(D.mem t l).mp g⟩

theorem sub (p : B.W x) (q : B.W y) :
    Sub r (D.toSet x) (D.toSet y) ↔ B.Subset x y := by
  constructor
  · intro h z t
    have g := H.mem_good p t
    exact (D.mem g q).mp (h _ ((D.mem g p).mpr t))
  intro h j t
  obtain ⟨z,g,rfl⟩ := D.onto j
  exact (D.mem g q).mpr (h _ ((D.mem g p).mp t))

theorem power (G : ∀ x, B.W x → B.HasPower x) (i : Y) :
    ∃ k, ∀ j, r j k ↔ Sub r j i := by
  obtain ⟨x,p,rfl⟩ := D.onto i
  obtain ⟨z,t,k⟩ := G _ p
  refine ⟨D.toSet z,fun j => ?_⟩
  obtain ⟨a,g,rfl⟩ := D.onto j
  exact (D.mem g t).trans ((k _ g).trans (D.sub H g p).symm)

theorem infinity (d : B.HasInfinity) : ∃ i, Ind r i := by
  obtain ⟨s,w,⟨x,u,p⟩,g⟩ := d
  have t := H.mem_good w u
  refine ⟨D.toSet s,⟨_,(D.mem t w).mpr u,?_⟩,?_⟩
  · intro j h
    obtain ⟨a,_,v,_⟩ := D.element t h
    exact p a v
  intro j m
  obtain ⟨a,e,rfl⟩ := D.onto j
  obtain ⟨b,v,k⟩ := g a ((D.mem e w).mp m)
  have i := H.mem_good w v
  refine ⟨_,(D.mem i w).mpr v,?_⟩
  intro z
  obtain ⟨c,l,rfl⟩ := D.onto z
  rw [D.mem l i,D.mem l e,D.eq l e,k]

theorem foundation (i : Y) (g : ¬Empty r i) : ∃ j, r j i ∧ ∀ z, r z j → ¬r z i := by
  obtain ⟨a,u⟩ := Classical.not_forall.mp g
  obtain ⟨x,p,rfl⟩ := D.onto i
  obtain ⟨y,_,v,_⟩ := D.element p (Classical.byContradiction u)
  obtain ⟨t,e,k⟩ := H.foundation p v
  have w := H.mem_good p e
  refine ⟨_,(D.mem w p).mpr e,fun z h m => ?_⟩
  obtain ⟨z',d,rfl⟩ := D.onto z
  exact k _ ((D.mem d w).mp h) ((D.mem d p).mp m)

omit H in
theorem basic {Z : Type} {C : Board Z} {f : X → Z} (I : B.Inclusion C f) (i : Y) :
    Interpretation.Basic r := by
  obtain ⟨x,_,_⟩ := D.onto i
  exact ⟨D.ext I.small,D.empty I.small i,D.pair I.small,D.unions I.small,
    D.power I.small (fun _ h => I.power h),D.infinity I.small (I.infinity x),D.foundation I.small⟩

end Collapse

end
end F1PA.Labels

