import YarnBridge.RankBridge

/-! An old internal elementary map remains internally elementary between two preserved ranks. -/
namespace YarnBridge
open F1PA.Sets
open LTF.HUGE.Standard (PureZF)
open LTF.B LTF.B.Fm
open LaverReflection (N T Z)
open LTF.CHOICE
open YarnI3 YarnI3.FiniteLift
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 10000
variable {X Y U : Type} {r : X → X → Prop} {s : Y → Y → Prop} {t : U → U → Prop}

open Collapse
variable {u : X → Y} {V n a b d p l : X} {g : Y}
namespace Preserved
variable (P : Preserved r s u V)

include P

theorem upTransport {f : X} (t : Transport r f n a b) : Transport s (u f) (u n) (u a) (u b) := by
  intro i m
  obtain ⟨j,w,rfl⟩ := (initialTrace P.old _ _).mp m
  obtain ⟨x,y,p,q,h⟩ := t j w
  exact ⟨u x,u y,(P.read ..).mp p,(P.read ..).mp q,(P.read ..).mp h⟩

theorem upElem {W f : X} (Q : Preserved r s u W) (t : Elem r f V W) :
    Elem s (u f) (u V) (u W) := by
  refine ⟨maps.mpr (oldMap P.old (maps.mp t.1)),?_⟩
  intro n k
  obtain ⟨j,h,rfl⟩ := P.naturals k
  obtain ⟨L,d,e,w,p,q,v⟩ := t.2 _ h
  refine ⟨u L,u d,u e,P.codes h w,P.table h w p,Q.table h w q,?_⟩
  intro a m
  obtain ⟨x,b,rfl⟩ := P.assignment h m
  obtain ⟨y,g,o,z⟩ := v _ b
  refine ⟨u y,Q.assigned g,P.upTransport o,?_⟩
  intro k mk
  obtain ⟨l,ml,rfl⟩ := (initialTrace P.old _ _).mp mk
  exact (P.read ..).symm.trans ((z _ ml).trans (Q.read ..))

theorem upIdentity {W f : X} (Q : Preserved r s u W)
    (t : Elem r f V W) (h : ∀ x, r x V → At r f x x) :
    Elem s (u f) (u V) (u W) ∧ ∀ x, s x (u V) → At s (u f) x x := by
  refine ⟨P.upElem Q t,?_⟩
  intro x m
  obtain ⟨a,b,rfl⟩ := (initialTrace P.old _ _).mp m
  exact (P.read ..).mp (h a b)

end Preserved

end
end YarnBridge
