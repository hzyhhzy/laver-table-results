import YarnBridge.OldQuantifier

/-! Absoluteness of a complete old satisfaction table on a preserved rank. The Boolean clauses use the table sent by K. The universal clause uses recovery of assignments. -/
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

theorem table (h : NatSet r n) (k : Lang r n l) (v : Table r n V l d) :
    Table s (u n) (u V) (u l) (u d) := by
  have c := P.codes h k
  have w := (P.K.table ..).mp v
  rw [P.number h,P.lang h k] at w
  constructor
  · intro x m
    obtain ⟨y,my,rfl⟩ := (initialTrace P.old _ _).mp m
    obtain ⟨p,t,a,b,q⟩ := v.1 _ my
    exact ⟨u p,(P.old.edge _ _).mp t,u a,P.assigned b,P.old.pair_up q⟩
  intro x m
  obtain ⟨a,e,rfl⟩ := P.assignment h m
  have ma := (P.K.maps ..).mp e
  rw [P.number h,P.fixedAssn h e] at ma
  obtain ⟨a0,a1,neg,imp,_⟩ := w.2 _ ma
  have rwD := fun {q} (t : s q (u l)) => P.compares (d:=d) h k e t
  refine ⟨?_,?_,?_,?_,fun _ _ _ y => P.forall_old h k v e y⟩
  · rintro i j p ⟨y,z,b⟩
    exact (rwD (c.1.1 _ _ _ ⟨y,z,.inl b⟩)).trans (a0 _ _ _ ⟨y,z,b⟩)
  · rintro i j p ⟨y,z,b⟩
    exact (rwD (c.1.1 _ _ _ ⟨y,z,.inr b⟩)).trans (a1 _ _ _ ⟨y,z,b⟩)
  · intro i p y
    exact (rwD (c.1.2.1 _ _ y)).trans ((neg _ _ y).trans (not_congr (rwD y.1).symm))
  intro i j p y
  exact (rwD (c.1.2.2.1 _ _ _ y)).trans
    ((imp _ _ _ y).trans (imp_congr (rwD y.1).symm (rwD y.2.1).symm))

end Preserved

end
end YarnBridge
