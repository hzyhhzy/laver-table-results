import YarnBridge.CriticalLift

/-! An old rank with unchanged membership and a lift fixing its points. Recover assignments of every internal finite arity, and all the codes in the internal language. -/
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

structure Preserved (r : X → X → Prop) (s : Y → Y → Prop) (u : X → Y) (V : X) where
  old : LTF.G.Initial r s u
  low : Frame r V
  high : Frame s (u V)
  closed : Numeric.Closed s (u V)
  K : SemanticMap r s
  fixed : ∀ ⦃x⦄, r x V → K.fn x = u x

namespace Preserved
variable (P : Preserved r s u V)


include P

theorem number (h : NatSet r n) : P.K.fn n = u n :=
  P.fixed (P.low.nat_mem h)

theorem naturals {z} (h : NatSet s z) : ∃ x, NatSet r x ∧ u x = z := by
  obtain ⟨x,m,rfl⟩ := (initialTrace P.old _ _).mp (P.high.nat_mem h)
  refine ⟨x,(P.K.natural x).mpr ?_,rfl⟩
  rwa [P.fixed m]

theorem formula (h : NatSet r n) (k : Lang r n l) (a : r p l) : r p V :=
  k.2 _ (P.low.closed_self (P.low.trans _ (P.low.nat_mem h))) _ a

theorem lang (h : NatSet r n) (k : Lang r n l) : P.K.fn l = u l := by
  have c := (P.K.lang _ _).mp k
  have m := (P.K.natural _).mp h
  apply F1PA.Sets.ext P.high.zf
  intro x
  constructor
  · intro v
    obtain ⟨a,y,rfl⟩ := (initialTrace P.old _ _).mp
      (c.2 _ (P.high.closed_self (P.high.trans _ (P.high.nat_mem m))) _ v)
    rw [← P.fixed y] at v
    exact (P.old.edge _ _).mp ((P.K.mem _ _).mpr v)
  intro v
  obtain ⟨a,y,rfl⟩ := (initialTrace P.old _ _).mp v
  rw [← P.fixed (P.formula h k y)]
  exact (P.K.mem _ _).mp y

theorem codes (h : NatSet r n) (k : Lang r n l) : Lang s (u n) (u l) := by
  rw [← P.number h,← P.lang h k]
  exact (P.K.lang _ _).mp k

theorem assignment (h : NatSet r n) {z} (m : Maps s z (u n) (u V)) :
    ∃ a, Maps r a n V ∧ u a = z := by
  obtain ⟨a,rfl⟩ := P.old.down _ _ (P.closed ((P.old.edge _ _).mp (P.low.nat_mem h)) m)
  exact ⟨a,maps.mpr (mapBack P.old (maps.mp m)),rfl⟩

theorem assigned (m : Maps r a n V) : Maps s (u a) (u n) (u V) :=
  maps.mpr (oldMap P.old (maps.mp m))

theorem fixedAssn (h : NatSet r n) (m : Maps r a n V) : P.K.fn a = u a :=
  P.fixed ((P.old.edge _ _).mpr (P.closed ((P.old.edge _ _).mp (P.low.nat_mem h)) (P.assigned m)))

theorem read (x y z : X) : At r x y z ↔ At s (u x) (u y) (u z) := oldRead P.old

theorem compares (h : NatSet r n) (k : Lang r n l) (m : Maps r a n V)
    {q} (t : s q (u l)) : At s (u d) q (u a) ↔ At s (P.K.fn d) q (u a) := by
  obtain ⟨b,w,rfl⟩ := (initialTrace P.old _ _).mp t
  have e := (P.K.atPair d b a)
  rw [P.fixed (P.formula h k w),P.fixedAssn h m] at e
  exact (P.read _ _ _).symm.trans e

end Preserved

end
end YarnBridge
