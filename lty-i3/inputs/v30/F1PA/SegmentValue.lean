import F1PA.GraphWitness
/-! Reading a pair and a graph in a transitive segment requires only
names for elements of that segment. -/
namespace F1PA.Labels
open F1PA.Sets
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 6000
variable {X Y Z : Type} {x y z a b c d u v s t p q w : X}
variable {r : Z → Z → Prop} {D E U V g h : Z}
open Board


structure Segment (B : Board X) (r : Z → Z → Prop) (U : Z) where
  val : X → Z
  inside : ∀ {x}, B.W x → r (val x) U
  onto : ∀ a, r a U → ∃ x, B.W x ∧ val x = a
  trans : Trans r U
  eq : ∀ {x y}, B.W x → B.W y → (val x = val y ↔ B.Sim x y)
  mem : ∀ {x y}, B.W x → B.W y → (r (val x) (val y) ↔ B.Member x y)

namespace Segment
variable {B : Board X} (L : Segment B r U)

theorem child {a : Z} (p : B.W x) (e : r a (L.val x)) :
    ∃ y, B.W y ∧ L.val y = a :=
  L.onto a (L.trans _ (L.inside p) _ e)

theorem duo (p : B.W a) (m : B.W x) (n : B.W y) :
    B.Duo a x y ↔ Pair r (L.val a) (L.val x) (L.val y) := by
  have t : ∀ u, B.W u → ((r (L.val u) (L.val a) ↔ L.val u = L.val x ∨ L.val u = L.val y) ↔
      (B.Member u a ↔ B.Sim u x ∨ B.Sim u y)) := by
    intro u h
    rw [L.mem h p,L.eq h m,L.eq h n]
  constructor
  · intro h z
    constructor
    · intro q
      obtain ⟨u,w,rfl⟩ := L.child p q
      exact ((t u w).mpr (h u w)).mp q
    rintro (rfl|rfl)
    · exact ((t x m).mpr (h x m)).mpr (.inl rfl)
    exact ((t y n).mpr (h y n)).mpr (.inr rfl)
  intro h u b
  exact (t u b).mp (h _)

theorem value (p : B.W a) (m : B.W x) (n : B.W y) :
    B.Value a x y ↔ At r (L.val a) (L.val x) (L.val y) := by
  constructor
  · rintro ⟨b,u,v,i,j,k,s,q,t,h⟩
    exact ⟨_,(L.mem i p).mpr s,_,_,(L.duo j m m).mp q,(L.duo k m n).mp t,(L.duo i j k).mp h⟩
  rintro ⟨b,s,u,v,q,t,h⟩
  obtain ⟨z,i,rfl⟩ := L.child p s
  obtain ⟨u',j,rfl⟩ := L.child i h.left
  obtain ⟨v',k,rfl⟩ := L.child i h.right
  exact ⟨_,_,_,i,j,k,(L.mem i p).mp s,(L.duo j m m).mpr q,(L.duo k m n).mpr t,(L.duo i j k).mpr h⟩

end Segment
end
end F1PA.Labels
