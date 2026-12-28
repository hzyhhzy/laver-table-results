import YarnBridge.Branch

/-! Read consecutive vertices of a branch. Their heights agree at the joint and their graphs are nested. -/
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

namespace Tree
variable {x y z a b c f g p q v w A B D W H : X}
open Collapse
variable {δ i j h : X} {B₀ : Collapse.Sets r}

open LTF.A.Model (Ops IsPA num S le lt lt_succ_self le_refl)
variable {M : Type} [Ops M] {P : F1PA.Sets.Presentation r w M}
  {u l : X} {n m : M}

namespace Branch
variable (L : Branch P A h)
structure Piece (r : X → X → Prop) (w h i : X) where
  p : X
  a : X
  b : X
  f : X
  row : At r h i p
  node : Node r p a b f
  good : Good r w a b f

include L in
theorem existsPiece (n : M) : Nonempty (Piece r w h (P.bar n)) := by
  obtain ⟨x,u⟩ := L.1.1.get (P.mem n)
  obtain ⟨y,t⟩ := L.1.1.get (P.mem (S n))
  obtain ⟨_,_,_,_,_,b,_,v,_⟩ := L.2 _ _ _ u t
  exact ⟨⟨_,_,_,_,u,b,v⟩⟩

def part (n : M) : Piece r w h (P.bar n) := Classical.choice (L.existsPiece n)

theorem identify {n : M} (s : At r h (P.bar n) p) (t : Node r p a b f) :
    a = (L.part n).a ∧ b = (L.part n).b ∧ f = (L.part n).f := by
  have e := L.1.1.unique s (L.part n).row
  subst p
  exact t.inj (L.part n).node

theorem follows (n : M) :
    (L.part n).b = (L.part (S n)).a ∧ Sub r (L.part n).f (L.part (S n)).f := by
  obtain ⟨_,_,_,_,_,u,t,_,_,sub⟩ := L.2 n _ _ (L.part n).row (L.part (S n)).row
  obtain ⟨rfl,b,rfl⟩ := u.inj (L.part n).node
  obtain ⟨e,_,rfl⟩ := t.inj (L.part (S n)).node
  exact ⟨b.symm.trans e,sub⟩

theorem edge (n : M) : Good r w (L.part n).a (L.part (S n)).a (L.part n).f := by
  rw [← (L.follows n).1]
  exact (L.part n).good

theorem low (t : Trans r A) (n : M) :
    r (L.part n).a A ∧ r (L.part n).b A ∧ r (L.part n).f A :=
  (L.part n).node.inside t (L.1.2 _ _ (L.part n).row)

theorem small (o : Limit r δ) (k : Level r δ A) (n : M) : r (L.part n).a δ :=
  k.ord_height P.U o.1 (L.part n).good.1.1 (L.low (k.transitive o.1.1) n).1

end Branch

end Tree

end
end YarnBridge
