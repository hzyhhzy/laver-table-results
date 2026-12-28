import YarnBridge.UnionEntries

/-! The union is an elementary self-embedding of the limiting rank and still moves an ordinal witnessed at the initial vertex. -/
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
variable {L} [IsPA M] {d : X} {C : Chain P l v d}
  (lev : ∀ n, Level r (L.part n).a (C.part n))
include lev

theorem Union.single (B : Base r) (t : Trans r A) (u : L.Union g)
    (a : At r g x y) (b : At r g x z) : y = z := by
  obtain ⟨n,h⟩ := u.read.mp a
  obtain ⟨m,k⟩ := u.read.mp b
  rcases LTF.A.Model.lt_trichotomy n m with h'|rfl|h'
  · exact (L.at_level lev m).2.1.1.unique (send B t (.inl h') h) k
  · exact (L.at_level lev n).2.1.1.unique h k
  exact (L.at_level lev n).2.1.1.unique h (send B t (.inl h') k)

theorem Union.maps (B : Base r) (t : Trans r A) (u : L.Union g) : Maps r g v v := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro p m
    obtain ⟨n,k⟩ := (u p).mp m
    obtain ⟨x,h,y,o⟩ := (L.at_level lev n).2.1.1.1 p k
    exact ⟨x,C.sub n _ h,y,o⟩
  · intro x m
    obtain ⟨n,b⟩ := C.cover m
    obtain ⟨y,k⟩ := (L.at_level lev n).2.1.1.get b
    have a := u.read.mpr ⟨n,k⟩
    exact ⟨y,a,fun _ z => u.single lev B t a z⟩
  intro x y a
  obtain ⟨n,k⟩ := u.read.mp a
  exact C.sub _ _ ((L.at_level lev n).2.1.2 _ _ k)

theorem Union.elem (B : Base r) (t : Trans r A) (u : L.Union g)
    (o : ∃ W, Frame r W ∧ r v W) : Elem r g v v := by
  have h : C.Adjacent :=
    ⟨o,fun n _ _ p q => (L.at_level lev n).1.coherent P.U p q⟩
  exact Chain.elementary h (u.maps lev B t) (fun n =>
    ⟨n,_,le_refl _,(L.at_level lev n).2,fun _ _ e => u.read.mpr ⟨n,e⟩⟩)

theorem Union.moves (B : Base r) (t : Trans r A) (u : L.Union g) :
    ∃ a, r a l ∧ ¬ At r g a a := by
  let n := num 0 (M:=M)
  obtain ⟨_,_,_,_,_,_,_,_,_,_,x,b,k⟩ := L.edge n
  have a := (lev n).contains P.U (L.part n).good.1.1.1 _ b
  have m := C.rank.ord_height P.U C.lim.1 ((L.part n).good.1.1.lower b) (C.sub n _ a)
  obtain ⟨z,h⟩ := (L.at_level lev n).2.1.1.get a
  refine ⟨x,m,fun q => ?_⟩
  have hz := u.single lev B t (u.read.mpr ⟨n,h⟩) q
  exact k (hz ▸ h)

end Branch

end Tree

end
end YarnBridge
