import YarnBridge.BranchLists

/-! The limit of the increasing source heights is at most the original bound. Equality is allowed. The resulting chain has exactly the rank levels called for by the union theorem. -/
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
theorem chain (B : Base r) (o : Limit r δ) (k : Level r δ A) :
    ∃ l v d, r w l ∧ Sub r l δ ∧ Sub r v A ∧
      ∃ C : Chain P l v d, ∀ n, Level r (L.part n).a (C.part n) := by
  obtain ⟨d,m,h⟩ := L.heights B.toSets o k
  have up (n) (x y) (u : At r d (P.bar n) x) (t : At r d (P.bar (S n)) y) : r x y := by
    rw [m.1.unique u (h n),m.1.unique t (h (S n))]
    exact (L.edge n).2.2.2.1
  obtain ⟨l,s⟩ := critical_sup P o.1 m up
  let v := B.stage l
  have e : Level r l v := stage.mpr (B.stageAt (ordinal.mp s.limit.1))
  let D := fun n => B.stage (L.part n).a
  have part (n) : Level r (L.part n).a (D n) :=
    stage.mpr (B.stageAt (ordinal.mp (L.part n).good.1.1))
  let C : Chain P l v d :=
    ⟨s.limit,e,s.sequence,s.cofinal,up,D,fun n => ⟨_,h n,part n⟩⟩
  have wa := (L.part (num 0)).good.2.2.1
  have wl := s.limit.1.1 _ (s.sequence.2 _ _ (h (num 0))) _ wa
  refine ⟨l,v,d,wl,s.below,?_,C,part⟩
  rcases Ordinal.subset P.U s.limit.1.1 o.1 s.below with h|h
  · exact k.transitive o.1.1 _ (k.member P.U o.1 h e)
  have eq : v = A := by
    rw [h] at e
    exact e.unique P.U o.1.1 k
  exact fun _ m => eq ▸ m

theorem at_level {d} {C : Chain P l v d}
    (c : ∀ n, Level r (L.part n).a (C.part n)) (n : M) :
    Ident r (C.part n) (C.part (S n)) ∧ Elem r (L.part n).f (C.part n) (C.part (S n)) := by
  obtain ⟨a,b,_,_,V,W,u,w,t,g,_⟩ := L.edge n
  have e := u.unique P.U a.1.1 (c n)
  have k := w.unique P.U b.1.1 (c (S n))
  subst V W
  exact ⟨t,g⟩

end Branch

end Tree

end
end YarnBridge
