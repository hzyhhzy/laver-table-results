import YarnI3.SelfIterates

/-! Collect the internal critical sequence as one graph and form its ordinal supremum in the ambient ZF universe. -/
namespace YarnI3
open F1PA.Sets
open LTF.HUGE.Standard (PureZF)
open LTF.HUGE.Standard.Template
open LTF.B LTF.B.Fm
open LaverReflection (N T Z)
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 9800
variable {X Y U : Type} {r : X → X → Prop} {s : Y → Y → Prop} {t : U → U → Prop}

namespace Normal
open LTF.A.Model (Ops IsPA num S lt le)
variable {M I : Type} [Ops M] [IsPA M] {Γ : Scope I X}
  {w l v j a b x y z k d u f : X} {A : F1PA.Sets.Presentation r w M} {i : M}

structure Chain (A : F1PA.Sets.Presentation r w M) (l j a k : X) : Prop where
  maps : Maps r k w l
  init : At r k (A.bar (num 0)) a
  next : ∀ i x y, At r k (A.bar i) x → At r k (A.bar (S i)) y → At r j x y ∧ r x y

namespace Emb
variable (J : Emb A l v j) (C : First r l j a)
include J C

theorem collect : ∃ k, Chain A l j a k := by
  have e : Local r (Root id) (fun p => ∃ i x, OP r p (A.bar i) x ∧
      Iterate r j a (A.bar i) x) := by
    apply Local.existsM A
    apply Local.ex
    apply Local.both (Local.op (Var.root id).wk.wk (Var.top A.bar).wk (Var.top _))
    exact local_iterate (Var.top A.bar).wk (Var.top _)
  obtain ⟨k,h⟩ := e.set A.U v
  have low (i) := (J.point_spec C i).1
  have each (i) : At r k (A.bar i) (J.point C i) := by
    obtain ⟨p,t⟩ := ordered A.U (A.bar i) (J.point C i)
    have nv := J.elem.1.1.dom (J.index i)
    exact ⟨p,(h p).mpr ⟨J.frame.op_mem nv (J.contains _ (low i)) t,
      i,_,t,(J.point_spec C i).2.1⟩,t⟩
  have dom (x) : r x w ↔ ∃ i, A.bar i = x := by
    constructor
    · intro t
      obtain ⟨i,rfl⟩ := A.full _ t
      exact ⟨i,rfl⟩
    rintro ⟨i,rfl⟩
    exact A.mem _
  have maps : Maps r k w l := by
    refine GraphList.maps dom A.inj low ?_ each
    intro p m
    obtain ⟨_,i,x,t,y⟩ := (h p).mp m
    exact ⟨i,(J.unique C (A.mem _) y (J.point_spec C i).2.1) ▸ t⟩
  refine ⟨k,maps,(J.init C) ▸ each (num 0),?_⟩
  intro i x y p q
  rw [maps.1.unique p (each _),maps.1.unique q (each _)]
  exact J.advance C i

theorem supremum : ∃ k d, Chain A l j a k ∧ Supremum A k l d ∧ r w d := by
  obtain ⟨k,p⟩ := J.collect C
  obtain ⟨d,q⟩ := critical_sup A J.height.1 p.maps
    (fun i x y t u => (p.next i x y t u).2)
  refine ⟨k,d,p,q,q.above_omega J.height.1 (J.above C.below C.moved) ?_⟩
  intro x t h
  rw [p.maps.1.unique t p.init] at h
  obtain ⟨i,e⟩ := A.full _ h
  apply C.moved
  subst a
  exact J.index i

end Emb

namespace Chain
variable (P : Chain A l j a k) (S : Supremum A k l d)
include P S

omit [IsPA M] in
theorem orbit (C : First r l j a) (h : ∀ x y, r x d → (At r j x y ↔ At r f x y)) :
    Orbit r w d f k := by
  have m := S.sequence.2 _ _ P.init
  refine ⟨S.sequence,⟨_,a,A.zero,P.init,S.limit.1.lower m,?_,?_⟩,?_,?_⟩
  · exact fun t => C.moved ((h _ _ m).mpr t)
  · exact fun x p => (h x _ (S.limit.1.1 _ m _ p)).mp (C.fixes _ p)
  · intro t g
    obtain ⟨i,rfl⟩ := A.full _ g
    obtain ⟨x,p⟩ := P.maps.1.get (A.mem i)
    obtain ⟨y,q⟩ := P.maps.1.get (A.mem (LTF.A.Model.S i))
    exact ⟨_,_,_,A.next i,p,q,(h _ _ (S.sequence.2 _ _ p)).mp (P.next i x y p q).1⟩
  intro x z
  obtain ⟨i,y,t,u⟩ := S.cofinal x z
  exact ⟨_,A.mem i,y,t,u⟩

end Chain

end Normal

end
end YarnI3
