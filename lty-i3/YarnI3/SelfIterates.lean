import YarnI3.SelfEmbedding
import YarnI3.DefiniteRecursion

/-! Build the critical iterates for every internal natural number and prove uniqueness inside the rank. -/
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

def Iterate (r : X → X → Prop) (j a n x : X) :=
  RecGraph r (fun z => a = z) (At r j) n x

theorem local_iterate {N Y : I → X} (vm : Var Γ N) (vy : Var Γ Y) :
    Local r Γ (fun e => Iterate r j a (N e) (Y e)) := by
  have rj : Absoluteness.Binary r (At r j) := by
    intro I Γ x y t v
    exact Local.at_ (Var.const j) t v
  exact rj.iterate a vm vy

namespace Emb
variable (J : Emb A l v j) (C : First r l j a)
include J C

omit [IsPA M] in
theorem unique {m : X} (p : r m w) (h : Iterate r j a m x) (q : Iterate r j a m y) :
    x = y := by
  refine RecGraph.uniqueIn A.U A.omega ((A.omega _).mp p) (space:=v)
    (B:=fun z => a = z) (F:=At r j) ?_ ?_ h q
  · rintro _ _ rfl rfl
    exact ⟨rfl,J.contains _ C.below⟩
  exact fun _ _ _ _ f g => ⟨J.elem.1.1.unique f g,J.elem.1.2 _ _ f⟩

theorem exists_iterate (i : M) :
    ∃ x, r x l ∧ Iterate r j a (A.bar i) x ∧ ∃ y, At r j x y ∧ r x y := by
  apply A.induct (P:=fun i => ∃ x, r x l ∧ Iterate r j a (A.bar i) x ∧
    ∃ y, At r j x y ∧ r x y) _ _ _ i
  · apply Local.ex
    apply Local.both (Local.mem (Var.top _) (.const _))
    apply Local.both (local_iterate (Var.root _).wk (Var.top _))
    apply Local.ex
    exact (Local.at_ (Var.const j) (Var.top id).wk (Var.top id)).both
      (Local.mem (Var.top id).wk (Var.top id))
  · obtain ⟨b,t⟩ := J.elem.1.1.get (J.contains _ C.below)
    exact ⟨a,C.below,RecGraph.start A.U A.zero rfl,b,t,C.less J t⟩
  rintro i ⟨x,m,p,y,t,q⟩
  obtain ⟨z,e⟩ := J.elem.1.1.get (J.elem.1.2 _ _ t)
  exact ⟨y,J.move_ord m t,RecGraph.next A.U p (A.next i) t,z,e,J.elem.preserves A.U t e q⟩

def point (i : M) := (J.exists_iterate C i).choose

theorem point_spec (i : M) :
    r (J.point C i) l ∧ Iterate r j a (A.bar i) (J.point C i) ∧
      ∃ y, At r j (J.point C i) y ∧ r (J.point C i) y :=
  (J.exists_iterate C i).choose_spec

theorem init : J.point C (num 0) = a :=
  J.unique C (A.mem _) (J.point_spec C _).2.1 (RecGraph.start A.U A.zero rfl)

theorem advance (i : M) :
    At r j (J.point C i) (J.point C (S i)) ∧ r (J.point C i) (J.point C (S i)) := by
  obtain ⟨_,p,y,t,q⟩ := J.point_spec C i
  have e := J.unique C (A.mem _) (J.point_spec C (S i)).2.1 (RecGraph.next A.U p (A.next i) t)
  rw [e]
  exact ⟨t,q⟩

end Emb

end Normal

end
end YarnI3
