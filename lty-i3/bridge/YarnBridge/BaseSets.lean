import YarnBridge.Formula
import YarnHu.LTF.CHOICE.CollapseBase

/-! Interpret the structural ground assumptions of the forcing library on each of the rank segments and on the union. -/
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

def Covers (r : X → X → Prop) := ∀ x, ∃ a, r x a ∧ LTF.G.Closed r a

theorem sets (P : PureZF r) (cover : Covers r) : Collapse.Sets r where
  rows := by
    refine ⟨pair P,?_,cover,?_⟩
    · intro x y
      obtain ⟨p,h⟩ := pair P x y
      obtain ⟨b,u⟩ := union P p
      refine ⟨b,fun z => (u z).trans ?_⟩
      constructor
      · rintro ⟨a,ha,m⟩
        rcases (h a).mp ha with rfl|rfl
        · exact .inl m
        · exact .inr m
      rintro (t|t)
      · exact ⟨x,h.left,t⟩
      · exact ⟨y,h.right,t⟩
    intro a
    obtain ⟨b,k⟩ := pair_space P a
    refine ⟨b,fun x y u v => ?_⟩
    obtain ⟨p,h⟩ := ordered P x y
    exact ⟨p,k p x y u v h,h⟩
  sep := sep_of_pure P
  ext _ _ := F1PA.Sets.ext P
  foundation _ h := h.elim fun _ m => foundation P m
  union := F1PA.Sets.union P
  power := power_set P

theorem frame_covers {D : X} (F : Frame r D) : Covers (Rel r D) := by
  intro x
  obtain ⟨θ,l,g⟩ := F.ht
  obtain ⟨a,A,h,k,m⟩ := g.down F.zf l x.property
  have t := g.member F.zf l.1 h k
  exact ⟨⟨A,t⟩,m,fun _ u _ v => k.transitive (l.1.lower h).1 _ u _ v⟩

variable {A : World X} (C : Witness A)

theorem ground_sets : Collapse.Sets (Rel A.rel C.v) := sets C.ground_pure (frame_covers C.outer)

theorem stage_sets (i : A.NatIn) : Collapse.Sets (Rel A.rel (C.V i)) :=
  sets (C.pure i) (frame_covers (C.frame i))

end
end YarnBridge
