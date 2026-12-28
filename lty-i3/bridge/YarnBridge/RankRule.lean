import YarnBridge.NoFirst

/-! Peel the tree by a set-sized recursion along an ordinal. A vertex enters at a stage when each successor has already entered at an earlier stage. -/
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

def SerialSet (r : X → X → Prop) (w A U : X) :=
  Sub r U A ∧ (∃ x, r x U) ∧ ∀ x, r x U → ∃ y, r y U ∧ Follows r w x y

def WF (r : X → X → Prop) (w A : X) := ¬ ∃ U, SerialSet r w A U

def Appears (r : X → X → Prop) (h x i : X) :=
  ∃ t, At r h i t ∧ r x t

def Ready (r : X → X → Prop) (w A h x : X) :=
  ∀ y, r y A → Follows r w x y → ∃ i, Appears r h y i

def Peel (r : X → X → Prop) (w A h t : X) :=
  ∀ x, r x t ↔ r x A ∧ Ready r w A h x

theorem appearsDef (h : X) : Formula r (Appears r h) := by
  intro Δ instScope x i hx hi
  unfold Appears
  apply TypedPure.ex
  exact .both (TypedPure.reads (.param h) (.wk hi) .top) (.mem (.wk hx) .top)

theorem readyDef (w A : X) : Formula r (Ready r w A) := by
  intro Δ instScope h x hh hx
  unfold Ready
  apply TypedPure.all
  apply TypedPure.imp (.mem .top (.param A))
  apply TypedPure.imp (Coding.followsForm w (.wk hx) .top)
  apply TypedPure.ex
  unfold Appears
  apply TypedPure.ex
  exact .both (TypedPure.reads (.wk (.wk (.wk hh))) (.wk .top) .top)
    (.mem (.wk (.wk .top)) .top)

theorem peelDef (w A : X) : Formula r (Peel r w A) := by
  intro Δ instScope h t hh ht
  unfold Peel
  apply TypedPure.all
  exact .iff' (.mem .top (.wk ht)) (.both (.mem .top (.param A)) (readyDef w A (.wk hh) .top))

theorem peel (S : Collapse.Sets r) (o : LTF.G.Ordinal r δ) (w A : X) :
    ∃ h, Collapse.Follows r (Peel r w A) h ∧ ∀ i, r i δ → ∃ t, At r h i t := by
  obtain ⟨K,k⟩ := S.power A
  have d : Determinate (Peel r w A) :=
    fun _ u v a b => S.ext u v (fun x => (a x).trans (b x).symm)
  obtain ⟨h,v,m|⟨i,_,_,b⟩⟩ := S.recursion o (peelDef w A) d K
  · exact ⟨h,v,fun j z => let ⟨_,t,_⟩ := m.2.1 j z; ⟨_,t⟩⟩
  obtain ⟨t,g⟩ := S.sep _ (readyDef w A (.param h) .root) A
  exact (b t ((k _).mpr (fun _ e => ((g _).mp e).1)) g).elim

theorem before (S : Collapse.Sets r) (v : Collapse.Follows r (Peel r w A) h)
    (a : At r h i z) :
    r x z ↔ r x A ∧ ∀ y, r y A → Follows r w x y → ∃ j, r j i ∧ Appears r h y j := by
  obtain ⟨t,d,b⟩ := v _ _ a
  apply (b x).trans
  refine and_congr Iff.rfl (forall_congr' fun y => imp_congr Iff.rfl (imp_congr Iff.rfl ?_))
  constructor
  · rintro ⟨j,u,e,k⟩
    obtain ⟨l,m⟩ := (d.read S.rows).mp e
    exact ⟨j,l,u,m,k⟩
  rintro ⟨j,l,u,m,k⟩
  exact ⟨j,u,(d.read S.rows).mpr ⟨l,m⟩,k⟩

end Tree

end
end YarnBridge
