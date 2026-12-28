import YarnBridge.RankRule

/-! Regularity gives one common bound on earlier stages, without choice. The unranked vertices would form an internal serial subset, contradicting well-foundedness. -/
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

def Seen (r : X → X → Prop) (h δ x : X) := ∃ i, r i δ ∧ Appears r h x i

theorem missing (h δ : X) : TypedPure r id (fun x => ¬ Seen r h δ x) := by
  unfold Seen
  apply TypedPure.neg
  apply TypedPure.ex
  exact .both (.mem .top (.param δ)) (appearsDef h (.wk .root) .top)

theorem add (S : Collapse.Sets r) (reg : RegularOn r A δ) (o : LTF.G.Ordinal r δ)
    (nonempty : ∃ b, r b δ)
    (v : Collapse.Follows r (Peel r w A) h) (m : ∀ i, r i δ → ∃ t, At r h i t)
    (xA : r x A) (known : ∀ y, r y A → Follows r w x y → Seen r h δ y) :
    Seen r h δ x := by
  let P := fun y i => Follows r w x y → Appears r h y i
  have p : Formula r P := by
    intro Δ instScope y i hy hi
    exact .imp (Coding.followsForm w (.param x) hy) (appearsDef h hy hi)
  have someStage (y) (k : r y A) : ∃ i, r i δ ∧ P y i := by
    by_cases q : Follows r w x y
    · obtain ⟨i,a,t⟩ := known _ k q
      exact ⟨i,a,fun _ => t⟩
    obtain ⟨i,a⟩ := nonempty
    exact ⟨i,a,fun e => (q e).elim⟩
  obtain ⟨b,l,k⟩ := reg.uniform S o p someStage
  obtain ⟨t,f⟩ := m b l
  refine ⟨b,l,t,f,(before S v f).mpr ⟨xA,?_⟩⟩
  intro y u g
  obtain ⟨i,b,c⟩ := k y u
  exact ⟨i,b,c g⟩

theorem total (S : Collapse.Sets r) (reg : RegularOn r A δ) (o : LTF.G.Ordinal r δ)
    (nonempty : ∃ b, r b δ) (wf : WF r w A)
    (v : Collapse.Follows r (Peel r w A) h) (m : ∀ i, r i δ → ∃ t, At r h i t) :
    ∀ x, r x A → Seen r h δ x := by
  intro x p
  apply Classical.byContradiction
  intro n
  obtain ⟨U,b⟩ := S.sep _ (missing h δ) A
  apply wf
  refine ⟨U,fun y g => ((b y).mp g).1,⟨x,(b x).mpr ⟨p,n⟩⟩,?_⟩
  intro y k
  obtain ⟨u,t⟩ := (b _).mp k
  apply Classical.byContradiction
  intro no
  apply t
  apply add S reg o nonempty v m u
  intro z l a
  exact Classical.byContradiction (fun g => no ⟨z,(b z).mpr ⟨l,g⟩,a⟩)

end Tree

end
end YarnBridge
