import YarnBridge.KeepElementarity

/-! The set relation for the I3 obstruction. Each vertex stores two consecutive heights and a partial elementary map. A successor must extend the old graph and start at its target height. -/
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
def Ident (r : X → X → Prop) (A B : X) :=
  ∃ e, Elem r e A B ∧ ∀ t, r t A → At r e t t

def Good (r : X → X → Prop) (w a b f : X) :=
  Limit r a ∧ Limit r b ∧ r w a ∧ r a b ∧
  ∃ V W, Level r a V ∧ Level r b W ∧ Ident r V W ∧ Elem r f V W ∧
    ∃ t, r t a ∧ ¬ At r f t t

def Node (r : X → X → Prop) (p a b f : X) :=
  ∃ u, OP r p a u ∧ OP r u b f

def Follows (r : X → X → Prop) (w p q : X) :=
  ∃ a b c f g, Node r p a b f ∧ Node r q b c g ∧ Good r w a b f ∧
    Good r w b c g ∧ Sub r f g

theorem node (Z : PureZF r) (a b f : X) : ∃ p, Node r p a b f := by
  obtain ⟨u,m⟩ := ordered Z b f
  obtain ⟨p,t⟩ := ordered Z a u
  exact ⟨p,u,t,m⟩

theorem Node.inj (m : Node r p a b f) (n : Node r p x y g) : a = x ∧ b = y ∧ f = g := by
  obtain ⟨u,h,k⟩ := m
  obtain ⟨v,t,q⟩ := n
  obtain ⟨e,rfl⟩ := h.inj t
  exact ⟨e,k.inj q⟩

theorem Node.unique (Z : PureZF r) (m : Node r p a b f) (n : Node r q a b f) : p = q := by
  obtain ⟨u,h,k⟩ := m
  obtain ⟨v,t,o⟩ := n
  have e := k.unique Z o
  subst v
  exact h.unique Z t

theorem Node.inside (l : Trans r v) (n : Node r p a b f) (h : r p v) :
    r a v ∧ r b v ∧ r f v := by
  obtain ⟨_,t,k⟩ := n
  exact ⟨(t.inside l h).1,k.inside l (t.inside l h).2⟩

theorem Node.mem (l : Frame r v) (n : Node r p a b f)
    (ha : r a v) (hb : r b v) (hf : r f v) : r p v := by
  obtain ⟨_,t,k⟩ := n
  exact l.op_mem ha (l.op_mem hb hf k) t

theorem Node.up {u : X → Y} (e : LTF.G.Initial r s u) (n : Node r p a b f) :
    Node s (u p) (u a) (u b) (u f) := by
  obtain ⟨x,h,k⟩ := n
  exact ⟨u x,e.pair_up h,e.pair_up k⟩

end Tree

end
end YarnBridge
