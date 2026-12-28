import F1PA.AdjacentRanks
/-! A signed monotone operator defining satisfaction in internal ranks.
Use two independent truth predicates until totality has been proved. -/
namespace F1PA.Sets
open LTF.HUGE.Standard (PureZF)
open LTF.HUGE.Standard.Template
open LTF.B.Fm (setAt)
open LaverReflection (T Z N allZ exZ eqZ atZ memZ)
open LTF.A.Model (Ops IsPA num S le lt le_refl lt_succ_self)
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000
variable {X M I : Type} {r : X → X → Prop} {w v l k p g f u x y z a b c e j : X}
variable {Γ : (I → X) → Prop} {P Q : I → Prop}
variable [Ops M]
variable {θ δ η U V W R G H Y d q o s t : X}
variable {a' b' c' f' g' : X}
variable {B D F J K : X}
variable {A : Presentation r w M}
variable {α β γ δ' ρ σ τ φ χ ψ ζ ξ μ ν ι π : InSet r V}
variable {n m i S₁ S₂ T₁ T₂ P₁ P₂ N₁ N₂ : X}


theorem Local.maps {a b c : I → X} (u : Var Γ a) (v : Var Γ b) (q : Var Γ c) :
    Local r Γ (fun e => Maps r (a e) (b e) (c e)) := by
  obtain ⟨L₁,d₁⟩ := u.expose
  obtain ⟨L₂,d₂⟩ := v.expose
  obtain ⟨L₃,d₃⟩ := q.expose
  refine ⟨(L₁ ++ L₂) ++ L₃,fun i s u p => ?_⟩
  obtain ⟨t₁,x⟩ := d₁ i s u p.left.left
  obtain ⟨t₂,y⟩ := d₂ i s u p.left.right
  obtain ⟨t₃,z⟩ := d₃ i s u p.right
  exact ⟨LaverReflection.maps t₁ t₂ t₃,fun e => view_Maps (x e) (y e) (z e)⟩

theorem Local.agree {a b c : I → X} (u : Var Γ a) (v : Var Γ b) (q : Var Γ c) :
    Local r Γ (fun e => Agree r (a e) (b e) (c e)) := by
  obtain ⟨L₁,d₁⟩ := u.expose
  obtain ⟨L₂,d₂⟩ := v.expose
  obtain ⟨L₃,d₃⟩ := q.expose
  refine ⟨(L₁ ++ L₂) ++ L₃,fun i s u p => ?_⟩
  obtain ⟨t₁,x⟩ := d₁ i s u p.left.left
  obtain ⟨t₂,y⟩ := d₂ i s u p.left.right
  obtain ⟨t₃,z⟩ := d₃ i s u p.right
  exact ⟨LaverReflection.agreeExcept t₁ t₂ t₃,fun e => view_Agree (x e) (y e) (z e)⟩

namespace Presentation
variable (A : Presentation r w M)
def BinaryNode (h : Nat) (p a b : X) := ∃ y, OP r y a b ∧ OP r p (A.ixN h) y
def NegNode (p a : X) := OP r p (A.ixN 2) a

def SignedAt (r : X → X → Prop) (z : Bool) (f a t : X) :=
  if z then At r f a t else ¬ At r f a t

def LeRead (r : X → X → Prop) (z : Bool) (a b : X) :=
  ∀ x t, SignedAt r z a x t → SignedAt r z b x t

theorem posRead (h : Sub r x y) : LeRead r true x y := by
  change ∀ a t, At r x a t → At r y a t
  rintro a t ⟨q,e,o⟩
  exact ⟨_,h _ e,o⟩
theorem negRead (h : Sub r x y) : LeRead r false y x :=
  fun a t e d => e (posRead h a t d)

def PositiveStep (z : Bool) (n D P N p t : X) :=
  (∀ a b, A.BinaryNode 0 p a b → ∃ x y, At r t a x ∧ At r t b y ∧ x = y) ∧
  (∀ a b, A.BinaryNode 1 p a b → ∃ x y, At r t a x ∧ At r t b y ∧ r x y) ∧
  (∀ a, A.NegNode p a → SignedAt r z N a t) ∧
  (∀ a b, A.BinaryNode 3 p a b → SignedAt r z N a t ∨ SignedAt r z P b t) ∧
  (∀ a b, A.BinaryNode 4 p a b → ∀ u, Maps r u n D ∧ Agree r a t u → SignedAt r z P b u)

theorem step_mono {z : Bool} (h : LeRead r z P₁ P₂) (g : LeRead r z N₁ N₂)
    (u : A.PositiveStep z n D P₁ N₁ p t) : A.PositiveStep z n D P₂ N₂ p t := by
  exact ⟨u.1,u.2.1,fun a v => g _ _ (u.2.2.1 _ v),
    fun a b v => (u.2.2.2.1 _ _ v).imp (g _ _) (h _ _),
    fun a b v c k => h _ _ (u.2.2.2.2 _ _ v _ k)⟩

variable {a₀ b₀ p₀ t₀ s₀ u₀ : I → X}

theorem local_node (h : Nat) (d : Var Γ p₀) (a : Var Γ a₀) (b : Var Γ b₀) :
    Local r Γ (fun e => A.BinaryNode h (p₀ e) (a₀ e) (b₀ e)) := by
  unfold BinaryNode
  apply Local.ex
  exact (Local.op (Var.top _) a.wk b.wk).both (Local.op d.wk (.const _) (Var.top _))

theorem local_read (z : Bool) (d : Var Γ p₀) (a : Var Γ a₀) (b : Var Γ b₀) :
    Local r Γ (fun e => SignedAt r z (p₀ e) (a₀ e) (b₀ e)) := by
  cases z
  · exact (Local.at_ d a b).neg
  exact Local.at_ d a b

theorem local_step (z : Bool) (n D : X) (c : Var Γ s₀) (d : Var Γ u₀) (h : Var Γ p₀) (g : Var Γ t₀) :
    Local r Γ (fun e => A.PositiveStep z n D (s₀ e) (u₀ e) (p₀ e) (t₀ e)) := by
  unfold PositiveStep
  apply Local.both
  · apply Local.all; apply Local.all
    apply Local.imp (A.local_node 0 h.wk.wk (Var.use (More.prev More.this)) (Var.top _))
    apply Local.ex; apply Local.ex
    apply Local.both (Local.at_ g.wk.wk.wk.wk (Var.use (More.prev (More.prev (More.prev More.this))))
      (Var.use (More.prev More.this)))
    apply Local.both (Local.at_ g.wk.wk.wk.wk (Var.use (More.prev (More.prev More.this))) (Var.top _))
    exact Local.eq (Var.use (More.prev More.this)) (Var.top _)
  apply Local.both
  · apply Local.all; apply Local.all
    apply Local.imp (A.local_node 1 h.wk.wk (Var.use (More.prev More.this)) (Var.top _))
    apply Local.ex; apply Local.ex
    apply Local.both (Local.at_ g.wk.wk.wk.wk (Var.use (More.prev (More.prev (More.prev More.this))))
      (Var.use (More.prev More.this)))
    apply Local.both (Local.at_ g.wk.wk.wk.wk (Var.use (More.prev (More.prev More.this))) (Var.top _))
    exact Local.mem (Var.use (More.prev More.this)) (Var.top _)
  apply Local.both
  · apply Local.all
    apply Local.imp (Local.op h.wk (.const _) (Var.top _))
    exact local_read z d.wk (Var.top _) g.wk
  apply Local.both
  · apply Local.all; apply Local.all
    apply Local.imp (A.local_node 3 h.wk.wk (Var.use (More.prev More.this)) (Var.top _))
    exact (local_read z d.wk.wk (Var.use (More.prev More.this)) g.wk.wk).either
      (local_read z c.wk.wk (Var.top _) g.wk.wk)
  apply Local.all; apply Local.all
  apply Local.imp (A.local_node 4 h.wk.wk (Var.use (More.prev More.this)) (Var.top _))
  apply Local.all; apply Local.imp
  · exact (Local.maps (Var.top _) (.const _) (.const _)).both
      (Local.agree (Var.use (More.prev (More.prev More.this))) g.wk.wk.wk (Var.top _))
  exact local_read z c.wk.wk.wk (Var.use (More.prev More.this)) (Var.top _)

end Presentation
end
end F1PA.Sets
