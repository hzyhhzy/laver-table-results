import F1PA.SignedTruth
/-! The least simultaneous solution of two monotone equations by
separation. No recursion of externally nonstandard length. -/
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

def Monotonic (r : X → X → Prop) (F : X → X → X → Prop) :=
  ∀ ⦃a b c d⦄, Sub r a c → Sub r b d → ∀ x, F a b x → F c d x

def DefinedStep (r : X → X → Prop) (F : X → X → X → Prop) :=
  ∀ {I : Type} {Γ : Scope I X} {a b c : I → X}, Var Γ a → Var Γ b → Var Γ c →
    Local r Γ (fun e => F (a e) (b e) (c e))

def PreFixed (r : X → X → Prop) (D : X) (F G : X → X → X → Prop) (a b : X) :=
  ∀ x, r x D → (F a b x → r x a) ∧ (G a b x → r x b)

theorem local_prefixed {F G : X → X → X → Prop} (u : DefinedStep r F) (t : DefinedStep r G)
    (D : X) {a b : I → X} (h : Var Γ a) (k : Var Γ b) :
    Local r Γ (fun e => PreFixed r D F G (a e) (b e)) := by
  unfold PreFixed
  apply Local.all; apply Local.imp (Local.mem (Var.top _) (.const _))
  exact ((u h.wk k.wk (Var.top _)).imp (Local.mem (Var.top _) h.wk)).both
    ((t h.wk k.wk (Var.top _)).imp (Local.mem (Var.top _) k.wk))

theorem signed_fixed (Zf : PureZF r) (D : X) {F G : X → X → X → Prop}
    (u : DefinedStep r F) (t : DefinedStep r G) (f : Monotonic r F) (g : Monotonic r G) :
    ∃ a b, (∀ x, r x a ↔ r x D ∧ F a b x) ∧ (∀ x, r x b ↔ r x D ∧ G a b x) := by
  have hp : Local r (Root id) (fun x => ∀ a b, PreFixed r D F G a b → r x a) := by
    apply Local.all; apply Local.all
    apply Local.imp (local_prefixed u t D (Var.use (More.prev More.this)) (Var.top _))
    exact Local.mem (Var.root id).wk.wk (Var.use (More.prev More.this))
  have hn : Local r (Root id) (fun x => ∀ a b, PreFixed r D F G a b → r x b) := by
    apply Local.all; apply Local.all
    apply Local.imp (local_prefixed u t D (Var.use (More.prev More.this)) (Var.top _))
    exact Local.mem (Var.root id).wk.wk (Var.top _)
  obtain ⟨a,p⟩ := Local.set Zf D hp
  obtain ⟨b,q⟩ := Local.set Zf D hn
  have low {s t : X} (h : PreFixed r D F G s t) : Sub r a s ∧ Sub r b t :=
    ⟨fun x e => ((p x).mp e).2 s t h,fun x e => ((q x).mp e).2 s t h⟩
  have h : PreFixed r D F G a b := by
    intro x m
    exact ⟨fun e => (p x).mpr ⟨m,fun _ _ k => (k x m).1 (f (low k).1 (low k).2 x e)⟩,
      fun e => (q x).mpr ⟨m,fun _ _ k => (k x m).2 (g (low k).1 (low k).2 x e)⟩⟩
  obtain ⟨c,m⟩ := Local.set Zf D (u (Var.const a) (Var.const b) (Var.root id))
  obtain ⟨d,n⟩ := Local.set Zf D (t (Var.const a) (Var.const b) (Var.root id))
  have v : Sub r c a := fun x e => (h x ((m x).mp e).1).1 ((m x).mp e).2
  have w : Sub r d b := fun x e => (h x ((n x).mp e).1).2 ((n x).mp e).2
  have k : PreFixed r D F G c d := fun x e =>
    ⟨fun t => (m x).mpr ⟨e,f v w x t⟩,fun t => (n x).mpr ⟨e,g v w x t⟩⟩
  exact ⟨a,b,fun x => ⟨fun e => (m x).mp ((low k).1 _ e),fun e => (h x e.1).1 e.2⟩,
    fun x => ⟨fun e => (n x).mp ((low k).2 _ e),fun e => (h x e.1).2 e.2⟩⟩

end
end F1PA.Sets
