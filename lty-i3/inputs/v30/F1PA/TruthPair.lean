import F1PA.SignedFixed
/-! Build positive and negative satisfaction relations on actual
formula-assignment pairs. -/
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

def OnTape (r : X → X → Prop) (n D l q : X) :=
  ∃ p, r p l ∧ ∃ t, Maps r t n D ∧ OP r q p t

theorem Frame.tape (H : Frame r V) (nv : r n V) (dv : r D V) (l : X) :
    ∃ B, ∀ q, r q B ↔ OnTape r n D l q := by
  obtain ⟨C,_,c⟩ := H.map_bound nv dv
  obtain ⟨P,p⟩ := F1PA.Sets.pair H.zf C l
  obtain ⟨Q,g⟩ := union H.zf P
  obtain ⟨R,h⟩ := pair_space H.zf Q
  have t : Local r (Root id) (OnTape r n D l) := by
    unfold OnTape
    apply Local.ex; apply Local.both (Local.mem (Var.top _) (.const _))
    apply Local.ex; apply Local.both (Local.maps (Var.top _) (.const _) (.const _))
    exact Local.op (Var.root id).wk.wk (Var.use (More.prev More.this)) (Var.top _)
  obtain ⟨B,d⟩ := Local.set H.zf R t
  refine ⟨B,fun q => (d q).trans ⟨And.right,fun m => ⟨?_,m⟩⟩⟩
  obtain ⟨a,u,b,w,o⟩ := m
  exact h _ _ _ ((g _).mpr ⟨_,p.right,u⟩) ((g _).mpr ⟨_,p.left,c _ w⟩) o

namespace Presentation
variable (A : Presentation r w M)
def PairStep (z : Bool) (n D S₁ S₂ q : X) :=
  ∃ p t, OP r q p t ∧ A.PositiveStep z n D S₁ S₂ p t

theorem pair_step_def (z : Bool) (n D : X) : DefinedStep r (A.PairStep z n D) := by
  intro I Γ a b c h t q
  unfold PairStep
  apply Local.ex; apply Local.ex
  apply Local.both (Local.op q.wk.wk (Var.use (More.prev More.this)) (Var.top _))
  exact A.local_step z n D h.wk.wk t.wk.wk (Var.use (More.prev More.this)) (Var.top _)

theorem pair_step_mono (n D : X) : Monotonic r (A.PairStep true n D) := by
  rintro a b c d h k q ⟨p,t,o,m⟩
  exact ⟨p,t,o,A.step_mono (posRead h) (posRead k) m⟩

theorem pair_step_iff {z : Bool} (h : OP r q p t) :
    A.PairStep z n D S₁ S₂ q ↔ A.PositiveStep z n D S₁ S₂ p t := by
  constructor
  · rintro ⟨p',t',e,u⟩
    obtain ⟨rfl,rfl⟩ := e.inj h
    exact u
  exact fun u => ⟨_,_,h,u⟩

structure TruthPair (n D l S₁ S₂ : X) : Prop where
  clean : ∀ q, r q S₁ → OnTape r n D l q
  yes : ∀ p t, r p l → Maps r t n D → (At r S₁ p t ↔ A.PositiveStep true n D S₁ S₂ p t)
  no : ∀ p t, r p l → Maps r t n D → (At r S₂ p t ↔ ¬ A.PositiveStep false n D S₂ S₁ p t)

theorem truth_pair (H : Frame r V) (dv : r D V) (z : NatSet r n) (l : X) :
    ∃ S₁ S₂, A.TruthPair n D l S₁ S₂ := by
  obtain ⟨B,h⟩ := H.tape (H.nat_mem z) dv l
  have d : DefinedStep r (A.PairStep true n D) := A.pair_step_def true n D
  have m := A.pair_step_mono n D
  let dual := fun a b q => ¬ A.PairStep false n D b a q
  have u : DefinedStep r dual := by
    intro I Γ a b c y z t
    exact (A.pair_step_def false n D z y t).neg
  have t : Monotonic r dual := by
    intro a b c d g h x p k
    obtain ⟨i,j,q,u⟩ := k
    exact p ⟨_,_,q,A.step_mono (negRead h) (negRead g) u⟩
  obtain ⟨a,b,c,e⟩ := signed_fixed A.U B d u m t
  refine ⟨a,b,fun q v => (h _).mp ((c q).mp v).1,?_,?_⟩
  · intro p t pl tm
    obtain ⟨q,o⟩ := ordered A.U p t
    rw [← o.entry A.U a,c,A.pair_step_iff o]
    exact ⟨And.right,fun k => ⟨(h _).mpr ⟨_,pl,_,tm,o⟩,k⟩⟩
  intro p t pl tm
  obtain ⟨q,o⟩ := ordered A.U p t
  rw [← o.entry A.U b,e]
  unfold dual
  rw [A.pair_step_iff o]
  exact ⟨And.right,fun k => ⟨(h _).mpr ⟨_,pl,_,tm,o⟩,k⟩⟩

end Presentation
end
end F1PA.Sets
