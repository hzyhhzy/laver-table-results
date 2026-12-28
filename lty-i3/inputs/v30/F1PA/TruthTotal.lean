import F1PA.TruthCases
/-! The language's least-closure property proves that every well-formed
formula and every assignment receive exactly one of the two signs. -/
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

theorem Lang.induction (Zf : PureZF r) (L : Lang r n l) {P : X → Prop}
    (h : Local r (Root id) P)
    (atom : ∀ a b p, r a n → r b n → Node0 r p a b ∨ Node1 r p a b → P p)
    (neg : ∀ a p, r a l → P a → Tag2 r p a → P p)
    (imp : ∀ a b p, r a l → P a → r b l → P b → Node3 r p a b → P p)
    (all : ∀ a b p, r a n → r b l → P b → Node4 r p a b → P p) :
    ∀ p, r p l → P p := by
  obtain ⟨D,g⟩ := Local.set Zf l h
  have closed : Closed r n D := by
    refine ⟨?_,?_,?_,?_⟩
    · rintro a b p ⟨u,v,q⟩
      exact (g _).mpr ⟨L.1.1 _ _ _ ⟨u,v,q⟩,atom _ _ _ u v q⟩
    · rintro a p ⟨m,q⟩
      obtain ⟨u,x⟩ := (g _).mp m
      exact (g _).mpr ⟨L.1.2.1 _ _ ⟨u,q⟩,neg _ _ u x q⟩
    · rintro a b p ⟨m,t,q⟩
      obtain ⟨u,x⟩ := (g _).mp m
      obtain ⟨v,y⟩ := (g _).mp t
      exact (g _).mpr ⟨L.1.2.2.1 _ _ _ ⟨u,v,q⟩,imp _ _ _ u x v y q⟩
    rintro a b p ⟨u,t,q⟩
    obtain ⟨v,y⟩ := (g _).mp t
    exact (g _).mpr ⟨L.1.2.2.2 _ _ _ ⟨u,v,q⟩,all _ _ _ u v y q⟩
  exact fun p m => ((g p).mp (L.2 D closed p m)).2

namespace Presentation
variable [IsPA M] (A : Presentation r w M)

theorem TruthPair.total (L : Lang r n l) (H : A.TruthPair n D l S₁ S₂) :
    ∀ p, r p l → ∀ t, Maps r t n D → (At r S₂ p t ↔ ¬At r S₁ p t) := by
  refine L.induction A.U (P:=fun p => ∀ t, Maps r t n D → (At r S₂ p t ↔ ¬At r S₁ p t)) ?_ ?_ ?_ ?_ ?_
  · apply Local.all
    apply Local.imp (Local.maps (Var.top _) (.const _) (.const _))
    exact (Local.at_ (.const _) (Var.root id).wk (Var.top _)).iff
      (Local.at_ (.const _) (Var.root id).wk (Var.top _)).neg
  · intro a b p u v q t m
    have k := L.1.1 _ _ _ ⟨u,v,q⟩
    rw [H.no _ _ k m,H.yes _ _ k m]
    rcases q with q|q
    · rw [A.case0 q,A.case0 q]
    rw [A.case1 q,A.case1 q]
  · intro a p u h q t m
    have k := L.1.2.1 _ _ ⟨u,q⟩
    rw [H.no _ _ k m,H.yes _ _ k m,A.case2 q,A.case2 q]
    change (¬¬At r S₁ a t) ↔ ¬At r S₂ a t
    rw [h _ m]
  · intro a b p u h v g q t m
    have k := L.1.2.2.1 _ _ _ ⟨u,v,q⟩
    rw [H.no _ _ k m,H.yes _ _ k m,A.case3 q,A.case3 q]
    simp [SignedAt,h t m,g t m]
  intro a b p u v g q t m
  have k := L.1.2.2.2 _ _ _ ⟨u,v,q⟩
  rw [H.no _ _ k m,H.yes _ _ k m,A.case4 q,A.case4 q]
  apply not_congr
  apply forall_congr'
  intro y
  apply imp_congr_right
  intro z
  change (¬At r S₂ b y) ↔ At r S₁ b y
  rw [g y z.1,Classical.not_not]

theorem TruthPair.table (L : Lang r n l) (H : A.TruthPair n D l S₁ S₂) :
    Table r n D l S₁ := by
  refine ⟨H.clean,?_⟩
  intro t m
  have f := TruthPair.total A L H
  refine ⟨?_,?_,?_,?_,?_⟩
  · rintro i j p ⟨u,v,q⟩
    exact (H.yes p t (L.1.1 i j p ⟨u,v,.inl q⟩) m).trans (A.case0 q)
  · rintro i j p ⟨u,v,q⟩
    exact (H.yes p t (L.1.1 i j p ⟨u,v,.inr q⟩) m).trans (A.case1 q)
  · rintro a p ⟨u,q⟩
    exact ((H.yes p t (L.1.2.1 _ _ ⟨u,q⟩) m).trans (A.case2 q)).trans (f a u t m)
  · rintro a b p ⟨u,v,q⟩
    rw [H.yes _ _ (L.1.2.2.1 _ _ _ ⟨u,v,q⟩) m,A.case3 q]
    change At r S₂ a t ∨ At r S₁ b t ↔ _
    rw [f a u t m]
    exact ⟨fun h x => h.resolve_left (fun g => g x),fun h => (Classical.em (At r S₁ a t)).elim (fun x => .inr (h x)) Or.inl⟩
  rintro i a p ⟨u,v,q⟩
  exact (H.yes p t (L.1.2.2.2 _ _ _ ⟨u,v,q⟩) m).trans (A.case4 q)

end Presentation

theorem Frame.satisfaction (H : Frame r V) (dv : r D V) (z : NatSet r n) (L : Lang r n l) :
    ∃ t, Table r n D l t := by
  obtain ⟨w,e⟩ := omega_exists H.zf V
  obtain ⟨M,ops,pa,⟨A⟩⟩ := arithmetic_exists X r H.zf w e
  obtain ⟨a,b,t⟩ := A.truth_pair H dv z l
  exact ⟨a,Presentation.TruthPair.table A L t⟩

end
end F1PA.Sets
