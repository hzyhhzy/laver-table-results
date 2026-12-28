import YarnI3.NumericDefinition

/-! Build positive and negative sets by monotone separation and prove their complementarity by internal induction on the whole arithmetic domain. -/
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

namespace Numeric
open LTF.A.Model (Ops IsPA num add S mul lt le pair pow le_refl le_trans zero_le lt_succ_self)
open LTF.B.FromTape.Source (equal member impS negS allS)
open F1PA.Reading (Interpretation put here away)
variable {M I : Type} [Ops M] {w v k u b f g x y z l D V j a q : X} {Γ : Scope I X}
  {A : F1PA.Sets.Presentation r w M}

variable (A : F1PA.Sets.Presentation r w M)

theorem read_mono {a b : X} (h : Sub r a b) (i : M) (f : X) :
    read A true a i f → read A true b i f := by
  rintro ⟨p,u,o⟩
  exact ⟨p,h _ u,o⟩

theorem read_anti {a b : X} (h : Sub r a b) (i : M) (f : X) :
    read A false b i f → read A false a i f :=
  fun k m => k (read_mono A h i f m)

theorem step_at {σ : Bool} {a b : X} {i : M} (o : OP r q (A.bar i) f) :
    OnStep A D σ a b q ↔ Step A D (read A σ a) (read A σ b) i f := by
  refine ⟨?_,fun t => ⟨_,_,o,t⟩⟩
  rintro ⟨j,g,p,h⟩
  obtain ⟨e,rfl⟩ := p.inj o
  exact A.inj e ▸ h

structure Solution (D a b : X) : Prop where
  yes : ∀ i f, Maps r f w D →
    (At r a (A.bar i) f ↔ Step A D (read A true a) (read A true b) i f)
  no : ∀ i f, Maps r f w D →
    (At r b (A.bar i) f ↔ ¬ Step A D (read A false b) (read A false a) i f)

theorem solution (D : X) : ∃ a b, Solution A D a b := by
  obtain ⟨B,h⟩ := maps_bound A.U w D
  obtain ⟨T,u⟩ := pair_bound A.U w B
  let F := OnStep A D true
  let G := fun a b p => ¬ OnStep A D false b a p
  have d : DefinedStep r G := fun x y z => (defined A D false y x z).neg
  have m : Monotonic r F := by
    rintro a b c e p k t ⟨i,f,o,v⟩
    exact ⟨_,_,o,step_mono (read_mono A p) (read_mono A k) v⟩
  have n : Monotonic r G := by
    rintro a b c e p k t l ⟨i,f,o,v⟩
    exact l ⟨_,_,o,step_mono (read_anti A k) (read_anti A p) v⟩
  obtain ⟨a,b,x,y⟩ := signed_fixed A.U T (defined A D true) d m n
  refine ⟨a,b,⟨?_,?_⟩⟩
  · intro i f mf
    obtain ⟨q,o⟩ := ordered A.U (A.bar i) f
    rw [← o.entry A.U,x,and_iff_right (u q _ _ (A.mem i) (h _ mf) o)]
    exact step_at A o
  intro i f mf
  obtain ⟨q,o⟩ := ordered A.U (A.bar i) f
  rw [← o.entry A.U,y,and_iff_right (u q _ _ (A.mem i) (h _ mf) o)]
  exact not_congr (step_at A o)

namespace Solution
variable {A} (h : Solution A D a b) [IsPA M]
include h

theorem complete (i : M) : ∀ f, Maps r f w D →
    (At r b (A.bar i) f ↔ ¬ At r a (A.bar i) f) := by
  let P := fun i => ∀ f, Maps r f w D → (At r b (A.bar i) f ↔ ¬ At r a (A.bar i) f)
  have t : Local r (Root A.bar) P := by
    unfold P
    apply Local.all
    apply Local.imp (Local.maps (Var.top _) (.const _) (.const _))
    exact (Local.at_ (.const _) (Var.root A.bar).wk (Var.top _)).iff
      (Local.at_ (.const _) (Var.root A.bar).wk (Var.top _)).neg
  apply A.strong t _ i
  intro j ih f m
  rw [h.no _ _ m,h.yes _ _ m]
  apply not_congr
  apply step_below _ _ m
  · intro k l g u
    exact (not_congr (ih k l g u)).trans Classical.not_not
  exact fun k l g u => (ih k l g u).symm

theorem equations (i : M) (m : Maps r f w D) :
    At r a (A.bar i) f ↔ Step A D (read A true a) (read A false a) i f :=
  (h.yes i f m).trans (step_below (fun _ _ _ _ => Iff.rfl)
    (fun k _ g u => h.complete k g u) m)
end Solution

end Numeric

end
end YarnI3
