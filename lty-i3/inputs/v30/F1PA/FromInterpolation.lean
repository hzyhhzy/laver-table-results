import F1PA.ProductCode
/-! Deduce all properties of the trace tables from local interpolation
at each individual critical rank. -/
namespace F1PA.Sets
open LTF.HUGE.Standard (PureZF)
open LTF.HUGE.Standard.Template
open LTF.B.Fm (setAt)
open LaverReflection (T Z N allZ exZ eqZ atZ memZ)
open LTF.A.Model (Ops IsPA num S le lt)
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 5500
variable {X M I J : Type} {r : X → X → Prop} {w v l k p g f u x y z a b c e j : X}
variable {Γ : (I → X) → Prop} {P Q : I → Prop}

open LTF.A.Model (add mul lt_irrefl le_refl zero_le lt_succ lt_of_lt_of_le
 lt_of_le_of_lt le_of_lt lt_succ_self zero_lt_succ le_trans le_of_not_lt not_lt_of_le lt_trans)
variable [Ops M]

variable {θ δ η U V W R T' G H Y d q o s t : X}

variable {a' b' c' f' g' : X}

variable {B D C F K P₁ P₂ P₃ R₁ R₂ R₃ : X}

variable {Y₁ Y₂ Y₃ Y₄ Y₅ : X}
namespace Interpolants
variable (Ω : Interpolants r θ U g) {E : Algebra r}

theorem descent (Zf : PureZF r) (space : E.carrier = Ω.space) (one : E.one = Ω.one)
    (L : OnLevel E θ U) : E.Descent g := by
  obtain ⟨a,ha⟩ := Ω.some_index
  obtain ⟨b,p,q⟩ := Ω.cover _ Ω.base
  refine ⟨Ω.bound,Ω.targets,b,p,q,?_⟩
  intro x m ne t h u
  obtain ⟨_,_,_,_,_,_,s⟩ := Ω.lower _ (space ▸ m) (one ▸ ne) t h u
  obtain ⟨Y,c,_,ct,v,w,app,_⟩ := s _ Ω.base _ ha
  have eq := app.unique Zf Ω.lim Ω.level (L.law m (space.symm ▸ Ω.base))
  exact ⟨c,ct,v,eq ▸ w⟩

variable [IsPA M] (A : Presentation r w M)
include A
theorem geometry (space : E.carrier = Ω.space) (one : E.one = Ω.one)
    (L : OnLevel E θ U) : Geometry E θ U := by
  have inc := Ω.level.contains A.U Ω.lim.1.1
  have quiet : Quiet r θ E.one := by
    intro x hx h
    exact irreflexive A.U _ ((L.id.at_ A.U (inc _ hx) (inc _ hx)).mp h)
  refine ⟨L,?_,?_,?_⟩
  · intro R a h d
    have n : R ≠ E.one := fun eq => quiet _ d.1 (eq ▸ d.2.1)
    obtain ⟨_,_,t,_,e,m⟩ := Ω.lift (space ▸ h) (one ▸ n)
    exact A.critical_limit Ω.lim.1 Ω.level t e m d
  · intro R δ W h o sub k q
    by_cases n : R = E.one
    · subst R; exact Match.refl _ _
    obtain ⟨_,_,t,_,e,m⟩ := Ω.lift (space ▸ h) (one ▸ n)
    exact A.trace_fixed Ω.lim Ω.level t e m o.1 sub k q L.id
  · intro R S a b h u c m
    by_cases n : R = E.one
    · subst R
      rw [E.unit u] at m
      have d := m.unique Ω.lim.1 (.inl c)
      subst b
      exact fun x hx => L.id.at_ A.U (inc _ c.1) (inc _ hx)
    obtain ⟨_,_,t,_,e,q⟩ := Ω.lift (space ▸ h) (one ▸ n)
    exact A.critical_image Ω.lim Ω.level t q e (L.law h u) c m

include Ω in
theorem realize : ∃ E : Algebra r, Geometry E θ U ∧ r g E.carrier ∧ E.Descent g := by
  obtain ⟨E,s,o,l⟩ := Ω.into_algebra A
  exact ⟨E,Ω.geometry A s o l,s.symm ▸ Ω.base,Ω.descent A.U s o l⟩

end Interpolants

def LocalInterpolation : Prop :=
  ∀ (X : Type) (r : X → X → Prop) (w l v j k p : X), PureZF r → Core r w l v j k p →
    ∀ i, r i w → ¬ Empty r i → ∀ a θ U g, (∃ o, Empty r o ∧ At r k o a) →
      At r k i θ → Generator r l v j a θ U g → Nonempty (Interpolants r θ U g)

theorem lifts_of_interpolation (H : LocalInterpolation) : TraceLifts := by
  intro X r w l v j k p Zf C i m n a θ U g z h G
  obtain ⟨Ω⟩ := H X r w l v j k p Zf C i m n a θ U g z h G
  obtain ⟨M,ops,pa,⟨A⟩⟩ := arithmetic_exists X r Zf w C.1
  exact ⟨C.transfer Zf (C.orbit.1.2 _ _ h) Ω.lim G.level G.trace,Ω.realize A⟩

end
end F1PA.Sets

namespace F1PA

theorem upper_of_interpolation (H : Sets.LocalInterpolation) :
    Laver.Arith.PA ((RF .seg).imp Tot) :=
  upper_of_lifts (Sets.lifts_of_interpolation H)

theorem from_interpolation (C : Reading.Construction .cone) (H : Sets.LocalInterpolation) :
    Target := from_lifts C (Sets.lifts_of_interpolation H)

end F1PA
