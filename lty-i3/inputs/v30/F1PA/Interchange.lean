import F1PA.Interpolation
/-! Prove the interchange law on each query by evaluating both sides
at the same segment and using one commuting square. -/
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
variable (Ω : Interpolants r θ U g) [IsPA M] (A : Presentation r w M)
include A

theorem local_interchange (p : r R₁ Ω.space) (n : R₁ ≠ Ω.one) (s : r R₂ Ω.space)
    (h₁ : Compose r θ U R₁ R₂ Y₁) (h₂ : Compose r θ U R₁ R₃ Y₂)
    (h₃ : Compose r θ U R₂ R₃ Y₃) (h₄ : Compose r θ U R₁ Y₃ Y₄)
    (h₅ : Compose r θ U Y₁ Y₂ Y₅) (aθ : r a θ) (bv : Level r a B) :
    Match r B Y₄ Y₅ := by
  obtain ⟨b,v,h⟩ := Ω.cover _ p
  obtain ⟨F,V,t,uv,e,m,low⟩ := Ω.lower _ p n _ v h
  obtain ⟨Y,c,_,_,_,_,u,small⟩ := low _ s a aθ
  have eq := u.unique A.U Ω.lim Ω.level h₁
  subst Y
  obtain ⟨d,D,J,K,ad,_,ld,dl,fnj,rj,hk,comm⟩ := small
  obtain ⟨z,hz⟩ := slice_exists A.U B R₃
  have zd := hz.mem A.U ld dl ad bv
  obtain ⟨w,i,j,_,g₁,g₂,g₃,g₄⟩ := comm z zd
  have ext : ExtendsTrace r U R₁ F :=
    ⟨m,U,V,fun _ h => h,uv,Ω.level.transitive Ω.lim.1.1,t,e⟩
  have lhs : Match r B Y₃ w := by
    intro q rect
    have qd := rect.mem A.U ld dl ad bv
    rw [h₃.2 _ aθ _ bv q rect z hz,rj z zd q qd]
    refine ⟨?_,fun h => ⟨_,g₁,h⟩⟩
    rintro ⟨y,l,r⟩
    have e : y = w := fnj.unique l g₁
    exact e ▸ r
  have rhs := h₂.image_square A.U Ω.lim Ω.level aθ bv hz ext g₂
  have l := h₄.local_value A Ω.lim Ω.level aθ bv ext lhs g₃
  have r := h₅.local_value A Ω.lim Ω.level aθ bv hk rhs g₄
  exact fun q o => (l q o).trans (r q o).symm

theorem ld (p : r R₁ Ω.space) (s : r R₂ Ω.space) (t : r R₃ Ω.space)
    (h₁ : Compose r θ U R₁ R₂ Y₁) (h₂ : Compose r θ U R₁ R₃ Y₂)
    (h₃ : Compose r θ U R₂ R₃ Y₃) (h₄ : Compose r θ U R₁ Y₃ Y₄)
    (h₅ : Compose r θ U Y₁ Y₂ Y₅) : Y₄ = Y₅ := by
  by_cases n : R₁ = Ω.one
  · subst R₁
    have d := h₁.unique A.U Ω.lim Ω.level (Ω.left_id A.U s)
    have j := h₂.unique A.U Ω.lim Ω.level (Ω.left_id A.U t)
    subst Y₁
    subst Y₂
    have y : r Y₃ Ω.space := by
      obtain ⟨z,m,u⟩ := Ω.total A.U s t
      exact u.unique A.U Ω.lim Ω.level h₃ ▸ m
    exact (h₄.unique A.U Ω.lim Ω.level (Ω.left_id A.U y)).trans
      (h₃.unique A.U Ω.lim Ω.level h₅)
  refine Match.eq A.U ?_ h₄.1 h₅.1
  rintro q ⟨x,y,hx,hy,w⟩
  obtain ⟨a,B,at',d,xb,yb⟩ := Ω.level.both A.U Ω.lim hx hy
  exact Ω.local_interchange A p n s h₁ h₂ h₃ h₄ h₅ at' d q ⟨x,y,xb,yb,w⟩

end Interpolants
end
end F1PA.Sets
