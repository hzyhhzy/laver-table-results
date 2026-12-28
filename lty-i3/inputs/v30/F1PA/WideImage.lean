import F1PA.FromInterpolation
/-! A single sufficiently high image determines the whole local product.
No uniform choice of small interpolation maps is required. -/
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
theorem TraceSlice.agree (p : TraceSlice r U R s) (h : TraceSlice r V R t) (d : Sub r U V) :
    Match r U s t := fun q m => (p.match_ _ m).trans ((h.match_.down d) q m).symm

namespace Presentation
variable [IsPA M] (A : Presentation r w M)
include A

theorem wide_image (lim : Limit r θ) (L : Level r θ U)
    (E : Elem r F U V) (tr : Trans r V) (uv : Sub r U V)
    (m : MemTrace r U F R) (hd : r d θ) (Z : Level r d D)
    (F₀ : At r F D W) (big : Sub r U W) (g : TraceSlice r D T' s)
    (v : At r F s G) (c : Clean r U Y) (t : Match r U Y G) :
    Compose r θ U R T' Y := by
  have tu := L.transitive lim.1.1
  refine ⟨c,?_⟩
  intro a ha B l q qB z u
  have zu := u.mem A.U lim L ha l
  have qu := qB.mem A.U lim L ha l
  obtain ⟨x,hx⟩ := E.1.1.get zu
  rw [m.at_value A.U E.1.1 zu qu hx,t q (show Rectangle r U q by
    obtain ⟨a,b,h,k,o⟩ := qB
    have h' := L.below A.U lim.1 ha l
    exact ⟨a,b,h' _ h,h' _ k,o⟩)]
  have small (p : Sub r B D) : r q G ↔ r q x := by
    obtain ⟨N,fN⟩ := E.1.1.get (L.member A.U lim.1 ha l)
    have h := A.carry_match tu tr E fN hx v (u.agree g p)
    have l' := A.rank_image_over lim L tu (fun _ k => k) uv E ha l fN
    exact (h.down l' q qB).symm
  rcases lim.1.2.2 _ ha _ hd with h|h|h
  · exact small (Z.below A.U (lim.1.lower hd) h l)
  · subst a
    have eq := l.unique A.U (lim.1.2.1 _ hd) Z
    apply small
    rw [eq]
    exact fun _ r => r
  have p := l.below A.U (lim.1.lower ha) h Z
  have H := A.carry_match tu tr E F₀ v hx (g.agree u p)
  exact H.down big q (by
    obtain ⟨x,y,h,k,o⟩ := qB
    have l' := L.below A.U lim.1 ha l
    exact ⟨x,y,l' _ h,l' _ k,o⟩)

end Presentation
end
end F1PA.Sets
