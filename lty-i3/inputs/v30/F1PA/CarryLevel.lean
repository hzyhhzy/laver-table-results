import F1PA.RelativeLevel
/-! Elementary maps carry actual lower ranks to the correct ranks. -/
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

theorem Elem.level_pair (Zf : PureZF r) (L : Frame r U) (H : Frame r V)
    (E : Elem r F U V) (m : At r F a b) (t : At r F x y) :
    Level r a x ↔ Level r b y := by
  obtain ⟨w,hw⟩ := omega_exists Zf x
  obtain ⟨M,ops,pa,⟨A⟩⟩ := arithmetic_exists X r Zf w hw
  let α : InSet r U := ⟨a,E.1.1.dom m⟩
  let β : InSet r V := ⟨b,E.1.2 _ _ m⟩
  let χ : InSet r U := ⟨x,E.1.1.dom t⟩
  let ψ : InSet r V := ⟨y,E.1.2 _ _ t⟩
  let s := fun i : Nat => if i = 0 then α else χ
  let u := fun i : Nat => if i = 0 then β else ψ
  have q : ∀ i, At r F (s i).val (u i).val := by
    intro i
    dsimp only [s,u]
    split
    · exact m
    exact t
  have z := A.carry_view E q
    (view_Level (r:=Rel r U) (show Slot (N 2) s (N 0) α from ⟨by decide,rfl⟩)
      (show Slot (N 2) s (N 1) χ from ⟨by decide,rfl⟩))
    (view_Level (r:=Rel r V) (show Slot (N 2) u (N 0) β from ⟨by decide,rfl⟩)
      (show Slot (N 2) u (N 1) ψ from ⟨by decide,rfl⟩))
  exact (L.level α χ).symm.trans (z.trans (H.level β ψ))

theorem Elem.carry_level (Zf : PureZF r) (lim : Limit r θ) (L : Level r θ U)
    (hi : Limit r η) (H : Level r η V) (E : Elem r F U V) (dt : r d θ)
    (D' : Level r d D) (fd : At r F d e) :
    r e η ∧ ∃ W, Level r e W ∧ At r F D W := by
  obtain ⟨w,hw⟩ := omega_exists Zf θ
  obtain ⟨M,ops,pa,⟨A⟩⟩ := arithmetic_exists X r Zf w hw
  have m := A.carry_ordinal (L.transitive lim.1.1) (H.transitive hi.1.1) E fd (lim.1.lower dt)
  obtain ⟨W,q⟩ := E.1.1.get (L.member Zf lim.1 dt D')
  exact ⟨H.ord_height Zf hi.1 m (E.1.2 _ _ fd),W,
    (E.level_pair Zf ⟨Zf,_,lim,L⟩ ⟨Zf,_,hi,H⟩ fd q).mp D',q⟩

theorem Core.power_level (C : Core r w l v j k p) [IsPA M] (A : Presentation r w M)
    {i : M} (h : At r k (A.bar i) θ) (q : At r k (A.bar (S i)) η)
    (L : Level r θ U) (H : Level r η V) (f' : At r p (A.bar i) f) :
    At r f U V := by
  obtain ⟨_,W,u,t⟩ := (C.element A f').carry_level A.U C.2.1 C.2.2.2.1 C.2.1
    C.2.2.2.1 (C.orbit.1.2 _ _ h) L (C.shift A (le_refl _) f' h q)
  exact u.unique A.U (C.limits A q).1.1 H ▸ t

end
end F1PA.Sets
