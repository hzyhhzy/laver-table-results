import F1PA.ProtectGuard
/-! The forbidden tuple of §10. It has exactly six new pairs;
the initial pair is deliberately not tested for low qualification.
Actions below are on labels at a *common* final slot. The laws
are needed only at the points indicated, not on saturated entries. -/
namespace F1PA.Protect
open LTF.A.Model
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 6000
variable {M W X Y : Type} [Ops M]
variable {k n m g d h t : M} {x y z u : W}
variable {P Q R T U V : W → Prop}

open Path
variable {F : Path M W}

variable {e : Bool}


structure Box where
  L : Type
  low : L → Prop
  sub : L → L → Prop
  first : L
  second : L
  reject : L → L → Prop

namespace Box
variable (B : Box)
def ok (x : B.L × B.L) := B.low x.1 ∧ B.low x.2
def below (x y : B.L × B.L) := B.sub x.1 y.1 ∧ B.sub x.2 y.2
abbrev start := (B.first,B.second)

def bad :=
  ∃ a b c d f g : B.L × B.L,
    B.ok a ∧ B.ok b ∧ B.ok c ∧ B.ok d ∧ B.ok f ∧ B.ok g ∧
    B.below B.start a ∧ B.below b a ∧ B.below b c ∧
    B.below d c ∧ B.below d f ∧ B.below g f ∧ B.reject g.1 g.2

/-- The Q,I,J',M actions of §12.1 on the indicated cells. 'plain'
is the extension of the old label, 'shifted' the extension of Px.
Only qualified points are required to be reflexive. -/
structure Route where
  plain : B.L
  shifted : B.L
  y : B.L
  Q : B.L → B.L
  I : B.L → B.L
  J : B.L → B.L
  A : B.L → B.L
  start_x : B.first = A (Q plain)
  start_y : B.second = Q y
  refl : ∀ t, B.low t → B.sub t t
  smallQ : ∀ t, t = plain ∨ t = y ∨ t = shifted → B.sub (Q t) t
  smallI : ∀ t, t = plain ∨ t = y ∨ t = shifted ∨ t = J plain → B.sub (I t) t
  monoA : ∀ t, t = Q plain ∨ t = I plain → B.sub t plain → B.sub (A t) (A plain)
  monoJ : B.sub (Q plain) plain → B.sub (J (Q plain)) (J plain)
  actI : A (I plain) = I (J plain)
  actQ : J (Q plain) = Q shifted
  front : ∀ t, t = plain ∨ t = Q plain ∨ t = I plain → B.low (A t)
  middle : B.low (J plain)
  back : ∀ t, t = shifted ∨ t = Q shifted ∨ t = I shifted → B.low t
  last : ∀ t, t = y ∨ t = I y → B.low t

variable {B}
/-- The comparison used to transfer the sign at (Px,y) back
to the actual command on (M(Qx),Qy). -/
theorem Route.conflict (K : B.Route) (r : B.reject (K.I K.shifted) (K.I K.y)) : B.bad := by
  let a := K.plain
  let b := K.shifted
  let y := K.y
  have iy := K.last (K.I y) (.inr rfl)
  have yy := K.refl _ iy
  refine ⟨(K.A a,y),(K.A (K.I a),K.I y),(K.J a,K.I y),(K.Q b,K.I y),
    (b,K.I y),(K.I b,K.I y),?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,r⟩
  · exact ⟨K.front _ (.inl rfl),K.last _ (.inl rfl)⟩
  · exact ⟨K.front _ (.inr (.inr rfl)),iy⟩
  · exact ⟨K.middle,iy⟩
  · exact ⟨K.back _ (.inr (.inl rfl)),iy⟩
  · exact ⟨K.back _ (.inl rfl),iy⟩
  · exact ⟨K.back _ (.inr (.inr rfl)),iy⟩
  · unfold below start
    simp only [K.start_x,K.start_y]
    exact ⟨K.monoA _ (.inl rfl) (K.smallQ _ (.inl rfl)),K.smallQ _ (.inr (.inl rfl))⟩
  · exact ⟨K.monoA _ (.inr rfl) (K.smallI _ (.inl rfl)),K.smallI _ (.inr (.inl rfl))⟩
  · exact ⟨K.actI.symm ▸ K.smallI _ (.inr (.inr (.inr rfl))),yy⟩
  · exact ⟨K.actQ ▸ K.monoJ (K.smallQ _ (.inl rfl)),yy⟩
  · exact ⟨K.smallQ _ (.inr (.inr rfl)),yy⟩
  exact ⟨K.smallI _ (.inr (.inr (.inl rfl))),yy⟩

end Box

end
end F1PA.Protect
