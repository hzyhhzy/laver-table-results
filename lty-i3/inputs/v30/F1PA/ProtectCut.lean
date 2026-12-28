import F1PA.ProtectQualified
/-! A way of constructing Block from the geometric compression
lemma with explicit truncated prefixes. -/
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

open F1PA.Reading F1PA.Reading.Rays

structure Cut (F : Path M W) (P Q : W → Prop) (n : M) (x y : W) where
  rays : Rays M
  H : M
  U : M → M
  V : M → M
  a : M
  top : M
  param : rays.Tuple
  bad : rays.Target → (M → M) → rays.Tuple → M → Prop
  edge : rays.Edge H U V
  rank : lt a H
  slot : rays.Slots (U (num 0)) param
  gap : lt top (V (num 0))
  legal : rays.forbids bad a V (rays.stretch param (V (num 0))) → Q y
  lift : ∀ E, rays.survives E top → ∀ z,
    bad (rays.target E) (prefixAt a (rays.go E ∘ U)) (rays.move E param) z →
      ∃ u, F.image x u ∧ F.room u n ∧ P u

theorem Cut.block [IsPA M] (exclude : ∀ x, P x → Q x → False)
    (cuts : ∀ {a x y}, F.step (S a) x y → Nonempty (Cut F P Q a x y)) :
    F.Block P Q := by
  refine ⟨exclude,?_⟩
  intro a x y s h
  obtain ⟨c⟩ := cuts s
  obtain ⟨E,k,z,v⟩ := Rays.counter c.edge c.slot c.rank (fun b => h (c.legal b))
  exact c.lift E (k _ c.gap) z v

end
end F1PA.Protect
