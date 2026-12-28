import F1PA.CutRow
/-! Section 19.1. The row of old ordinals represents an ordinal. Its
position supplies the strict inequality at the next cut. -/
namespace F1PA.Labels
open F1PA.Sets Board
noncomputable section
set_option maxHeartbeats 2700000
set_option maxRecDepth 6200
variable {X Z M : Type} {x y z a b c d e u v p q t j : X}
variable {r : Z → Z → Prop} {D E U V F Y W : Z}

namespace Arena
variable {H : Arena X} {f : X → X}

variable {K : Interpretation H r}
open LTF.A.Model (Ops IsPA le lt add S num le_add_left le_add_right le_trans
  le_refl lt_succ_self le_of_lt succ_add add_succ zero_add add_zero)
variable {N : Type} [Ops N] {i n m t₀ o : N}

variable {w k θ : Z} {A : Presentation r w N}

namespace Interpretation
theorem Valid.lower (L : K.Valid c U) (R : (H.part c).Rich)
    (i : H.Within a c) (down : ∀ x y, H.below x a → H.child y x → H.below y a)
    (v : K.names a x V) (q : r D V) : ∃ y, K.names a y D := by
  obtain ⟨p,g,rfl⟩ := v
  obtain ⟨y,t,w,rfl⟩ := L.onto (L.trans _ (L.image (i _ p) g) _ q)
  let l : H.Cut c := ⟨x,i _ p⟩
  let m : H.Cut c := ⟨y,t⟩
  obtain ⟨u,d,s⟩ := (L.mem m l w g).mp q
  have k := (L.well u).mp (R.hereditary ((L.well l).mpr g) d)
  exact ⟨u.val,down _ _ p d,k,((L.eq m u w k).mpr s).symm⟩

theorem Valid.ordinal (L : K.Valid c U) (R : (H.part c).Rich)
    (Zf : LTF.HUGE.Standard.PureZF r) (i : H.Within a c)
    (down : ∀ x y, H.below x a → H.child y x → H.below y a)
    (v : K.boundary a V) : Ordinal r V := by
  have h : ∀ z, r z V → Ordinal r z := by
    intro z p
    obtain ⟨x,⟨_,_,rfl⟩,o⟩ := (v _).mp p
    exact o
  refine ⟨?_,fun _ p => (h _ p).1,fun _ p _ q => (h _ p).compare Zf (h _ q)⟩
  intro b e d m
  obtain ⟨x,t,_⟩ := (v _).mp e
  obtain ⟨y,u⟩ := L.lower R i down t m
  exact (v d).mpr ⟨y,u,show Ordinal r (K.val y) from u.2.2.symm ▸ (h _ e).lower m⟩

theorem boundary.unique (Zf : LTF.HUGE.Standard.PureZF r)
    (q : K.boundary a U) (v : K.boundary a V) : U = V :=
  Sets.ext Zf fun z => (q z).trans (v z).symm

theorem Valid.cut (L : K.Valid c U) (i : H.Within a c) (j : H.Within b c)
    (p : K.Row a b c (Ordinal r)) :
    ∃ D, K.boundary a D ∧ ∃ x, K.names b x D := by
  obtain ⟨x,h,w,t⟩ := L.collect i j p
  exact ⟨_,t,_,h,w,rfl⟩

theorem boundary.contains (v : K.boundary a V) (o : Ordinal r D)
    (p : ∃ x, K.names a x D) : r D V := by
  obtain ⟨x,m⟩ := p
  exact (v D).mpr ⟨x,m,show Ordinal r (K.val x) from m.2.2.symm ▸ o⟩
end Interpretation
end Arena
end
end F1PA.Labels
