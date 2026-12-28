import F1PA.CutTower
/-! An ambient shift gives the higher label map and its action on
the source rank. Uniqueness descends through bisimulation. -/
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

namespace Tower
variable {T : Tower K} {g h : X → X} {P Q J : Z → Z → Prop}


theorem Step.upper_read (s : T.Step f) (p : T.first z f) (u : r U T.src) :
    T.reads z U V ↔ T.target.model.lifted T.upper.model (push s.elem s.atDst) U V := by
  obtain ⟨x,m⟩ := T.origin.onto u
  let y : H.Cut T.d := ⟨x,T.sub₂ _ m.1⟩
  have b : T.target.model.lifted T.upper.model (push s.elem s.atDst) U (K.val (f x)) :=
    ⟨y,(T.target.well _).mpr m.2.1,m.2.2,rfl⟩
  constructor
  · intro a
    exact s.value p m a ▸ b
  intro a
  have t := T.target.model.lifted_unique T.upper.model (restriction s.elem s.atDst) b a
  exact t ▸ s.graph p m

def Step.action (s : T.Step f) (p : T.first z f) (q : ∀ {a b}, P a b ↔ T.reads z a b) :
    Action r T.src T.dst P where
  Small := H.Cut T.d
  Big := H.Cut T.e
  B := H.part T.d
  C := H.part T.e
  U := T.dst
  V := T.top
  upper := T.right
  upper' := T.last
  original := T.target.model
  shifted := T.upper.model
  f := push s.elem s.atDst
  elem := restriction s.elem s.atDst
  sends := T.target.send T.upper s.elem s.atDst s.atSrc T.right.zf T.sub₂ T.sub₃
    T.mem T.origin.exact T.target.exact
  data := fun _ _ a _ => q.trans (s.upper_read p a)

theorem Step.boundary (s : T.Step f) (p : T.first z f) (u : r D T.src) (h : f a = b)
    (i : ∀ x, H.below x a → H.below x T.d) (j : ∀ x, H.below x b → H.below x T.e)
    (q : K.boundary a D) (t : K.boundary b E) : T.reads z D E :=
  (s.upper_read p u).mpr (T.target.send T.upper s.elem s.atDst h T.right.zf i j
    (T.target.trans _ T.mem _ u) q t)

theorem Step.fixed (s : T.Step f) (p : T.first z f) (a' : K.boundary a D)
    (i : ∀ x, H.below x a → H.below x T.c)
    (g : ∀ x, H.below x a → f x = x) (v : r U D) : T.reads z U U := by
  obtain ⟨x,⟨t,w,k⟩,_⟩ := (a' _).mp v
  have h := s.graph p (U:=U) (x:=x) ⟨i _ t,w,k⟩
  rwa [g _ t,k] at h

end Tower
end Arena
end
end F1PA.Labels
