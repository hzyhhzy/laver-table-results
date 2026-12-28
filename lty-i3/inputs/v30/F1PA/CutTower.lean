import F1PA.CutInterpretation
/-! Two successive restrictions and one input cut strictly below the
source. The slot for the record itself need not be in any of them. -/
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


structure Tower (K : Interpretation H r) where
  lo : X
  c : X
  d : X
  e : X
  small : Z
  src : Z
  dst : Z
  top : Z
  low : K.Valid lo small
  origin : K.Valid c src
  target : K.Valid d dst
  upper : K.Valid e top
  sub₁ : ∀ x, H.below x lo → H.below x c
  sub₂ : ∀ x, H.below x c → H.below x d
  sub₃ : ∀ x, H.below x d → H.below x e
  mem : r src dst
  right : Frame r dst
  last : Frame r top

namespace Tower
variable (T : Tower K)
structure Step (T : Tower K) (f : X → X) : Prop where
  elem : H.Shift f
  before : f T.lo = T.c
  atSrc : f T.c = T.d
  atDst : f T.d = T.e

def reads (z : X) (U V : Z) :=
  ∃ x y, K.names T.c x U ∧ K.names T.d y V ∧ H.read z x y

def first (z : X) (f : X → X) :=
  ∀ x y, H.below x T.c → H.below y T.d → (H.read z x y ↔ y = f x)
def second (z : X) (f : X → X) :=
  ∀ x y, H.below x T.d → H.below y T.e → (H.read z x y ↔ y = f x)

variable {T}
theorem Step.atOrigin (s : T.Step f) (u : H.below x T.c) : H.below (f x) T.d :=
  s.atSrc ▸ (s.elem.extra _ _).mp u
theorem Step.atLow (s : T.Step f) (u : H.below x T.lo) : H.below (f x) T.c :=
  s.before ▸ (s.elem.extra _ _).mp u
theorem Step.good (s : T.Step f) (u : H.below x T.c) (a : K.good x) : K.good (f x) :=
  (T.origin.preserved T.target s.elem s.atSrc u).mp a

theorem Step.graph (s : T.Step f) (p : T.first z f) (w : K.names T.c x U) :
    T.reads z U (K.val (f x)) :=
  ⟨_,_,w,⟨s.atOrigin w.1,s.good w.1 w.2.1,rfl⟩,(p _ _ w.1 (s.atOrigin w.1)).mpr rfl⟩

theorem Step.value (s : T.Step f) (p : T.first z f) (w : K.names T.c x U)
    (q : T.reads z U V) : K.val (f x) = V := by
  obtain ⟨y,v,⟨a,b,j⟩,⟨u,g,t⟩,e⟩ := q
  obtain rfl := (p _ _ a u).mp e
  let l : H.Cut T.c := ⟨x,w.1⟩
  let m : H.Cut T.c := ⟨y,a⟩
  have eq := (T.origin.eq l m w.2.1 b).mp (w.2.2.trans j.symm)
  have sim := ((restriction s.elem s.atSrc).sim _ _).mp eq
  exact ((T.target.eq _ _ (s.good w.1 w.2.1) g).mpr sim).trans t

end Tower
end Arena
end
end F1PA.Labels
