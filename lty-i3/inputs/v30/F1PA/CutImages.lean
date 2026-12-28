import F1PA.CutAction
/-! Only the source needs a low representative. On the target side
use (13) at fresh inputs. -/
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


def Step.marked (s : T.Step f) (a : T.first p f) (b : T.Step g)
    (d : T.first z g) (e : T.Step h) (u : T.first q h) (m : T.second (f z) h)
    (j : ∀ {x y}, J x y ↔ T.reads p x y)
    (g₀ : ∀ {x y}, P x y ↔ T.reads z x y)
    (g₁ : ∀ {x y}, Q x y ↔ T.reads q x y) (low : Sub r D T.small) :
    Marked r T.src T.dst D E J P Q where
  Small := H.Cut T.c
  Big := H.Cut T.d
  B := H.part T.c
  C := H.part T.d
  old := T.origin.model
  new := T.target.model
  lift := push s.elem s.atSrc
  low := fun x y => H.marked T.lo z x.val y.val
  high := fun x y => H.marked (f T.lo) (f z) x.val y.val
  preserves := restrict s.elem s.atSrc (H.mark_compat f T.lo z)
  acts := fun x w => j.mpr (s.graph a (x:=x.val) ⟨x.property,(T.origin.well x).mp w,rfl⟩)
  source := by
    intro v w
    obtain ⟨x,o,t,hx⟩ := T.low.onto (low _ w)
    have k := T.sub₁ _ o
    have l := b.atLow o
    exact ⟨⟨_,k⟩,⟨_,l⟩,(T.origin.well _).mpr t,(T.origin.well _).mpr (b.good k t),hx,
      ⟨o,(d _ _ k (T.sub₂ _ l)).mpr rfl⟩,g₀.mpr (b.graph d (x:=x) ⟨k,t,hx⟩)⟩
  target := by
    intro x y w _ _ r'
    have i := r'.1
    rw [s.before] at i
    have eq := (m _ _ x.property (T.sub₃ _ y.property)).mp r'.2
    apply g₁.mpr
    change T.reads q (K.val x.val) (K.val y.val)
    rw [eq]
    exact e.graph u (x:=x.val) ⟨i,(T.target.well _).mp w,rfl⟩

theorem square {z' : X} (s : T.Step f) (p₀ : T.first p f)
    (b : T.Step g) (p₁ : T.first z g) (e : T.Step h) (p₂ : T.first z' h)
    (q : ∀ x, H.below x T.lo → f (h x) = h (g x))
    (low : r D T.small) (wx : T.reads z' D E) (wy : T.reads z D U)
    (wv : T.reads p E V) (wt : T.reads z' U F) : V = F := by
  obtain ⟨x,o,t,d⟩ := T.low.onto low
  have k := T.sub₁ _ o
  have ex := e.value p₂ (x:=x) ⟨k,t,d⟩ wx
  have ey := b.value p₁ (x:=x) ⟨k,t,d⟩ wy
  have a := s.value p₀ (x:=h x) ⟨e.atLow o,e.good k t,ex⟩ wv
  have j := e.value p₂ (x:=g x) ⟨b.atLow o,b.good k t,ey⟩ wt
  exact a.symm.trans ((congrArg K.val (q _ o)).trans j)
end Tower
end Arena
end
end F1PA.Labels
