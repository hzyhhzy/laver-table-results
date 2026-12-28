import F1PA.CutStrict
/-! Recover the ordinal cut and its location from the previous
rank segment. Indices and levels can be nonstandard. -/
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


theorem ordinal_cut (U : LTF.HUGE.Standard.PureZF r) (o : Ordinal r θ)
    (l : Level r θ D) (p : K.represents a D) : K.boundary a θ := by
  intro z
  constructor
  · intro j
    obtain ⟨x,q,_⟩ := (p _).mp (l.contains U o.1 _ j)
    exact ⟨x,q,show Ordinal r (K.val x) from q.2.2.symm ▸ o.lower j⟩
  rintro ⟨x,g,u⟩
  apply l.ord_height U o
  · rw [← g.2.2]; exact u
  exact (p _).mpr ⟨_,g,trivial⟩

theorem subset_of_within (j : H.Within a b)
    (h : K.represents a U) (q : K.represents b V) : Sub r U V := by
  intro z m
  obtain ⟨x,⟨v,p,t⟩,_⟩ := (h z).mp m
  exact (q z).mpr ⟨x,⟨j x v,p,t⟩,trivial⟩

structure Index (T : Tower K) (A : Presentation r w N) where
  start : N
  zeta : N → X
  high : N → X
  record : N → N → X
  act : N → N → X → X

namespace Index
variable {I : Index T A}
def active (I : Index T A) (i n : N) := le I.start (add i n)

structure Heights (I : Index T A) (m : N) where
  cap : N → Z
  region : N → Z
  source : Frame r T.src
  old : r T.small T.src
  zf : (H.part T.c).Rich
  segment : ∀ t, le t (S m) → K.represents (I.high t) (region t)
  lim : ∀ t, le t (S m) → Limit r (cap t)
  level : ∀ t, le t (S m) → Level r (cap t) (region t)
  big : r w (cap (num 0))
  early : ∀ t, le t (S m) → H.Within (I.high t) T.lo
  before : ∀ i, H.Within (I.zeta i) (I.high (num 0))
  down : ∀ i x y, H.below x (I.zeta i) → H.child y x → H.below y (I.zeta i)
  rows : ∀ i, K.Row (I.zeta i) (I.zeta (S i)) T.c (Ordinal r)

namespace Heights
variable (B : Heights I m)
open LTF.A.Model (zero_le)
include B

theorem inSmall (s : le t₀ (S m)) : Sub r (B.region t₀) T.small :=
  subset_of_within (B.early _ s) (B.segment _ s) T.low.exact

theorem inSource (s : le t₀ (S m)) : r (B.cap t₀) T.src :=
  B.source.sub B.old fun x p => B.inSmall s x
    ((B.level _ s).contains A.U (B.lim _ s).1.1 x p)

theorem highCut (s : le t₀ (S m)) : K.boundary (I.high t₀) (B.cap t₀) :=
  ordinal_cut A.U (B.lim _ s).1 (B.level _ s) (B.segment _ s)

variable [IsPA N]
theorem beforeSrc (i : N) : H.Within (I.zeta i) T.c :=
  ((B.before i).trans (B.early _ (zero_le _))).trans T.sub₁

theorem one (i : N) : ∃ a, K.boundary (I.zeta i) a ∧ Ordinal r a ∧
    ∃ x, K.names (I.zeta (S i)) x a := by
  obtain ⟨D,v,p⟩ := T.origin.cut (B.beforeSrc i) (B.beforeSrc (S i)) (B.rows i)
  exact ⟨_,v,T.origin.ordinal B.zf A.U (B.beforeSrc i) (B.down i) v,p⟩

end Heights
end Index
end Tower
end Arena
end
end F1PA.Labels
