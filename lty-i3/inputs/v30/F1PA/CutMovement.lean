import F1PA.CutShift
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


namespace Index
variable {I : Index T A}
open LTF.A.Model (zero_le lt_succ succ_lt_succ)

variable [IsPA N] {v d : Z}
variable (B : Heights I m) (C : Shifts I m) (R : Readout I)
variable (ks : ∀ p, r p k ↔ I.firstSet p) (ds : ∀ p, r p d ↔ I.quad p)

include B C R ds
theorem high_motion (p : I.active i n) (u : le t₀ m) :
    (I.layer v d).point i n (B.cap t₀) (B.cap (S t₀)) := by
  have a := extend_le u
  have b := widen u
  apply (point ds p).mpr
  exact (C.step p).boundary (R.first p) (B.inSource a) (C.advances p _ u)
    (((B.early _ a).trans T.sub₁).trans T.sub₂)
    ((((B.early _ b).trans T.sub₁).trans T.sub₂).trans T.sub₃) (B.highCut a) (B.highCut b)

include ks
theorem motion (p : I.active i (S n)) (u : le t₀ n)
    (a : At r k (A.bar (add i t₀)) U) (b : At r k (A.bar (S (add i t₀))) V) :
    (I.layer v d).point i (S n) U V := by
  have l := (pairAt ks trivial).mp a
  have z := (pairAt ks trivial).mp b
  apply (point ds p).mpr
  exact (C.step p).boundary (R.first p) (B.source.trans _ (B.inSource (zero_le _)) _ (B.bound l))
    (C.moves p _ u) ((B.beforeSrc _).trans T.sub₂)
    (((B.beforeSrc _).trans T.sub₂).trans T.sub₃) l z

theorem fixed (p : I.active i n) (a : At r k (A.bar i) U) (t : r D U) :
    (I.layer v d).point i n D D :=
  (point ds p).mpr ((C.step p).fixed (R.first p) ((pairAt ks trivial).mp a)
    (B.beforeSrc _) (C.low p) t)

theorem marked (a : At r k (A.bar (add i t₀)) U) (l : Level r U D) (o : N) :
    ∃ n, le o n ∧ Nonempty (Marked r T.src T.dst D E
      ((I.layer v d).point (num 0) (add i (S n)))
      ((I.layer v d).point i (S n)) ((I.layer v d).point (S i) n)) := by
  let n := add I.start o
  have p : I.active i (S n) := active.more (n:=n) (le_trans (le_add_right ..) (le_add_left ..))
  refine ⟨n,le_add_left ..,⟨?_⟩⟩
  have h := B.bound ((pairAt ks trivial).mp a)
  have q := zero_le (S m)
  have d' := (B.level _ q).below A.U (B.lim _ q).1 h l
  exact (C.step p.cap).marked (R.first p.cap) (C.step p) (R.first p) (C.step p.turn)
    (R.first p.turn) (R.second p) (point ds p.cap) (point ds p) (point ds p.turn)
    (fun x u => B.inSmall q x (d' _ u))
end Index
end Tower
end Arena
end
end F1PA.Labels
