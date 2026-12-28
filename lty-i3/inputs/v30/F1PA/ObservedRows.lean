import F1PA.CriticalSupremum
/-! Input at the finite cuts. Neither the supremum of the critical
sequence nor its rank or cofinality is an input. -/
namespace F1PA.Sets
open LTF.HUGE.Standard (PureZF)
open LTF.A.Model (Ops IsPA num S add le lt lt_succ_self lt_succ le_of_lt le_trans le_refl
  le_of_not_lt lt_of_lt_of_le lt_of_le_of_lt zero_le add_zero zero_add add_succ succ_add
  add_comm lt_trans add_le_add_left le_add_left le_add_right lt_irrefl not_lt_of_le
  zero_or_succ succ_inj)
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 6500
variable {X M I : Type} {r : X → X → Prop} {w v l k p g f u x y z a b c e j : X}
variable {Γ : Scope I X} [Ops M] {A : Presentation r w M}
variable {i n t m o d : M}


namespace Layer
variable (L : Layer A) {q D E F P B : X}


structure Observed (L : Layer A) (m : M) (k θ : X) where
  cap : M → X
  bottom : X
  base : Level r (cap (num 0)) bottom
  big : r w (cap (num 0))
  height : Limit r θ
  src : Level r θ L.source
  dst : Frame r L.target
  above : r (cap (num 0)) θ
  sequence : Maps r k w (cap (num 0))
  strict : ∀ i a b, At r k (A.bar i) a → At r k (A.bar (S i)) b → r a b
  high : ∀ t, le t (S m) → At r L.high (A.bar t) (cap t)
  unique_high : ∀ t, le t (S m) → ∀ x, At r L.high (A.bar t) x → x = cap t
  contains : ∀ t, le t m → Sub r (cap t) L.source
  action : ∀ i n, L.active i n → Nonempty (Labels.Action r L.source L.target (L.point i n))
  advance : ∀ i n, L.active i n → ∀ t, le t m → L.point i n (cap t) (cap (S t))
  fixed : ∀ i n a, L.active i n → At r k (A.bar i) a → ∀ x, r x a → L.point i n x x
  move : ∀ i n, L.active i (S n) → ∀ t, le t n → ∀ a b,
    At r k (A.bar (add i t)) a → At r k (A.bar (S (add i t))) b → L.point i (S n) a b
  square : ∀ i n, L.active i n → ∀ x y z u h, (r x bottom ∨ ∃ t, lt t m ∧ r x (cap t)) →
    L.point (add i (S n)) (num 0) x y → L.point i (S n) x z →
    L.point i n y u → L.point (add i (S n)) (num 0) z h → u = h
  marked : ∀ i t a b D E, At r k (A.bar (add i t)) a → Level r a D →
    At r k (A.bar (S (add i t))) b → Level r b E → ∀ o, ∃ n, le o n ∧
    Nonempty (Labels.Marked r L.source L.target D E (L.point (num 0) (add i (S n)))
      (L.point i (S n)) (L.point (S i) n))



variable {θ : X} {L}
namespace Observed
variable (H : L.Observed m k θ) [IsPA M]
include H


omit [IsPA M] in
theorem ordinal : Ordinal r (H.cap (num 0)) := H.height.1.lower H.above

theorem initial (x : X) (d : At r k (A.bar (num 0)) x) : ¬r x w := by
  let n := L.start
  have active : L.active (num 0) (S n) := le_trans (le_of_lt (lt_succ_self n)) (le_add_left ..)
  obtain ⟨J⟩ := H.action _ _ active
  obtain ⟨f,j⟩ := L.obtain_section (num 0) (S n)
  have R : RankMap r f L.source L.target :=
    ⟨⟨A.U,_,H.height,H.src⟩,H.dst,(j.lift J).elementary A ⟨A.U,_,H.height,H.src⟩ H.dst⟩
  obtain ⟨y,e⟩ := H.sequence.1.get (A.mem (S (num 0)))
  have h := H.move _ _ active _ (zero_le n)
  rw [add_zero] at h
  intro v
  have eq := R.elem.1.1.unique (j.read.mpr (h _ _ d e)) (R.fixes_nat A ((A.omega _).mp v))
  have rxy := H.strict _ _ _ d e
  rw [eq] at rxy
  exact irreflexive A.U x rxy

theorem build : ∃ l v, Nonempty (L.Data m l v k θ) := by
  obtain ⟨l,p⟩ := critical_sup A H.ordinal H.sequence H.strict
  have h := Ordinal.subset A.U p.limit.1.1 H.ordinal p.below
  have z := h.elim (fun a => H.height.1.1 _ H.above _ a) (fun a => a.symm ▸ H.above)
  obtain ⟨v,V⟩ := H.src.lower A.U H.height.1 z
  have low : Sub r v H.bottom := by
    rcases h with h|h
    · exact H.base.below A.U H.ordinal h V
    have b : Level r l H.bottom := h.symm ▸ H.base
    rw [V.unique A.U p.limit.1.1 b]
    exact fun _ t => t
  refine ⟨l,v,⟨⟨H.cap,p.limit,p.above_omega H.ordinal H.big H.initial,V,
    H.height,H.src,H.dst,z,p.sequence,p.cofinal,H.strict,H.high,H.unique_high,
    p.below,H.contains,H.action,H.advance,H.fixed,H.move,?_,H.marked⟩⟩⟩
  intro i n d x y z u a q
  exact H.square _ _ d _ _ _ _ _ (q.imp_left (low _))

end Observed
end Layer

end
end F1PA.Sets

