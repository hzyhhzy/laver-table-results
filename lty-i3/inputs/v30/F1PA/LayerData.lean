import F1PA.LabelAction
/-! Inputs at the three collections of §19.3. The exchange
requirement only concerns the indicated lower ranks. -/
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
variable {i n t m o : M}


namespace Layer
variable (L : Layer A) {q D E F P B : X}


structure Data (L : Layer A) (m : M) (l v k θ : X) where
  cap : M → X
  limit : Limit r l
  big : r w l
  rank : Level r l v
  height : Limit r θ
  src : Level r θ L.source
  dst : Frame r L.target
  above : r l θ
  sequence : Maps r k w l
  cofinal : ∀ a, r a l → ∃ i b, At r k (A.bar i) b ∧ r a b
  strict : ∀ i a b, At r k (A.bar i) a → At r k (A.bar (S i)) b → r a b
  high : ∀ t, le t (S m) → At r L.high (A.bar t) (cap t)
  unique_high : ∀ t, le t (S m) → ∀ x, At r L.high (A.bar t) x → x = cap t
  startBelow : Sub r l (cap (num 0))
  contains : ∀ t, le t m → Sub r (cap t) L.source
  action : ∀ i n, L.active i n → Nonempty (Labels.Action r L.source L.target (L.point i n))
  advance : ∀ i n, L.active i n → ∀ t, le t m → L.point i n (cap t) (cap (S t))
  fixed : ∀ i n a, L.active i n → At r k (A.bar i) a → ∀ x, r x a → L.point i n x x
  move : ∀ i n, L.active i (S n) → ∀ t, le t n → ∀ a b,
    At r k (A.bar (add i t)) a → At r k (A.bar (S (add i t))) b → L.point i (S n) a b
  square : ∀ i n, L.active i n → ∀ x y z u h, (r x v ∨ ∃ t, lt t m ∧ r x (cap t)) →
    L.point (add i (S n)) (num 0) x y → L.point i (S n) x z →
    L.point i n y u → L.point (add i (S n)) (num 0) z h → u = h
  marked : ∀ i t a b D E, At r k (A.bar (add i t)) a → Level r a D →
    At r k (A.bar (S (add i t))) b → Level r b E → ∀ o, ∃ n, le o n ∧
    Nonempty (Labels.Marked r L.source L.target D E (L.point (num 0) (add i (S n)))
      (L.point i (S n)) (L.point (S i) n))

variable {θ : X} {G : Grid A} {L}
namespace Data
variable (H : L.Data m l v k θ) (d : L.Compiled G) [IsPA M]


include H
omit [IsPA M] in
theorem chain_exists : Nonempty (Chain A l v k) := by
  have t : ∀ i, ∃ D, Part r k (A.bar i) D := by
    intro i
    obtain ⟨a,p⟩ := H.sequence.1.get (A.mem i)
    obtain ⟨D,h⟩ := H.rank.lower A.U H.limit.1 (H.sequence.2 _ _ p)
    exact ⟨D,_,p,h⟩
  obtain ⟨f,b⟩ := Classical.axiomOfChoice t
  exact ⟨⟨H.limit,H.rank,H.sequence,H.cofinal,H.strict,f,b⟩⟩

include d
omit [IsPA M] in
theorem compiled_elem (q : G.entry i n f) : Elem r f L.source L.target := by
  obtain ⟨h,j⟩ := (d.entries _ _ _).mp q
  obtain ⟨J⟩ := H.action _ _ h
  exact (j.lift J).elementary A ⟨A.U,_,H.height,H.src⟩ H.dst

end Data
end Layer

end
end F1PA.Sets

