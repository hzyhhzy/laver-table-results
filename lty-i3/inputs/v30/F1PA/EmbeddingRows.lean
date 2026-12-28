import F1PA.DirectSeg
/-! Read ordinal actions directly off the full elementary embeddings
of §19. The high cuts and the maps are sets. The second table index
is an offset n, encoding k=i+n+1. -/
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

namespace Grid
variable {G : Grid A}


def entry (G : Grid A) (i n : M) (f : X) :=
  ∃ s, OP r s (A.bar i) (A.bar n) ∧ At r G.table s f

theorem action : G.act i n x y ↔ ∃ f, G.entry i n f ∧ At r f x y := by
  exact ⟨fun ⟨s,f,o,p,q⟩ => ⟨f,⟨s,o,p⟩,q⟩,fun ⟨f,⟨s,o,p⟩,q⟩ => ⟨s,f,o,p,q⟩⟩

/-- The domain and target are the same for all rows. The exchange
law is pointwise on the low part, not a statement about image sets. -/
structure Rows (G : Grid A) (m : M) (l k : X) where
  src : X
  dst : X
  cap : M → X
  high : ∀ t, le t (S m) → At r G.high (A.bar t) (cap t)
  height : ∀ t, le t (S m) → ∀ x, At r G.high (A.bar t) x → x = cap t
  startBelow : Sub r l (cap (num 0))
  contains : ∀ t, le t m → Sub r (cap t) src
  present : ∀ i n, le G.start i → ∃ f, G.entry i n f
  unique : ∀ i n f g, G.entry i n f → G.entry i n g → f = g
  elementary : ∀ i n f, G.entry i n f → Elem r f src dst
  advance : ∀ i n f, G.entry i n f → ∀ t, le t m → At r f (cap t) (cap (S t))
  commute : ∀ i n t f g b, le G.start i → lt t m →
    G.entry i n f → G.entry i (S n) g → G.entry (add i (S n)) (num 0) b →
    ∀ x y z u v, r x (cap t) → At r b x y → At r g x z → At r f y u → At r b z v → u = v
  fixed : ∀ i f a, G.entry i (num 0) f → At r k (A.bar i) a → ∀ x, r x a → At r f x x
  shift : ∀ i n f, G.entry i (S n) f → ∀ t, le t n → ∀ a b,
    At r k (A.bar (add i t)) a → At r k (A.bar (S (add i t))) b → At r f a b

namespace Rows
variable (R : G.Rows m l k) [IsPA M]
include R

omit [IsPA M] in
theorem at_level (h : le t (S m)) : G.low t x ↔ r x (R.cap t) := by
  constructor
  · rintro ⟨b,q,v⟩
    rwa [R.height _ h _ q] at v
  exact fun q => ⟨_,R.high _ h,q⟩

omit [IsPA M] in
theorem identify (a : G.entry i n f) (b : G.act i n x y) : At r f x y := by
  obtain ⟨g,d,e⟩ := action.mp b
  exact R.unique _ _ _ _ d a ▸ e

omit [IsPA M] in
theorem unique_act (a : G.act i n x y) (b : G.act i n x z) : y = z := by
  obtain ⟨f,q,u⟩ := action.mp a
  exact (R.elementary _ _ _ q).1.1.unique u (R.identify q b)

omit [IsPA M] in
theorem rises (e : G.entry i n f) (h : le t m) (d : r x (R.cap t)) (a : At r f x y) :
    r y (R.cap (S t)) :=
  (R.elementary _ _ _ e).preserves A.U a (R.advance _ _ _ e t h) d

end Rows
end Grid

end
end F1PA.Sets

