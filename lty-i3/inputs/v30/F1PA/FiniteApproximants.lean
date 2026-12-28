import F1PA.RecordedTransport
/-! Finite rows with ordinal fixation and transported label data. -/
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


def Annotated (R : G.Rows m l k) (C : Chain A l v k) (i t : M) :=
  ∀ o, ∃ n, le o n ∧ ∃ f g P,
    G.entry i (S n) f ∧ G.entry (S i) n g ∧ G.entry (num 0) (add i (S n)) P ∧
    Nonempty (Labels.ReadingPair r R.src R.dst (C.part (add i t)) (C.part (S (add i t))) P f g)

structure Approximants (R : G.Rows m l k) (C : Chain A l v k) (θ : X) : Prop where
  big : r w l
  height : Limit r θ
  src : Level r θ R.src
  dst : Frame r R.dst
  above : r l θ
  frequent : ∀ i n, le G.start n → ∃ f, G.entry i n f
  fixed : ∀ i n f a, G.entry i n f → At r k (A.bar i) a → ∀ x, r x a → At r f x x
  exchange : ∀ i n f g b, G.entry i n f → G.entry i (S n) g → G.entry (add i (S n)) (num 0) b →
    ∀ x y z u h, r x v → At r b x y → At r g x z → At r f y u → At r b z h → u = h
  records : ∀ i t, Annotated R C i t



variable {R : G.Rows m l k} {C : Chain A l v k} {θ : X}
namespace Approximants
variable (Z : Approximants R C θ) [IsPA M]
include Z


omit [IsPA M] in
theorem source : Frame r R.src := ⟨A.U,_,Z.height,Z.src⟩

omit [IsPA M] in
theorem inside : r v R.src := Z.src.member A.U Z.height.1 Z.above C.rank

omit [IsPA M] in
theorem sub : Sub r v R.src := Z.source.trans _ Z.inside

omit [IsPA M] in
theorem map (h : G.entry i n f) : RankMap r f R.src R.dst :=
  ⟨Z.source,Z.dst,R.elementary _ _ _ h⟩

theorem fixed_rank (h : G.entry i n f) : ∀ x, r x (C.part i) → At r f x x := by
  obtain ⟨a,d,u⟩ := C.isPart i
  have mem := C.seq.2 _ _ d
  exact A.fixed_rank Z.height Z.src Z.dst.trans (Z.map h).elem (C.lim.1.lower mem)
    (Z.height.1.1 _ (Z.height.1.1 _ Z.above _ mem)) u (Z.fixed _ _ _ _ h d)

omit [IsPA M] in
theorem motion (h : G.entry i (S n) f) (s : le t n) :
    At r f (C.part (add i t)) (C.part (S (add i t))) := by
  obtain ⟨a,d,L⟩ := C.isPart (add i t)
  obtain ⟨b,e,H⟩ := C.isPart (S (add i t))
  obtain ⟨y,q⟩ := (Z.map h).elem.1.1.get (Z.sub _ (C.inside (add i t)))
  have u := R.shift _ _ _ h _ s _ _ d e
  have j := ((Z.map h).elem.level_pair A.U Z.source Z.dst u q).mp L
  have eq := C.unique _ ⟨_,e,j⟩
  rwa [eq]

end Approximants
end Grid

end
end F1PA.Sets

