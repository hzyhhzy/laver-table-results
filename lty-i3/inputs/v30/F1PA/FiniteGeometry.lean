import F1PA.ConsecutiveTruth
/-! Finite-row hypotheses at the ranks. The application law is required
only on cofinally many finite columns at each of the indicated ranks. -/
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


structure Geometry (R : G.Rows m l k) (C : Chain A l v k) : Prop where
  big : r w l
  src : Frame r R.src
  dst : Frame r R.dst
  inside : r v R.src
  frames : ∀ i, Frame r (C.part i)
  frequent : ∀ i n, le G.start n → ∃ f, G.entry i n f
  fixed : ∀ i n f, G.entry i n f → ∀ x, r x (C.part i) → At r f x x
  exchange : ∀ i n f g b, G.entry i n f → G.entry i (S n) g → G.entry (add i (S n)) (num 0) b →
    ∀ x y z u h, r x v → At r b x y → At r g x z → At r f y u → At r b z h → u = h
  image : ∀ i t, G.ShiftAt i (C.part (add i t)) (C.part (S (add i t)))



variable {R : G.Rows m l k} {C : Chain A l v k}
namespace Geometry
variable (Z : Geometry R C) [IsPA M]
include Z


omit [IsPA M] in
theorem map (h : G.entry i n f) : RankMap r f R.src R.dst :=
  ⟨Z.src,Z.dst,R.elementary _ _ _ h⟩

omit [IsPA M] in
theorem sub : Sub r v R.src := Z.src.trans _ Z.inside

omit [IsPA M] in
theorem motion (h : G.entry i (S n) f) (s : le t n) :
    At r f (C.part (add i t)) (C.part (S (add i t))) := by
  obtain ⟨a,d,L⟩ := C.isPart (add i t)
  obtain ⟨b,e,H⟩ := C.isPart (S (add i t))
  obtain ⟨y,q⟩ := (Z.map h).elem.1.1.get (Z.sub _ (C.inside (add i t)))
  have u := R.shift _ _ _ h _ s _ _ d e
  have j := ((Z.map h).elem.level_pair A.U Z.src Z.dst u q).mp L
  have eq := C.unique _ ⟨_,e,j⟩
  rwa [eq]

theorem adjacent : C.Adjacent := by
  have jump : ∀ i, ∃ F, RankMap r F R.src R.dst ∧
      At r F (C.part i) (C.part (S i)) ∧ At r F (C.part (S i)) (C.part (S (S i))) ∧
      ∀ x, r x (C.part (num 0)) → At r F x x := by
    intro i
    let n := add (S i) G.start
    have a : le (S i) n := le_add_right ..
    obtain ⟨f,h⟩ := Z.frequent (num 0) (S n)
      (le_trans (le_add_left ..) (le_of_lt (lt_succ_self _)))
    have b := Z.motion h (le_trans (le_of_lt (lt_succ_self _)) a)
    have c := Z.motion h a
    rw [zero_add] at b c
    exact ⟨f,Z.map h,b,c,Z.fixed _ _ _ h⟩
  apply C.adjacent ⟨_,Z.src,Z.inside⟩ Z.frames
  · obtain ⟨f,d,b,_,y⟩ := jump (num 0)
    exact ⟨_,_,_,d,b,y⟩
  intro i
  obtain ⟨f,d,b,c,_⟩ := jump i
  exact ⟨_,_,_,d,b,c⟩

end Geometry
end Grid

end
end F1PA.Sets

