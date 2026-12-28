import F1PA.LayerData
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

variable {θ : X} {G : Grid A} {L}


namespace Compiled
variable (d : L.Compiled G)
include d

theorem get (a : L.active i n) : ∃ f, G.entry i n f := by
  obtain ⟨f,s⟩ := L.obtain_section i n
  exact ⟨_,(d.entries ..).mpr ⟨a,s⟩⟩

theorem active (h : G.entry i n f) : L.active i n := ((d.entries ..).mp h).1
theorem read (h : G.entry i n f) : At r f x y ↔ L.point i n x y :=
  ((d.entries ..).mp h).2.read

variable [IsPA M]
theorem frequent (a : le G.start n) : ∃ f, G.entry i n f := by
  rw [d.start] at a
  exact d.get (le_trans a (le_add_left ..))

end Compiled

namespace Data
variable (H : L.Data m l v k θ) (d : L.Compiled G) [IsPA M]


def rows : G.Rows m l k where
  src := L.source
  dst := L.target
  cap := H.cap
  high := by rw [d.high]; exact H.high
  height := by rw [d.high]; exact H.unique_high
  startBelow := H.startBelow
  contains := H.contains
  present := by
    intro i n h
    rw [d.start] at h
    exact d.get (le_trans h (le_add_right ..))
  unique := fun _ _ _ _ a b =>
    ((d.entries ..).mp a).2.unique ((d.entries ..).mp b).2
  elementary := fun _ _ _ a => H.compiled_elem d a
  advance := fun _ _ _ a _ h => (d.read a).mpr (H.advance _ _ (d.active a) _ h)
  fixed := fun _ _ _ a u _ h => (d.read a).mpr (H.fixed _ _ _ (d.active a) u _ h)
  shift := fun _ _ _ a _ b _ _ u h => (d.read a).mpr (H.move _ _ (d.active a) _ b _ _ u h)
  commute := by
    intro i n t f g B _ l a b c x y z u h k v w m j
    exact H.square i n (d.active a) _ _ _ _ _ (.inr ⟨_,l,k⟩)
      ((d.read c).mp v) ((d.read b).mp w) ((d.read a).mp m) ((d.read c).mp j)

end Data
end Layer

end
end F1PA.Sets

