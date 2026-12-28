import YarnI3.RecordCode

/-! A family of records always passes the first two filters. Passing
the final filter only requires excluding the two simultaneous failures
under full admissibility. A first family has no admissible members,
and allows the storage tests to be evaluated before the bits are set. -/
namespace YarnI3.Label
open YarnI3.Dyadic F1PA.Machine LTF.HUGE.Finite Scene
noncomputable section
set_option maxHeartbeats 3100000
set_option maxRecDepth 10000
variable {H : Periods} {W : Scene H} {i j k : W.Ix} {u v w : Nat} {P : Domain H}
  {F : Clause P} {x x' y y' z : Label W} {U V T : Col} {b : Bool}
  {D : W.Route i j} {E : W.Route j k} {L M Q : W.Local i}

namespace Bits
variable (B : Bits F W)

def Coherent :=
  ∀ {i : W.Ix} (a : Seed F i) {U} (f : a.Fits (U 0)) {y z},
    ok i (U 0) y → ok i (U 0) z → W.Used i U → 6 ≤ W.h →
    full i U (B.draw a f) → full i U y → full i U z →
    (reject i U (B.draw a f) true y z → reject i U (B.draw a f) false y z → False) ∧
    (Next i U → value (B.draw a f) true U y z → value (B.draw a f) false U y z → False)

theorem build (h : B.Coherent) {i u} (a : Seed F i) (f : a.Fits u) :
    ok i u (B.draw a f) := by
  apply qualify
  refine ⟨B.form a f,?_,?_,?_,?_⟩
  · intro j D v s t
    rw [B.move_draw a f s]
    exact build h _ _
  · intro y z p q _ j D U V b e s r
    subst u
    rw [B.move_draw a f s.slot,B.value_draw]
    exact a.reply_send _ f p q s ((B.value_draw a f).mp r)
  · intro y y' z z' p p' q q' _ m n U _ e b r
    subst u
    exact (B.value_draw a f).mpr (a.reply_mono p q p' q' m n ((B.value_draw a f).mp r))
  intro y z p q _ U e
  subst u
  exact h a f p q
termination_by W.grade i u a.c
decreasing_by exact s.decrease t ((a.lift D (a.fits_slot f s)).fits_cell (a.lift_fits f s _))

def off (F : Clause P) (W : Scene H) : Bits F W where
  set := fun _ _ _ => False
  keep := by intros; rfl
  send := by intros; contradiction

theorem inactive : (off F W).Coherent := by
  intro i a U f y z _ _ _ _ h
  have s := h.1.2
  rw [bit] at s
  exact False.elim s

end Bits

namespace Seed
variable (a : Seed F i)

def trial (f : a.Fits u) := (Bits.off F W).draw a f

theorem trial_ok (f : a.Fits u) : ok i u (a.trial f) :=
  (Bits.off F W).build Bits.inactive a f

theorem trial_at (f : a.Fits (U 0)) : value (a.trial f) b U x y ↔ a.reply b U x y :=
  (Bits.off F W).value_draw a f

theorem trial_move (f : a.Fits u) (s : Slot D u v) :
    move D u v (a.trial f) =
      (a.lift D (a.fits_slot f s)).trial (a.lift_fits f s _) :=
  (Bits.off F W).move_draw a f s

theorem trial_ext (f : a.Fits u) (g : a.Fits v) (l : u ≤ v) :
    move (Route.refl i) u v (a.trial f) = a.trial g :=
  (Bits.off F W).extend_draw a f g l

end Seed

end
end YarnI3.Label
