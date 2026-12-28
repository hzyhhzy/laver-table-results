import YarnI3.Stride
import YarnI3.Admissible
import YarnI3.Marked

/-! An invariant on the distinguished cell and the zeroth row. The lower labels have depth at most the start of the cell. This is weaker than asking the row to fix the first coordinate of its column. -/
namespace YarnI3
open YarnI3.Dyadic F1PA.Machine Scene LTF.HUGE.Finite
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 9000
variable {H : Periods} {P Q S T : Domain H} {W : Scene H} {i j k : W.Ix}
  {n m a q : Nat} {C : Nat → Nat → Nat} {D : W.Route i j} {E : W.Route j k}

namespace Cell
variable {x : Cell} {L : W.Local i}

def Initial (L : W.Local i) (x : Cell) := L.Fixes x.start ∧ below x (x.map L)

theorem Initial.image {u v} (p : ok W u x) (g : Slot D u v) (h : Initial L x) :
    Initial (D.raise L) (x.map D) := by
  cases x with
  | bottom => exact h.2.elim
  | upper t A =>
    have k : A 5 < L.go t := h.2
    refine ⟨D.transport_fix L h.1 (Nat.le_of_lt (Nat.lt_trans (room p) g.source)),?_⟩
    change D.go (A 5) < (D.raise L).go (D.go t)
    rw [D.raise_go]
    rcases Nat.lt_or_ge (D.go (L.go t)) (W.cap j) with e|e
    · exact D.strict k e
    exact Nat.lt_of_lt_of_le (D.take g.low (Nat.le_of_lt p.2.2.1.room)) e

def starting (H : Periods) : Marked (space H) where
  holds := fun W i _ C R x => 6 ≤ W.h ∧ free i (C 0) x ∧ Initial (R.now 0) x
  tail := by
    intro W i n C R x a m b g _ t l
    change 6 ≤ W.h ∧ free i (C (a+0)) (map (Route.refl i) x) ∧
      Initial (R.now 0) (map (Route.refl i) x)
    rw [stay g (Block.slot b (Nat.zero_le _)).source,Nat.add_zero]
    refine ⟨t.1,?_,t.2.2⟩
    rcases Nat.eq_zero_or_pos a with rfl|p
    · exact t.2.1
    exact pass g (b.2 0 a p (by omega)) t.1 t.2.1
  image := by
    intro W i j n C R x D b g r t l
    have z := Block.entry b l
    refine ⟨t.1,transfer g ((Step.arrive (b.1 0 (Nat.zero_le _)).column
      (D.take l (b.below (Nat.zero_le _) (Nat.le_refl _)))).short t.1) t.2.1,?_⟩
    rw [← r.shift z.low (Nat.zero_le _)]
    exact Initial.image g z t.2.2

end Cell

end
end YarnI3
