import YarnI3.TableTest

/-! The fixed-slot law for all future entries follows from covariance at existing indices. Move the insertion to the last stage first. -/
namespace YarnI3.Label
open YarnI3.Dyadic F1PA.Machine LTF.HUGE.Finite Scene
noncomputable section
set_option maxHeartbeats 2300000
set_option maxRecDepth 10000
variable {H : Periods} {W : Scene H} {i j k : W.Ix} {u v w : Nat} {P : Domain H}
  {F : Clause P} {x x' y y' z : Label W} {U V T : Col} {b : Bool}
  {D : W.Route i j} {E : W.Route j k} {L M Q : W.Local i}

namespace Fields

def make (room : u < W.cap i)
    (val : ∀ {j} (D : W.Route i j) {v}, Slot D u v → ∀ n, n ≤ W.d j → Label W)
    (good : ∀ {j} {D : W.Route i j} {v} (s : Slot D u v) {n} (l : n ≤ W.d j),
      ok j v (val D s n l))
    (keep : ∀ {j k} {D : W.Route i j} {E : W.Route j k} {v w} (s : Slot D u v) (t : Slot E v w)
      {n} (l : n ≤ W.d j), move E v w (val D s n l) =
        val (D.thenDo E) (s.comp t) n (Nat.le_trans l E.depth)) : Fields i u where
  room := room
  entry := val
  valid := good
  carry := keep
  insert := by
    intro j k D E A v w r s t f q n l
    have z := Slot.arrive ((q.back t.inc).low)
    have h : Slot (E.raise A) (E.go v) r := by
      refine ⟨?_,q.room⟩
      rw [Route.raise_go]
      exact Nat.le_trans (E.mono t.reach) q.reach
    have fix := E.transport_fix A f (Nat.le_of_lt t.source)
    have e : move (E.raise A) (E.go v) r (val (D.thenDo E) (s.comp z) n l) =
        move (Route.refl k) (E.go v) r (val (D.thenDo E) (s.comp z) n l) :=
      (space H W).fixed (good (s.comp z) l) h fix
    rw [keep _ h l,keep _ (Slot.extend h.inc h.room) l] at e
    have aux {D D' : W.Route i k} (eq : D = D') {p : Slot D u r} {p' : Slot D' u r} :
        val D p n l = val D' p' n l := by subst D'; rfl
    exact (aux (by rw [Route.assoc,Route.assoc,E.exchange])).trans
      (e.trans (aux (Route.id_last _)))

end Fields

end
end YarnI3.Label
