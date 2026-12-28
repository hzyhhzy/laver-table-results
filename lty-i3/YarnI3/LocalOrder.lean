import YarnI3.Labels

/-! Section 11.1, the local preorder inequality in every subsequent
slot, including changes of stage. -/
namespace YarnI3.Label
open YarnI3.Dyadic F1PA.Machine LTF.HUGE.Finite Scene
noncomputable section
set_option maxHeartbeats 2300000
set_option maxRecDepth 8000
variable {H : Periods} {W : Scene H} {i j k : W.Ix} {u v w : Nat}
  {x x' y y' z z' : Label W} {U V : Col} {b : Bool}
  {D : W.Route i j} {E : W.Route j k} {L : W.Local i}

theorem spot_fix (g : ok i u x) (h : x.cell.map L = x.cell) : L.Fixes x.cell.cut := by
  have a := g.spot
  cases e : x.cell with
  | bottom => exact fun _ t => (Nat.not_lt_zero _ t).elim
  | upper p A =>
    rw [e] at h a
    have f := congrFun (Cell.upper.inj h).2 0
    exact L.fixed_self (Nat.le_of_eq f)
      (Nat.lt_trans (inside a.2.2.1 (Nat.zero_le _)) g.room)

theorem spot_transport (g : ok i u x) (s : Slot D u v) (f : L.Fixes x.cell.cut) :
    (D.raise L).Fixes (move D u v x).cell.cut := by
  rw [g.place s]
  have a := g.spot
  cases e : x.cell with
  | bottom => exact fun _ t => (Nat.not_lt_zero _ t).elim
  | upper p A =>
    rw [e] at f a
    exact D.transport_fix L f (Nat.le_of_lt
      (Nat.lt_trans (inside a.2.2.1 (Nat.zero_le _)) g.room))

theorem restrict_after (g : ok i u x) (f : L.Fixes x.cell.cut) (s : Slot L u v)
    {D : W.Route i j} (t : Slot D v w)
    (h : Ray.Column (W.cap j) 2 U) (e : U 0 = w) {p q : Label W}
    (z : value (move D v w (move L u v x)) b U p q) :
    value (move D v w (move (Route.refl i) u v x)) b U p q := by
  have a := Slot.extend s.inc s.room
  have r := Slot.arrive (D.take t.low s.inc)
  have z' : Slot (D.raise L) (D.go u) w := by
    refine ⟨?_,t.room⟩
    rw [D.raise_go]
    exact Nat.le_trans (D.mono s.reach) t.reach
  have q' := Slot.extend (Nat.le_trans (D.mono s.inc) t.reach) t.room
  rw [g.comp s t,D.exchange,← g.comp r z'] at z
  have out := (g.extend r).form.restrict z' (spot_transport g r f) h e z
  rwa [g.comp r q',Route.id_last,← Route.id_first D,← g.comp a t] at out

theorem pre_local (g : ok i u x) (f : x.cell.map L = x.cell) (s : Slot L u v) :
    Pre i v (move L u v x) (move (Route.refl i) u v x) := by
  have a := Slot.extend s.inc s.room
  refine ⟨by rw [g.place s,g.place a,f,Cell.stay g.spot s.source],?_,?_⟩
  · intro e
    rw [g.place s,f] at e
    rw [g.form.count s e,g.form.count a e]
  intro j D w t U h e b p q z
  exact restrict_after g (spot_fix g f) s t h e z

theorem pre_fix (g : ok i u x) (s : Slot L u v)
    (f : L.Fixes x.cell.depth) :
    Pre i v (move L u v x) (move (Route.refl i) u v x) := by
  apply pre_local g _ s
  have a := g.spot
  cases e : x.cell with
  | bottom => rfl
  | upper p A =>
    rw [e] at a f
    have l := a.2.2.1
    have y := Nat.lt_succ_of_le (Scene.below l (Nat.zero_le _))
    rw [Cell.map,f _ (Nat.lt_trans a.2.1 y)]
    refine congrArg (Cell.upper _) (funext fun n => f _ ?_)
    rcases Nat.le_total n 5 with t|t
    · exact Nat.lt_succ_of_le (Scene.below l t)
    rw [a.2.2.2 _ t]
    exact Nat.lt_succ_self _

end
end YarnI3.Label
