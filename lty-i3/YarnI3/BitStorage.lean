import YarnI3.Stored

/-! The two bits of Section 13.2. Only points strictly before the
storage time are consulted. Access to the fifth coordinate suffices. -/
namespace YarnI3.Label
open YarnI3.Dyadic F1PA.Machine LTF.HUGE.Finite Scene
noncomputable section
set_option maxHeartbeats 3100000
set_option maxRecDepth 10000
variable {H : Periods} {W : Scene H} {i j k : W.Ix} {u v w : Nat} {P : Domain H}
  {F : Clause P} {x x' y y' z : Label W} {U V T : Col} {b : Bool}
  {D : W.Route i j} {E : W.Route j k} {L M Q : W.Local i}

namespace Seed
variable (a : Seed F i)

def saved (u : Nat) (b : Bool) :=
  ∃ Q : W.Local i, Q.Fixes a.c.cut ∧ Q.go (a.c.seq 5) < u ∧ a.passes b (Q.go ∘ a.c.seq)

theorem cellCol : Ray.Column (W.cap i) 5 a.c.seq :=
  ⟨Nat.lt_trans (Cell.seq_ok a.gc a.pos).room a.edgeSlot.source,
    (Cell.seq_ok a.gc a.pos).ordered⟩

theorem saved_fixed (g : L.go a.r < W.cap i) (e : L.go a.r = a.r) :
    (a.lift L g).saved = a.saved := by
  funext u b
  unfold saved
  rw [a.same_c g e]
  apply propext
  apply exists_congr
  intro Q
  rw [a.fixed_passes g e]

theorem shifted (Q : W.Local i) (D : W.Route i j) (v : Nat)
    (h : Q.Fixes a.c.cut) (t : D.go a.r < W.cap j)
    (g : D.go (Q.go (a.c.seq 5)) < v) (l : v < W.cap j)
    (p : a.passes b (Q.go ∘ a.c.seq)) :
    (a.lift D t).saved v b := by
  have live := Nat.lt_trans g l
  have c := Q.image a.cellCol (D.source live)
  have q := D.take (y := ((Q.go ∘ a.c.seq) 5)) (x := ((Q.go ∘ a.c.seq) 4)) live
    (Scene.below c (by decide : 4 ≤ 5))
  have e := a.pass_send t (Step.arrive (lower c (by decide : 4 ≤ 5)) q) p
  refine ⟨D.raise Q,?_,?_,?_⟩
  · change (D.raise Q).Fixes (a.c.map D).cut
    rw [Cell.cut_action a.pos]
    exact D.transport_fix Q h (Nat.le_of_lt (Nat.lt_trans a.cut a.edgeSlot.source))
  · change (D.raise Q).go ((a.c.map D).seq 5) < v
    rw [Cell.seq_action a.pos]
    change (D.raise Q).go (D.go (a.c.seq 5)) < v
    rwa [D.raise_go]
  have z : (D.raise Q).go ∘ (a.lift D t).c.seq = D.go ∘ Q.go ∘ a.c.seq := by
    change (D.raise Q).go ∘ (a.c.map D).seq = _
    rw [Cell.seq_action a.pos]
    exact funext fun _ => D.raise_go Q _
  rwa [z]

def storage (F : Clause P) (W : Scene H) : Bits F W where
  set := saved
  keep := fun {_} a {_} g e => a.saved_fixed g e
  send := by
    intro i j a D u v b f s t
    obtain ⟨Q,h,l,p⟩ := t
    exact a.shifted Q D v h (a.fits_slot f s)
      (Nat.lt_of_lt_of_le (D.strict l s.low) s.reach) s.room p

def record (f : a.Fits u) := (storage F W).draw a f

theorem record_form (f : a.Fits u) : Form i u (a.record f) := (storage F W).form a f
@[simp] theorem record_cell (f : a.Fits u) : (a.record f).cell = a.c :=
  (storage F W).cell a f
@[simp] theorem record_bit (f : a.Fits u) : (a.record f).bit = a.saved u :=
  (storage F W).bit a f
theorem record_reply (f : a.Fits (U 0)) : value (a.record f) b U x y ↔ a.reply b U x y :=
  (storage F W).value_draw a f
theorem record_move (f : a.Fits u) (s : Slot D u v) :
    move D u v (a.record f) = (a.lift D (a.fits_slot f s)).record (a.lift_fits f s _) :=
  (storage F W).move_draw a f s
theorem record_ext (f : a.Fits u) (g : a.Fits v) (l : u ≤ v) :
    move (Route.refl i) u v (a.record f) = a.record g :=
  (storage F W).extend_draw a f g l

theorem store_on {n : Nat} (h : Cell.free i U a.c)
    (e : Ray.Edge (W.cap i) n U V) (l : 5 ≤ n) (p : a.passes b U) :
    a.saved (V 0) b := by
  obtain ⟨Q,f,q,_⟩ := Cell.admit_witness a.pos h
  have r := q 5 (Nat.le_refl _)
  have t : Q.go (a.c.seq 5) < V 0 := by rw [r]; exact Nat.lt_of_le_of_lt (Scene.below e.left l) e.gap
  refine ⟨Q,f,t,?_⟩
  obtain ⟨m,p⟩ := p
  have c := Q.image a.cellCol (by rw [r]; exact inside e.left l)
  have s : Step (Route.refl i) 4 U (Q.go ∘ a.c.seq) := by
    refine ⟨lower e.left (by omega),lower c (by decide),?_,?_⟩
    · intro k z
      exact (Route.same _ (inside e.left (by omega))).trans (q k (by omega)).symm
    exact Nat.le_of_eq ((Route.same _ (inside e.left (by omega))).trans (q 4 (by decide)).symm)
  have r := a.pass_send (a.fits_slot m s.slot) s ⟨m,p⟩
  rwa [a.lift_id] at r
end Seed

end
end YarnI3.Label
