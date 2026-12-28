import YarnI3.FullRecord

/-! Consequences of the slot and prefix laws used in synchronized
comparisons. The arrival time and the final storage time may differ. -/
namespace YarnI3.Scene
open YarnI3.Dyadic F1PA.Machine LTF.HUGE.Finite
noncomputable section
set_option maxHeartbeats 1400000
variable {H : Periods} {W : Scene H} {i j k : W.Ix}
  {u v w m n : Nat} {D : W.Route i j} {E : W.Route j k} {L : W.Local i}
  {U V Y Z : Nat → Nat} {P : Params W} {x : P.α}

theorem edge_start (e : Ray.Edge (W.cap i) n U V) : U 0 < V 0 :=
  Nat.lt_of_le_of_lt (below e.left (Nat.zero_le _)) e.gap

theorem edge_slot (e : Ray.Edge (W.cap i) n U V) : Slot (Route.refl i) (U 0) (V 0) :=
  Slot.extend (Nat.le_of_lt (edge_start e)) (inside e.right (Nat.zero_le _))

theorem strict_entry (h : Ray.Column (W.cap i) n U) (l : u < v) (m : v ≤ n) : U u < U v :=
  h.ordered u v l (pa_le.mpr m)

theorem prefix_eq {k : Nat} (c : Ray.Column k n U) (f : ∀ m, m ≤ n → U m = V m) :
    Ray.Column k n V := by
  refine ⟨by rw [← f _ (Nat.le_refl _)]; exact c.room,?_⟩
  intro x y p q
  rw [← f _ (Nat.le_trans (Nat.le_of_lt p) (pa_le.mp q)),← f _ (pa_le.mp q)]
  exact c.ordered x y p q

theorem replace_edge {k : Nat} (e : Ray.Edge k n U V)
    (f : ∀ m, m ≤ n → U m = Y m) (g : ∀ m, m ≤ n → V m = Z m) :
    Ray.Edge k n Y Z := by
  refine ⟨prefix_eq e.left f,prefix_eq e.right g,?_,?_⟩
  · rw [← f _ (Nat.le_refl _),← g (LTF.A.Model.num 0) (Nat.zero_le _)]
    exact e.gap
  intro x l
  obtain ⟨Q,v,t,a,b⟩ := e.witness x l
  refine ⟨Q,v,?_,?_,?_⟩
  · rw [← f (LTF.A.Model.num 0) (Nat.zero_le _)]
    exact t
  · intro y h
    have p := Nat.le_trans (pa_le.mp h) (Nat.le_of_lt l)
    rw [← f _ p,← g _ p]
    exact a _ h
  rw [← g _ (Nat.le_of_lt l),← g (LTF.A.Model.S x) (Nat.succ_le_of_lt l)]
  exact b

theorem prefix_edge (e : Ray.Edge (W.cap i) n U V) (l : m ≤ n) :
    Ray.Edge (W.cap i) m U V :=
  ⟨lower e.left l,lower e.right l,Nat.lt_of_le_of_lt (below e.left l) e.gap,
    fun z p => e.witness z (Nat.lt_of_lt_of_le p l)⟩

theorem carry_edge (D : W.Route i j) (e : Ray.Edge (W.cap i) n U V)
    (g : D.go (V n) < W.cap j) : Ray.Edge (W.cap j) n (D.go ∘ U) (D.go ∘ V) :=
  D.arrow.carry W.total e g

theorem Slot.via (h : Slot D u v) (s : v ≤ w) (t : w < W.cap j) : Slot D u w :=
  ⟨Nat.le_trans h.reach s,t⟩

theorem Slot.back (h : Slot D u v) (s : w ≤ u) : Slot D w v :=
  ⟨Nat.le_trans (D.mono s) h.reach,h.room⟩

namespace Params
variable (P) {x : P.α}

theorem chain (a : P.ok i u x) (s : Slot D u v) (t : Slot E v w) :
    P.move E v w (P.move D u v x) = P.move (D.thenDo E) u w x := P.compose a s t
theorem after (a : P.ok i u x) (s : Slot D u v) (t : Slot (Route.refl j) v w) :
    P.move (Route.refl j) v w (P.move D u v x) = P.move D u w x := by
  rw [P.compose a s t,Route.id_last]
theorem before (a : P.ok i u x) (s : Slot (Route.refl i) u v) (t : Slot D v w) :
    P.move D v w (P.move (Route.refl i) u v x) = P.move D u w x := by
  rw [P.compose a s t,Route.id_first]
theorem slide (a : P.ok i u x) (s : Slot L u v) (t : Slot D v w)
    (p : Slot D u m) (q : Slot (D.raise L) m w) :
    P.move D v w (P.move L u v x) = P.move (D.raise L) m w (P.move D u m x) := by
  rw [P.compose a s t,P.compose a p q,D.exchange]

end Params

end
end YarnI3.Scene
