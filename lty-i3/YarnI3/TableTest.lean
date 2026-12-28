import YarnI3.Tables

/-! Rank-six admissibility at every future slot. It suffices to check exact arrivals and then increase the last coordinate. -/
namespace YarnI3.Label
open YarnI3.Dyadic F1PA.Machine LTF.HUGE.Finite Scene
noncomputable section
set_option maxHeartbeats 2300000
set_option maxRecDepth 10000
variable {H : Periods} {W : Scene H} {i j k : W.Ix} {u v w : Nat} {P : Domain H}
  {F : Clause P} {x x' y y' z : Label W} {U V T : Col} {b : Bool}
  {D : W.Route i j} {E : W.Route j k} {L M Q : W.Local i}

namespace Table
variable {t : Table W}

def available (i : W.Ix) (U : Col) (t : Table W) :=
  ∀ {j} (D : W.Route i j) V, Step D 6 U V → ∀ n, n ≤ W.d j →
    full j V ((go D (U 0) (V 0) t).get n)

theorem transfer (g : valid i (U 0) t) (s : Step D 6 U V) (a : available i U t) :
    available j V (go D (U 0) (V 0) t) := by
  intro k E T q n l
  have e : go E (V 0) (T 0) (go D (U 0) (V 0) t) = go (D.thenDo E) (U 0) (T 0) t :=
    (space H W).compose g s.slot q.slot
  rw [e]
  exact a _ _ (s.comp q) _ l

def admissibleRequest (H : Periods) : Request (space H) := ⟨6,fun _ => ⟨available,fun g s => transfer g s⟩⟩

theorem current (g : valid i (U 0) t) (c : Ray.Column (W.cap i) 6 U)
    (a : available i U t) {n : Nat} (l : n ≤ W.d i) : full i U (t.get n) := by
  have h := a _ _ (Step.ident c) n l
  have e : go (Route.refl i) (U 0) (U 0) t = t := (space H W).stay g (inside c (Nat.zero_le _))
  rwa [e] at h

theorem entries (a : Fields i (U 0))
    (check : ∀ {j} (D : W.Route i j) (s : Step D 6 U (D.go ∘ U))
      (n : Nat) (l : n ≤ W.d j), full j (D.go ∘ U) (a.entry D s.slot n l)) :
    available i U (pack a) := by
  intro j D V s n l
  have g := Step.arrive s.left (Nat.lt_of_le_of_lt s.last s.right.room)
  have f : Step (Route.refl j) 6 (D.go ∘ U) V := by
    refine ⟨g.right,s.right,fun k h => ?_,?_⟩
    · rw [Route.same _ (inside g.right (Nat.le_of_lt h))]
      exact s.early k h
    rw [Route.same _ g.right.room]
    exact s.last
  rw [go_pack a s.slot,get_pack _ l,a.read_shift]
  have e := full_send (a.valid g.slot l) f (check D g n l)
  rw [a.carry g.slot f.slot l,a.congruent (Route.id_last _) (t := s.slot)] at e
  exact e

theorem zero_available (h : U 0 < W.cap i) : available i U (pack (zero h)) :=
  entries (zero h) fun _ _ _ _ => bottom_full (base_ok _) (base_cell _)

end Table

end
end YarnI3.Label
