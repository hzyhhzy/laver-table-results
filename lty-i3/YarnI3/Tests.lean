import YarnI3.Prefixes

/-! Positive tests. Covariance and the last-entry rule are packaged as
one transfer condition. A command quantifies over all later retained
stages and all their admissible local factors. -/
namespace YarnI3.Scene
open YarnI3.Dyadic F1PA.Machine LTF.HUGE.Finite
noncomputable section
set_option maxHeartbeats 1600000
variable {H : Periods} {W : Scene H} {i j : W.Ix} {r m n : Nat}
  {U V Z : Nat → Nat} {P Q : Params W}

structure Test (P : Params W) (r : Nat) where
  holds : W.Ix → (Nat → Nat) → P.α → Prop
  transfer : ∀ {i j} {D : W.Route i j} {U V x}, P.ok i (U 0) x →
    Step D r U V → holds i U x → holds j V (P.move D (U 0) (V 0) x)

namespace Test
variable {x : P.α} (T : Test P r)

def up (l : r ≤ n) : Test P n where
  holds := T.holds
  transfer := fun a s h => T.transfer a (s.short l) h

def pull (f : Q.Map P) : Test Q r where
  holds := fun i U x => T.holds i U (f.fn x)
  transfer := by
    intro i j D U V x g s h
    rw [f.commute g s.slot]
    exact T.transfer (f.valid g) s h

def both (S : Test P n) : Test P (max r n) where
  holds := fun i U x => T.holds i U x ∧ S.holds i U x
  transfer := fun g s h =>
    ⟨T.transfer g (s.short (Nat.le_max_left ..)) h.1,
     S.transfer g (s.short (Nat.le_max_right ..)) h.2⟩

def truth (P : Params W) : Test P 0 where
  holds := fun _ _ _ => True
  transfer := fun _ _ _ => trivial

theorem proper (a : Ray.Column (W.cap i) r U) (b : Ray.Column (W.cap i) r V)
    (eq : ∀ l, l ≤ r → U l = V l) (p : P.ok i (U 0) x) :
    T.holds i U x → T.holds i V x := by
  have s : Step (Route.refl i) r U V := by
    refine ⟨a,b,fun k l => (Route.same _ (inside a (Nat.le_of_lt l))).trans
      (eq _ (Nat.le_of_lt l)),Nat.le_of_eq ((Route.same _ a.room).trans (eq _ (Nat.le_refl _)))⟩
  intro h
  have z := T.transfer p s h
  rwa [← eq 0 (Nat.zero_le _),P.stay p s.slot.source] at z

theorem pass_positive (B : Test P (r+1)) (e : Ray.Edge (W.cap i) n U V)
    (l : r+1 ≤ n) (z : Ray.Column (W.cap i) (r+1) Z)
    (front : ∀ k, k ≤ r → Z k = U k) (gap : Z (r+1) < V 0)
    (g : P.ok i (Z 0) x) (h : B.holds i Z x) : B.holds i V (P.stretch i (Z 0) (V 0) x) := by
  obtain ⟨Q,f,s⟩ := Step.along e l z front gap
  have t := B.transfer g s h
  rwa [P.fixed g s.slot f] at t

theorem pass (e : Ray.Edge (W.cap i) n U V) (l : r ≤ n) (g : P.ok i (U 0) x)
    (h : T.holds i U x) : T.holds i V (P.stretch i (U 0) (V 0) x) := by
  cases r with
  | zero =>
    have p := Nat.le_of_lt (Nat.lt_of_le_of_lt (below e.left l) e.gap)
    exact T.transfer g (D := Route.refl i) ⟨lower e.left l,lower e.right l,
      fun _ k => (Nat.not_lt_zero _ k).elim,(Slot.extend p (inside e.right l)).reach⟩ h
  | succ r =>
    exact pass_positive T e l (lower e.left l) (fun _ _ => rfl)
      (Nat.lt_of_le_of_lt (below e.left l) e.gap) g h

/-- A rejection without a new binding. -/
def reject : Test P (r+1) where
  holds := fun i U x => ∀ {j} (D : W.Route i j) V, Step D (r+1) U V →
    ¬ T.holds j V (P.move D (U 0) (V 0) x)
  transfer := by
    intro i j D U V x a s h k E Z t v
    rw [P.compose a s.slot t.slot] at v
    exact h _ _ (s.comp t) v

/-- A command with a fresh tuple of any parameter type Q. -/
def forbid (B : Test (P.prod Q) r) : Test P (r+1) where
  holds := fun i U x => ∀ {j} (D : W.Route i j) V, Step D (r+1) U V →
    ∀ y, Q.ok j (V 0) y → ¬ B.holds j V (P.move D (U 0) (V 0) x,y)
  transfer := by
    intro i j D U V x a s h k E Z t y b v
    rw [P.compose a s.slot t.slot] at v
    exact h _ _ (s.comp t) y b v

theorem conflict (a : Ray.Column (W.cap i) (r+1) U) (g : P.ok i (U 0) x)
    (s : T.holds i U x) (t : T.reject.holds i U x) : False := by
  have m := t _ _ (Step.ident a)
  rw [P.stay g (inside a (Nat.zero_le _))] at m
  exact m s

theorem clash (B : Test (P.prod Q) r) (a : Ray.Column (W.cap i) (r+1) U)
    (g : P.ok i (U 0) x) (t : (forbid B).holds i U x) {y : Q.α}
    (b : Q.ok i (U 0) y) (s : B.holds i U (x,y)) : False := by
  have m := t _ _ (Step.ident a) y b
  rw [P.stay g (inside a (Nat.zero_le _))] at m
  exact m s

end Test
end
end YarnI3.Scene
