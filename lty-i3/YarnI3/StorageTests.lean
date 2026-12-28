import YarnI3.RecordRules

/-! The two storage tests. Lower-cell guards may be omitted here:
outside their range both conflicts are impossible. Monotonicity only
uses the future readings, so it also applies when the reading cells
change but the readings are included. -/
namespace YarnI3.Label
open YarnI3.Dyadic F1PA.Machine LTF.HUGE.Finite Scene
noncomputable section
set_option maxHeartbeats 3100000
set_option maxRecDepth 10000
variable {H : Periods} {W : Scene H} {i j k : W.Ix} {u v w : Nat} {P : Domain H}
  {F : Clause P} {x x' y y' z : Label W} {U V T : Col} {b : Bool}
  {D : W.Route i j} {E : W.Route j k} {L M Q : W.Local i}

structure Weaker (i : W.Ix) (u : Nat) (x y : Label W) : Prop where
  view : ∀ {j} (D : W.Route i j) {v}, Slot D u v →
    ∀ {U : Col}, Ray.Column (W.cap j) 2 U → U 0 = v →
    ∀ {b p q}, value (move D u v x) b U p q → value (move D u v y) b U p q

def weaker (H : Periods) : Comparison (space H) where
  le := Weaker
  refl := by intro W i u x _; constructor; intros; assumption
  extend := by
    intro W i j D u v x y a b s p
    constructor
    intro k E w t U h e d r l z
    change value (move E v w (move D u v x)) d U r l at z
    change value (move E v w (move D u v y)) d U r l
    rw [a.comp s t] at z
    rw [b.comp s t]
    exact p.view _ (s.comp t) h e z

theorem Weaker.current (f : Weaker i u x y) (r : Ray.Column (W.cap i) 2 U) (h : U 0 = u)
    {l m} (s : value x b U l m) : value y b U l m := by
  have t := @f.view i (Route.refl i) u
    (Slot.refl (h ▸ inside r (Nat.zero_le _))) U r h b l m
  rw [self,self] at t
  exact t s

theorem Weaker.restrict (g : ok i u x) (s : Slot L u v) (f : L.Fixes x.cell.cut) :
    Weaker i v (move L u v x) (move (Route.refl i) u v x) := by
  constructor
  intro j D w t U r e b p q z
  exact restrict_after g f s t r e z

def conflictAt (H : Periods) :=
  ((lows H).pull ((space H).second (Pair H))).both ((reading H true).both (reading H false))
def refusals (H : Periods) :=
  ((lows H).pull ((space H).second (Pair H))).both
    ((reading H true).reject.both (reading H false).reject)

def joint (H : Periods) : Request (space H) := Request.forbid (conflictAt H)
def store (H : Periods) (b : Bool) : Request (space H) :=
  if b then (joint H).reject else Request.forbid (refusals H)

theorem storage_rank (H : Periods) (b : Bool) : (store H b).rank = 4 := by cases b <;> rfl

theorem weaker_read (H : Periods) (b : Bool) :
    ((weaker H).prod (.eq (Pair H))).grows (reading H b) := by
  intro W i U a c _ _ l r t
  change value c.1 b U c.2.1 c.2.2
  have e : a.2 = c.2 := l.2
  rw [← e]
  exact Weaker.current l.1 r rfl t

theorem weaker_no (H : Periods) (b : Bool) :
    ((weaker H).dual.prod (.eq (Pair H))).grows (reading H b).reject := by
  intro W i U x y a c l
  exact Comparison.grows.reject (weaker_read H b) a c ⟨l.1,Eq.symm l.2⟩

theorem storage_grows (H : Periods) (b : Bool) : (weaker H).grows (store H b) := by
  intro W i U x y a c l
  cases b
  · have h := @Comparison.grows.forbid H (space H) (Pair H) (weaker H).dual (refusals H)
      (Comparison.grows.both (Comparison.grows.fresh _ _) (Comparison.grows.both
        (weaker_no H true) (weaker_no H false)))
    exact h a c l
  have h : (weaker H).dual.grows (joint H) := by
    intro W i U x y a c l
    exact Comparison.grows.forbid (Comparison.grows.both (Comparison.grows.fresh _ _)
      (Comparison.grows.both (weaker_read H true) (weaker_read H false))) a c l
  exact Comparison.grows.reject h a c l

def Stored (i : W.Ix) (b : Bool) (U : Col) (x : Label W) :=
  ((store H b).test W).holds i U x

theorem stored_send (g : ok i (U 0) x) (s : Step D 4 U V) (h : Stored i b U x) :
    Stored j b V (move D (U 0) (V 0) x) :=
  ((store H b).test W).transfer g (by rw [storage_rank]; exact s) h

theorem stored_weaker (g : ok i (U 0) x) (a : ok i (U 0) y) (e : Weaker i (U 0) x y)
    (c : Ray.Column (W.cap i) 4 U) (h : Stored i b U x) : Stored i b U y :=
  storage_grows H b g a e (by rw [storage_rank]; exact c) h

end
end YarnI3.Label
