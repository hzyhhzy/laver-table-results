import YarnI3.BottomLabels

/-! The two bits are tests of rank zero. The two ternary readings are
tests of rank two, monotone in all three arguments. -/
namespace YarnI3.Label
open YarnI3.Dyadic F1PA.Machine LTF.HUGE.Finite Scene
noncomputable section
set_option maxHeartbeats 2300000
set_option maxRecDepth 8000
variable {H : Periods} {W : Scene H} {i j k : W.Ix} {u v w : Nat}
  {x x' y y' z z' : Label W} {U V : Col} {b : Bool}
  {D : W.Route i j} {E : W.Route j k} {L : W.Local i}

def signal (H : Periods) (b : Bool) : Request (space H) := ⟨0,fun _ => {
  holds := fun _ _ x => x.bit b
  transfer := fun g s t => g.form.bits s.slot t }⟩

def light (H : Periods) : Request (space H) := (signal H true).reject.both (signal H false)
def admissibleRequest (H : Periods) : Request (space H) := (light H).both ((Cell.admissibleRequest H).pull (locate H))

theorem low_send (g : ok i (U 0) x) (s : Step D 1 U V) (a : low i U x) :
    low j V (move D (U 0) (V 0) x) := ((light H).test W).transfer g s a

theorem full_send (g : ok i (U 0) x) (s : Step D 6 U V) (a : full i U x) :
    full j V (move D (U 0) (V 0) x) := ((admissibleRequest H).test W).transfer g s a

abbrev Pair (H : Periods) := (space H).prod (space H)
abbrev Triple (H : Periods) := (space H).prod (Pair H)

theorem send (g : ok i (U 0) x) (p : ok i (U 0) y) (q : ok i (U 0) z)
    (s : Step D 2 U V) (t : value x b U y z) :
    value (move D (U 0) (V 0) x) b V (move D (U 0) (V 0) y) (move D (U 0) (V 0) z) := by
  by_cases r : range x y z
  · exact g.rules.send p q r rfl s t
  have f := mt (range_iff g p q s.slot).mp r
  simp only [value,r,f,↓reduceIte] at t ⊢
  exact t

def reading (H : Periods) (b : Bool) : Request (Triple H) := ⟨2,fun _ => {
  holds := fun _ U x => value x.1 b U x.2.1 x.2.2
  transfer := fun g s => send g.1 g.2.1 g.2.2 s }⟩

theorem mono (g : ok i (U 0) x) (p : ok i (U 0) y) (q : ok i (U 0) z)
    (p' : ok i (U 0) y') (q' : ok i (U 0) z') (a : Pre i (U 0) x x')
    (s : Pre i (U 0) y y') (t : Pre i (U 0) z z')
    (u : Ray.Column (W.cap i) 2 U) (h : value x b U y z) : value x' b U y' z' := by
  apply a.current u rfl
  by_cases r : range x y z
  · exact g.rules.increase p p' q q' r s t u rfl h
  have r' : ¬ range x y' z' := by rwa [range,← s.same,← t.same]
  simp only [value,r,r',↓reduceIte] at h ⊢
  exact h

theorem coherent (g : ok i (U 0) x) (p : ok i (U 0) y) (q : ok i (U 0) z)
    (t : W.Used i U) (l : 6 ≤ W.h) (a : full i U x) (c : full i U y) (d : full i U z) :
    (reject i U x true y z → reject i U x false y z → False) ∧
    (Next i U → value x true U y z → value x false U y z → False) := by
  by_cases r : range x y z
  · exact g.rules.coherent p q r rfl t l a c d
  constructor
  · intro _ no
    have e := no _ _ (Step.ident (lower t.column (Nat.le_trans (by decide : 3 ≤ 6) l)))
    rw [self,self,self] at e
    exact e (by simp [value,r])
  intro _ h _
  simp [value,r] at h

theorem pass_low {n} (g : ok i (U 0) x) (e : Ray.Edge (W.cap i) n U V) (l : 1 ≤ n)
    (a : low i U x) : low i V (move (Route.refl i) (U 0) (V 0) x) :=
  ((light H).test W).pass e l g a

theorem pass_full {n} (g : ok i (U 0) x) (e : Ray.Edge (W.cap i) n U V) (l : 6 ≤ n)
    (a : full i U x) : full i V (move (Route.refl i) (U 0) (V 0) x) :=
  ((admissibleRequest H).test W).pass e l g a

end
end YarnI3.Label
