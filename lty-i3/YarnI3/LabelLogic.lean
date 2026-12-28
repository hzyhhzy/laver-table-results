import YarnI3.Increasing

/-! Ternary atoms in the auxiliary language of Section 11. The 6
in the admissibility tests stays fixed throughout each tuple. -/
namespace YarnI3.Label
open YarnI3.Dyadic F1PA.Machine LTF.HUGE.Finite Scene
noncomputable section
set_option maxHeartbeats 2300000
set_option maxRecDepth 8000
variable {H : Periods} {W : Scene H} {i j k : W.Ix} {u v w : Nat}
  {x x' y y' z z' : Label W} {U V : Col} {b : Bool}
  {D : W.Route i j} {E : W.Route j k} {L : W.Local i}

def order (H : Periods) : Comparison (space H) where
  le := Pre
  refl := fun _ => .refl _
  extend := fun g h s p => p.extend g h s

def order₂ (H : Periods) := (order H).prod (order H)
def order₃ (H : Periods) := (order H).prod (order₂ H)
def together (T : Request (space H)) : Request (Pair H) :=
  (T.pull ((space H).first (space H))).both (T.pull ((space H).second (space H)))
def guard₂ (H : Periods) : Request (Pair H) := together (admissibleRequest H)
def guard₃ (H : Periods) : Request (Triple H) :=
  ((admissibleRequest H).pull ((space H).first (Pair H))).both
    ((guard₂ H).pull ((space H).second (Pair H)))
def signs (H : Periods) : Signs (Triple H) := ⟨reading H true,reading H false⟩

theorem increasing_read (b : Bool) : (order₃ H).grows (reading H b) := by
  intro W i U a c g h l r t
  exact mono g.1 g.2.1 g.2.2 h.2.1 h.2.2 l.1 l.2.1 l.2.2 r t

theorem read_increases : (order₃ H).increasing (signs H) :=
  ⟨increasing_read true,increasing_read false⟩

theorem complement : (signs H).Complement (guard₃ H) := by
  intro p g
  have e := p.and (p.long 6) g
  constructor
  · intro h f
    obtain ⟨a,⟨t,u⟩,l,m⟩ := p.get (p.and e (p.and f h))
    have v := a.o.block.1 0 (Nat.zero_le _)
    have c := coherent a.o.ok.1 a.o.ok.2.1 a.o.ok.2.2 v
      (Nat.le_trans t a.o.high) u.1 u.2.1 u.2.2
    have b : 1 ≤ a.n := Nat.le_trans (by decide) t
    exact c.2 ⟨a.C 1,a.o.block.1 1 b,a.o.block.2 0 1 (by decide) b⟩ l m
  intro h
  apply Classical.byContradiction
  intro k
  obtain ⟨a,⟨t,u⟩,l,m⟩ := p.get (p.and e (p.and ((p.reject _).mpr h) ((p.reject _).mpr k)))
  exact (coherent a.o.ok.1 a.o.ok.2.1 a.o.ok.2.2 (a.o.block.1 0 (Nat.zero_le _))
    (Nat.le_trans t a.o.high) u.1 u.2.1 u.2.2).1 l m

def cells (H : Periods) := together ((Cell.admissibleRequest H).pull (locate H))
def lows (H : Periods) := together (light H)

theorem pair_full {p : Profile (Pair H)} : p.sees (guard₂ H) ↔ p.sees (lows H) ∧ p.sees (cells H) := by
  apply Iff.trans _ p.iff_and
  apply p.congr
  intro a
  exact ⟨fun ⟨⟨x,l⟩,y,r⟩ => ⟨⟨x,y⟩,l,r⟩,fun ⟨⟨x,y⟩,l,r⟩ => ⟨⟨x,l⟩,y,r⟩⟩

def Ready (i : W.Ix) (U : Col) (a : Label W × Label W) :=
  ok i (U 0) a.1 ∧ ok i (U 0) a.2 ∧ low i U a.1 ∧ low i U a.2

abbrev push (D : W.Route i j) (u v : Nat) (a : Label W × Label W) :=
  (move D u v a.1,move D u v a.2)

theorem Ready.send {a : Label W × Label W} (g : Ready i U a) (s : Step D 1 U V) :
    Ready j V (push D (U 0) (V 0) a) :=
  ⟨g.1.extend s.slot,g.2.1.extend s.slot,low_send g.1 s g.2.2.1,low_send g.2.1 s g.2.2.2⟩

theorem Ready.pass {a : Label W × Label W} (g : Ready i U a)
    (e : Ray.Edge (W.cap i) W.h U V) : Ready i V (push (Route.refl i) (U 0) (V 0) a) := by
  have s := Slot.extend (Nat.le_of_lt (Nat.lt_of_le_of_lt
    (Scene.below e.left (Nat.zero_le _)) e.gap)) (inside e.right (Nat.zero_le _))
  have l := Nat.le_trans (by decide : 1 ≤ 2) W.high
  exact ⟨g.1.extend s,g.2.1.extend s,pass_low g.1 e l g.2.2.1,pass_low g.2.1 e l g.2.2.2⟩

end
end YarnI3.Label
