import YarnI3.LabelCode

/-! The filters of Section 11. The preorder compares observations in all
common slots. Values on inputs outside the lower cells are prescribed,
so those inputs do not introduce dependencies in the filters. -/
namespace YarnI3.Label
open YarnI3.Dyadic F1PA.Machine LTF.HUGE.Finite Scene
noncomputable section
set_option maxHeartbeats 1900000
variable {H : Periods} {W : Scene H} {i j k : W.Ix} {u v w : Nat}
  {x y z : Label W} {U V : Col}

def range (x y z : Label W) := y.cell.below x.cell ∧ z.cell.below x.cell

open Classical in
def value (x : Label W) (b : Bool) (U : Col) (y z : Label W) :=
  if range x y z then read x b U y z else b = false

def low (i : W.Ix) (U : Col) (x : Label W) :=
  (∀ {j} (D : W.Route i j) V, Step D 1 U V → ¬ (move D (U 0) (V 0) x).bit true) ∧
  x.bit false

def full (i : W.Ix) (U : Col) (x : Label W) := low i U x ∧ Cell.free i U x.cell

def reject (i : W.Ix) (U : Col) (x : Label W) (b : Bool) (y z : Label W) :=
  ∀ {j} (D : W.Route i j) V, Step D 3 U V →
    ¬ value (move D (U 0) (V 0) x) b V (move D (U 0) (V 0) y) (move D (U 0) (V 0) z)

def Next (i : W.Ix) (U : Col) :=
  ∃ V, W.Used i V ∧ Ray.Edge (W.cap i) W.h U V

structure Pre (i : W.Ix) (u : Nat) (x y : Label W) : Prop where
  same : x.cell = y.cell
  digits : x.cell = .bottom → x.num = y.num
  view : ∀ {j} (D : W.Route i j) {v}, Slot D u v →
    ∀ {U : Col}, Ray.Column (W.cap j) 2 U → U 0 = v →
    ∀ {b p q}, value (move D u v x) b U p q → value (move D u v y) b U p q

structure Form (i : W.Ix) (u : Nat) (x : Label W) : Prop where
  room : u < W.cap i
  cell : Cell.ok W u x.cell
  size : x.height = W.grade i u x.cell
  number : x.cell = .bottom → x.num ≤ W.d i
  base : x.cell = .bottom → ∀ b, x.bit b ↔ b = false
  place : ∀ {j} {D : W.Route i j} {v}, Slot D u v → (move D u v x).cell = x.cell.map D
  count : ∀ {j} {D : W.Route i j} {v}, Slot D u v →
    x.cell = .bottom → (move D u v x).num = x.num
  comp : ∀ {j k} {D : W.Route i j} {E : W.Route j k} {v w},
    Slot D u v → Slot E v w → move E v w (move D u v x) = move (D.thenDo E) u w x
  local_eq : ∀ {L : W.Local i} {v}, Slot L u v → L.Fixes u →
    move L u v x = move (Route.refl i) u v x
  bits : ∀ {j} {D : W.Route i j} {v b}, Slot D u v → x.bit b → (move D u v x).bit b
  restrict : ∀ {L : W.Local i} {v}, Slot L u v → L.Fixes x.cell.cut →
    ∀ {U : Col}, Ray.Column (W.cap i) 2 U → U 0 = v →
    ∀ {b y z}, value (move L u v x) b U y z → value (move (Route.refl i) u v x) b U y z

abbrev Pool (W : Scene H) := W.Ix → Nat → Label W → Prop

structure Rules (A : Pool W) (i : W.Ix) (u : Nat) (x : Label W) : Prop extends Form i u x where
  advance : ∀ {j} {D : W.Route i j} {v}, Slot D u v → Later i j u v → A j v (move D u v x)
  send : ∀ {y z}, A i u y → A i u z → range x y z →
    ∀ {j} {D : W.Route i j} {U V b}, U 0 = u → Step D 2 U V → value x b U y z →
      value (move D u (V 0) x) b V (move D u (V 0) y) (move D u (V 0) z)
  increase : ∀ {y y' z z'}, A i u y → A i u y' → A i u z → A i u z' → range x y z →
    Pre i u y y' → Pre i u z z' → ∀ {U : Col}, Ray.Column (W.cap i) 2 U → U 0 = u →
      ∀ {b}, value x b U y z → value x b U y' z'
  coherent : ∀ {y z}, A i u y → A i u z → range x y z →
    ∀ {U}, U 0 = u → W.Used i U → 6 ≤ W.h → full i U x → full i U y → full i U z →
      (reject i U x true y z → reject i U x false y z → False) ∧
      (Next i U → value x true U y z → value x false U y z → False)

/-- Only smaller codes are visible in recursive calls. -/
def filterAt (W : Scene H) (n : Nat) : Pool W :=
  Rules (fun i u x => ∃ _h : x.height < n, filterAt W x.height i u x)
termination_by n
decreasing_by exact _h

def ok (i : W.Ix) (u : Nat) (x : Label W) := filterAt W x.height i u x

def earlier (x : Label W) : Pool W := fun i u y => ∃ _ : y.height < x.height, ok i u y

theorem spec : ok i u x ↔ Rules (earlier x) i u x := by
  unfold ok
  rw [filterAt]
  rfl

end
end YarnI3.Label
