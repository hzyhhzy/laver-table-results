import YarnI3.BlueprintLaws

/-! Numerals in the bottom cell. The current and future copies agree
at every old index, even when a new stage enlarges the number domain. -/
namespace YarnI3.Label
open YarnI3.Dyadic F1PA.Machine LTF.HUGE.Finite Scene
noncomputable section
set_option maxHeartbeats 2300000
set_option maxRecDepth 8000
variable {H : Periods} {W : Scene H} {i j k : W.Ix} {u v w : Nat}
  {x x' y y' z z' : Label W} {U V : Col} {b : Bool}
  {D : W.Route i j} {E : W.Route j k} {L : W.Local i}

theorem outside (e : x.cell = .bottom) : ¬ range x y z := by
  intro r
  have t := r.1
  rw [e] at t
  exact t

theorem base_value (h : x.cell = .bottom) : value x b U y z ↔ b = false := by
  simp only [value,outside h,↓reduceIte]

theorem bottom_full (g : ok i (U 0) x) (e : x.cell = .bottom) : full i U x := by
  refine ⟨⟨?_,(g.form.base e _).mpr rfl⟩,by rw [e]; trivial⟩
  intro j D V s t
  have a : (move D (U 0) (V 0) x).cell = .bottom := by rw [g.place s.slot,e]; rfl
  exact Bool.noConfusion (((g.extend s.slot).form.base a _).mp t)

structure Digit (i : W.Ix) (u : Nat) where
  val : Nat
  room : u < W.cap i
  bound : val ≤ W.d i

def numbers (W : Scene H) : Blueprint W where
  Src := Digit
  showAt := fun a => ⟨.bottom,a.val,(· = false),fun b _ _ _ => b = false⟩
  room := Digit.room
  valid := fun _ => trivial
  hop := fun {_ _ _ _ D} s a => ⟨a.val,s.room,Nat.le_trans a.bound D.depth⟩
  id := fun _ => rfl
  compose := fun _ _ _ => rfl
  fix := fun _ _ _ => rfl

def beta (a : Digit i u) := (numbers W).build a

@[simp] theorem base_cell (a : Digit i u) : (beta a).cell = .bottom := (numbers W).cell a
@[simp] theorem base_num (a : Digit i u) : (beta a).num = a.val := (numbers W).num a

theorem base_move (a : Digit i u) (s : Slot D u v) :
    move D u v (beta a) = beta (i := j) (u := v)
      ⟨a.val,s.room,Nat.le_trans a.bound D.depth⟩ := (numbers W).action s a

theorem base_ok (a : Digit i u) : ok i u (beta a) := by
  apply (numbers W).realize _ a
  intro i u a ih
  have c : ((numbers W).build a).cell = .bottom := (numbers W).cell _
  refine ⟨?_,?_,fun _ _ r => (outside c r).elim,fun _ _ _ _ r => (outside c r).elim,
    fun _ _ r => (outside c r).elim⟩
  · apply (numbers W).form a (fun _ => Digit.bound a) (fun _ _ => Iff.rfl)
      (fun _ => rfl) (fun _ _ => rfl) (fun _ t => t)
    intro L v s _ U _ _ b y z h
    exact h
  intro j D v s t
  rw [(numbers W).action s]
  exact ih s t

theorem inhabited_at (l : u < W.cap i) :
    ∃ x, ok i u x ∧ x.cell = .bottom ∧ x.num = 0 := by
  let a : Digit i u := ⟨0,l,Nat.zero_le _⟩
  exact ⟨beta a,base_ok a,base_cell a,base_num a⟩

end
end YarnI3.Label
