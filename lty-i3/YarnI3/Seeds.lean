import YarnI3.SpotLaws

/-! Record sources from Section 12.2, containing only a bounded prefix
of the original synchronized edge. The transported row is the full
application, even when it is not determined by its action on the prefix. -/
namespace YarnI3.Label
open YarnI3.Dyadic F1PA.Machine LTF.HUGE.Finite Scene
noncomputable section
set_option maxHeartbeats 3100000
set_option maxRecDepth 10000
variable {H : Periods} {W : Scene H} {i j k : W.Ix} {u v w : Nat} {P : Domain H}
  {F : Clause P} {x x' y y' z : Label W} {U V T : Col} {b : Bool}
  {D : W.Route i j} {E : W.Route j k} {L M Q : W.Local i}

structure Seed (F : Clause P) (i : W.Ix) where
  O : Col
  R : W.Local i
  edge : Ray.Edge (W.cap i) F.width O (R.go ∘ O)
  plateau : ∀ n, F.width ≤ n → O n = O F.width
  p : (P W).α
  param : (P W).ok i (O 0) p
  d : Cell
  c : Cell
  gd : Cell.ok W (O 0) d
  gc : Cell.ok W (O 0) c
  dc : d.below c
  dc' : (d.map R).below c

namespace Seed
variable (a : Seed F i)

abbrev next := a.R.go ∘ a.O
abbrev r := a.next F.width

theorem pos : a.c ≠ .bottom := fun e => by
  have z := a.dc
  rw [e] at z
  exact z

theorem cut : a.c.cut < a.O 0 := Cell.cut_lt a.gc a.pos
theorem live : a.r < W.cap i := a.edge.right.room
theorem gap (n : Nat) : a.O n < a.next 0 := by
  rcases Nat.le_total n F.width with l|l
  · exact Nat.lt_of_le_of_lt (Scene.below a.edge.left l) a.edge.gap
  rw [a.plateau _ l]
  exact a.edge.gap
theorem bound (n : Nat) : a.next n ≤ a.r := by
  rcases Nat.le_total n F.width with l|l
  · exact Scene.below a.edge.right l
  change a.R.go (a.O n) ≤ a.R.go (a.O F.width)
  rw [a.plateau _ l]
  exact Nat.le_refl _
theorem before (n : Nat) : a.O n < a.r := Nat.lt_of_lt_of_le (a.gap n) (a.bound 0)
theorem baseSlot (h : D.go a.r < W.cap j) : Slot D (a.O 0) (D.go (a.O 0)) :=
  Slot.arrive (D.take h (Nat.le_of_lt (a.before 0)))

theorem edgeSlot : Slot a.R (a.O 0) (a.next 0) :=
  Slot.arrive (Nat.lt_of_le_of_lt (a.bound 0) a.live)

theorem next_image (D : W.Route i j) :
    (D.raise a.R).go ∘ (D.go ∘ a.O) = D.go ∘ a.next :=
  funext fun _ => D.raise_go _ _

def lift {j} (D : W.Route i j) (h : D.go a.r < W.cap j) : Seed F j where
  O := D.go ∘ a.O
  R := D.raise a.R
  edge := by
    rw [a.next_image]
    exact D.arrow.carry W.total a.edge h
  plateau := fun n l => congrArg D.go (a.plateau n l)
  p := (P W).move D (a.O 0) (D.go (a.O 0)) a.p
  param := (P W).valid a.param (a.baseSlot h)
  d := a.d.map D
  c := a.c.map D
  gd := Cell.valid a.gd (a.baseSlot h)
  gc := Cell.valid a.gc (a.baseSlot h)
  dc := (Cell.below_iff a.gd a.gc (a.baseSlot h)).mpr a.dc
  dc' := by
    rw [Cell.compose,← D.exchange,← Cell.compose]
    have e := Slot.extend a.edgeSlot.inc a.edgeSlot.room
    have c := Cell.valid a.gc e
    rw [Cell.stay a.gc e.source] at c
    exact (Cell.below_iff (Cell.valid a.gd a.edgeSlot) c
      (Slot.arrive (D.take h (a.bound 0)))).mpr a.dc'

@[simp] theorem lift_next (h : D.go a.r < W.cap j) : (a.lift D h).next = D.go ∘ a.next :=
  a.next_image _

@[simp] theorem lift_r (h : D.go a.r < W.cap j) : (a.lift D h).r = D.go a.r :=
  D.raise_go _ _

theorem ext {a a' : Seed F i} (o : a.O = a'.O) (r : a.R = a'.R) (p : a.p = a'.p)
    (d : a.d = a'.d) (c : a.c = a'.c) : a = a' := by
  cases a
  cases a'
  simp only at o r p d c
  subst_vars
  rfl

theorem lift_id (g : (Route.refl i).go a.r < W.cap i) :
    a.lift (Route.refl i) g = a := by
  apply ext
  · exact funext fun n => Route.same _ (Nat.lt_trans (a.before n) a.live)
  · exact Route.raise_id _
  · change (P W).move _ _ _ a.p = _
    rw [Route.same _ (a.baseSlot g).source]
    exact (P W).stay a.param (a.baseSlot g).source
  · exact Cell.stay a.gd (a.baseSlot g).source
  exact Cell.stay a.gc (a.baseSlot g).source

theorem lift_comp (g : D.go a.r < W.cap j) (h : E.go (a.lift D g).r < W.cap k)
    (t : (D.thenDo E).go a.r < W.cap k) :
    (a.lift D g).lift E h = a.lift (D.thenDo E) t := by
  apply ext
  · exact funext fun n => (D.chain E _).symm
  · exact (D.raise_chain E _).symm
  · change (P W).move E (D.go (a.O 0)) (E.go (D.go (a.O 0)))
      ((P W).move D (a.O 0) (D.go (a.O 0)) a.p) =
      (P W).move (D.thenDo E) (a.O 0) ((D.thenDo E).go (a.O 0)) a.p
    rw [Route.chain]
    exact (P W).compose a.param (a.baseSlot g) ((a.lift D g).baseSlot h)
  · exact Cell.compose D E _
  exact Cell.compose D E _

def Fits (u : Nat) := a.r < u ∧ u < W.cap i

theorem fits_slot (f : a.Fits u) (s : Slot D u v) : D.go a.r < W.cap j :=
  D.take s.low (Nat.le_of_lt f.1)

theorem lift_fits (f : a.Fits u) (s : Slot D u v) (h : D.go a.r < W.cap j) :
    (a.lift D h).Fits v :=
  ⟨(a.lift_r h).symm ▸ Nat.lt_of_lt_of_le (D.strict f.1 s.low) s.reach,s.room⟩

theorem fits_cell (f : a.Fits u) : Cell.ok W u a.c := by
  have s := Slot.extend (Nat.le_of_lt (Nat.lt_trans (a.before 0) f.1)) f.2
  have p := Cell.valid a.gc s
  rwa [Cell.stay a.gc s.source] at p

end Seed

end
end YarnI3.Label
