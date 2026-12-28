import YarnI3.LocalRows
import YarnI3.Decisions

/-! Seven coordinates for each positive cell. Positions beyond the
six-entry column are repeated, so the slot laws are exact equalities
of cells, including after changing table heights. -/
namespace YarnI3
open YarnI3.Dyadic F1PA.Machine LTF.HUGE.Finite Scene
noncomputable section
set_option maxHeartbeats 2300000
set_option maxRecDepth 7000
variable {H : Periods} {W : Scene H} {i j k : W.Ix} {u v w : Nat}

inductive Cell where
  | bottom
  | upper (p : Nat) (A : Nat → Nat)

namespace Cell

def below : Cell → Cell → Prop
  | _,.bottom => False
  | .bottom,.upper _ _ => True
  | .upper _ A,.upper q _ => A 5 < q

def le (x y : Cell) := x = y ∨ below x y

def cut : Cell → Nat
  | .bottom => 0
  | .upper _ A => A 0

def start : Cell → Nat
  | .bottom => 0
  | .upper p _ => p

def depth : Cell → Nat
  | .bottom => 0
  | .upper _ A => A 5 + 1

def ok (W : Scene H) (u : Nat) : Cell → Prop
  | .bottom => True
  | .upper p A => c H W.h < p ∧ p < A 0 ∧ Ray.Column u 5 A ∧ ∀ n, 5 ≤ n → A n = A 5

def map (D : W.Route i j) : Cell → Cell
  | .bottom => .bottom
  | .upper p A => .upper (D.go p) (D.go ∘ A)

variable {D : W.Route i j} {E : W.Route j k} {x y z : Cell}

theorem tail_bound {A : Nat → Nat} (b : Ray.Column u 5 A) (t : ∀ n, 5 ≤ n → A n = A 5)
    (n : Nat) : A n < u := by
  rcases Nat.le_total n 5 with q|q
  · exact inside b q
  rw [t n q]
  exact b.room

theorem depth_le (g : ok W u x) : x.depth ≤ u := by
  cases x with
  | bottom => exact Nat.zero_le _
  | upper p A => exact g.2.2.1.room

theorem ordered (g : ok W v y) (l : below x y) : x.depth < y.depth := by
  cases y with
  | bottom => exact l.elim
  | upper q B =>
    cases x with
    | bottom => exact Nat.zero_lt_succ _
    | upper p A => exact Nat.succ_lt_succ (Nat.lt_trans l
        (Nat.lt_of_lt_of_le g.2.1 (Scene.below g.2.2.1 (Nat.zero_le _))))

theorem trans (g : ok W v y) (a : below x y) (b : below y z) : below x z := by
  cases y with
  | bottom => exact a.elim
  | upper q B =>
    cases z with
    | bottom => exact b.elim
    | upper =>
      cases x with
      | bottom => trivial
      | upper => exact Nat.lt_trans (Nat.lt_of_lt_of_le a
          (Nat.le_trans (Nat.le_of_lt g.2.1) (Scene.below g.2.2.1 (Nat.zero_le _)))) b

theorem room {p A} (g : ok W u (.upper p A)) : p < u :=
  Nat.lt_trans g.2.1 (inside g.2.2.1 (Nat.zero_le _))

theorem valid (g : ok W u x) (s : Slot D u v) : ok W v (x.map D) := by
  cases x with
  | bottom => trivial
  | upper p A =>
    have l := D.strict (room g) s.low
    have r := D.strict g.2.2.1.room s.low
    have t := Nat.lt_trans l s.low
    refine ⟨Nat.lt_of_lt_of_le g.1 (D.nondecreasing t),
      D.strict g.2.1 (D.take s.low (Nat.le_of_lt (inside g.2.2.1 (Nat.zero_le _)))),
      ⟨Nat.lt_of_lt_of_le r s.reach,?_⟩,fun n b => congrArg D.go (g.2.2.2 _ b)⟩
    intro a b m n
    exact D.strict (g.2.2.1.ordered _ _ m n) (D.take s.low
      (Nat.le_of_lt (inside g.2.2.1 (pa_le.mp n))))

theorem compose (D : W.Route i j) (E : W.Route j k) (x : Cell) :
    (x.map D).map E = x.map (D.thenDo E) := by
  cases x with
  | bottom => rfl
  | upper p A =>
    simp only [map,Route.chain]
    exact congrArg (Cell.upper _) (funext fun n => (D.chain E _).symm)

theorem fixed {L : W.Local i} (g : ok W u x) (f : L.Fixes u) : x.map L = x := by
  cases x with
  | bottom => rfl
  | upper p A =>
    rw [map,f p (room g)]
    exact congrArg (Cell.upper _) (funext fun n => f _ (tail_bound g.2.2.1 g.2.2.2 n))

theorem stay (g : ok W u x) (l : u < W.cap i) : x.map (Route.refl i) = x :=
  fixed g fun _ h => Route.same _ (Nat.lt_trans h l)

theorem below_iff (a : ok W u x) (b : ok W u y) (s : Slot D u v) :
    below (x.map D) (y.map D) ↔ below x y := by
  cases x <;> cases y <;> try exact Iff.rfl
  rename_i p A q B
  exact ⟨fun h => Nat.lt_of_not_ge fun t => Nat.not_lt_of_ge (D.mono t) h,
    fun h => D.strict h (D.take s.low (Nat.le_of_lt (room b)))⟩

theorem inj (a : ok W u x) (b : ok W u y) (s : Slot D u v) (e : x.map D = y.map D) :
    x = y := by
  cases x <;> cases y <;> simp only [map] at e <;> try contradiction
  · rfl
  rename_i p A q B
  have t {m n} (l : m < u) (r : n < u) (h : D.go m = D.go n) : m = n := by
    rcases Nat.lt_trichotomy m n with k|k|k
    · exact (Nat.ne_of_lt (D.strict k (D.take s.low (Nat.le_of_lt r))) h).elim
    · exact k
    exact (Nat.ne_of_lt (D.strict k (D.take s.low (Nat.le_of_lt l))) h.symm).elim
  have z := Cell.upper.inj e
  rw [t (room a) (room b) z.1]
  exact congrArg (Cell.upper _) (funext fun n => t (tail_bound a.2.2.1 a.2.2.2 n)
    (tail_bound b.2.2.1 b.2.2.2 n) (congrFun z.2 n))

def space (H : Periods) : Domain H := fun W => {
  α := Cell
  ok := fun _ => ok W
  move := fun D _ _ => map D
  valid := fun g s => valid g s
  stay := fun g s => stay g s
  compose := fun _ _ _ => compose _ _ _
  fixed := fun g s h => (fixed g h).trans (stay g s.source).symm }

end Cell
end
end YarnI3
