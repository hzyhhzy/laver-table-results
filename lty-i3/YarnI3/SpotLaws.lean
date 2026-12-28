import YarnI3.Costs

/-! Cell geometry used by both the reading and the storage steps. -/
namespace YarnI3.Cell
open YarnI3.Dyadic Scene F1PA.Machine LTF.HUGE.Finite
noncomputable section
set_option maxHeartbeats 1900000
variable {H : Periods} {W : Scene H} {i j : W.Ix} {u v : Nat}
  {x y z : Cell} {D : W.Route i j} {L : W.Local i}

def seq : Cell → Nat → Nat
  | bottom => fun _ => 0
  | upper _ A => A

theorem unpack_upper (e : x ≠ bottom) : x = upper x.start x.seq := by
  cases x
  · contradiction
  rfl

theorem cut_eq (x : Cell) : x.cut = x.seq 0 := by cases x <;> rfl

theorem seq_ok (g : ok W u x) (h : x ≠ bottom) : Ray.Column u 5 x.seq := by
  cases x
  · contradiction
  exact g.2.2.1

theorem cut_lt (g : ok W u x) (h : x ≠ bottom) : x.cut < u := by
  rw [cut_eq]
  exact inside (seq_ok g h) (Nat.zero_le _)

theorem seq_action (h : x ≠ bottom) (D : W.Route i j) : (x.map D).seq = D.go ∘ x.seq := by
  cases x
  · contradiction
  rfl

theorem cut_action (h : x ≠ bottom) (D : W.Route i j) : (x.map D).cut = D.go x.cut := by
  rw [cut_eq,cut_eq,seq_action h]; rfl

theorem pos_action (h : x ≠ bottom) (D : W.Route i j) : x.map D ≠ bottom := by
  cases x
  · contradiction
  exact fun e => Cell.noConfusion e

theorem le_iff (g : ok W u x) (a : ok W u y) (s : Slot D u v) :
    le (x.map D) (y.map D) ↔ le x y :=
  or_congr ⟨inj g a s,congrArg (map D)⟩ (below_iff g a s)

theorem first_fix (g : ok W u x) (f : L.Fixes x.cut) :
    (x.map L).start = x.start := by
  cases x
  · rfl
  exact f _ g.2.1

theorem below_fixed (g : ok W u x) (f : L.Fixes x.cut) (y : Cell) :
    y.below (x.map L) ↔ y.below x := by
  cases x with
  | bottom => rfl
  | upper p A =>
    have l : L.go p = p := f p g.2.1
    rw [map,l]
    cases y <;> exact Iff.rfl

theorem lower_fixed (g : ok W u x) (a : ok W u y) (l : y.below x)
    (f : L.Fixes x.cut) : y.map L = y := by
  cases x with
  | bottom => exact l.elim
  | upper p A =>
    cases y with
    | bottom => rfl
    | upper q B =>
      have z : B 5 < A 0 := Nat.lt_trans l g.2.1
      have h (n) : B n < A 0 := by
        rcases Nat.le_total n 5 with t|t
        · exact Nat.lt_of_le_of_lt (Scene.below a.2.2.1 t) z
        rwa [a.2.2.2 n t]
      rw [map,f _ (Nat.lt_trans a.2.1 (h 0))]
      exact congrArg (upper _) (funext fun n => f _ (h n))

theorem lower_le (g : ok W u y) (a : le x y) (l : y.below z) : x.below z := by
  rcases a with rfl|r
  · exact l
  exact trans g r l

theorem admit_witness {U : Nat → Nat} (h : x ≠ bottom) (g : free i U x) :
    ∃ Q : W.Local i, Q.Fixes x.cut ∧ (∀ k, k ≤ 5 → Q.go (x.seq k) = U k) ∧
      Q.go (U 5) ≤ U 6 := by
  cases x
  · contradiction
  exact g

end
end YarnI3.Cell
