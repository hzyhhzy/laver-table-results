import YarnI3.Columns

/-!
The first two conditions of Lemma 8.1 for a source-stage reserve.
Usable columns are closed under *arbitrary* unsaturated local actions.
The margin survives these actions without a fixpoint assumption.
-/
namespace YarnI3.Dyadic
open F1PA F1PA.Machine F1PA.Machine.Ray LTF.HUGE.Finite
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 6000

variable {H : Periods} {h b t v n : Nat} {U : Nat → Nat}

inductive Usable (H : Periods) (h t b : Nat) : (Nat → Nat) → Prop where
  | root {U : Nat → Nat} (e : Ray.Edge b h (c H) U) (large : c H t ≤ U 0) : Usable H h t b U
  | image {U : Nat → Nat} {q : Nat} (u : Usable H h t b U) (row : Valid (size b) q)
      (survive : act b q (U h) < b) : Usable H h t b (fun i => act b q (U i))

theorem Usable.column (u : Usable H h t b U) : Ray.Column b h U := by
  induction u with
  | root e _ => exact e.right
  | image _ row survive ih => exact ih.image row (fun _ _ => rfl) survive

theorem Usable.large (u : Usable H h t b U) : c H t ≤ U 0 := by
  induction u with
  | root _ g => exact g
  | image p row _ ih =>
    exact Nat.le_trans ih (pa_le.mp (expansive row
      (pa_le.mpr (Nat.le_of_lt (p.column.inRange (pa_le.mpr (Nat.zero_le _)))))))

theorem Usable.high (u : Usable H h t b U) (l : 1 ≤ h) : c H t ≤ U 1 :=
  Nat.le_trans u.large (pa_le.mp
    (u.column.mono (pa_le.mpr (Nat.zero_le 1)) (pa_le.mpr l)))

theorem spread {b q x y k : Nat} (r : Valid (size b) q) (l : x+k ≤ y)
    (s : y < b) (g : act b q y < b) : act b q x + k ≤ act b q y := by
  have m := pa_le.mp (full_mono r (pa_le.mpr l))
  have t : act b q (x+k) < b := Nat.lt_of_le_of_lt m g
  exact Nat.le_trans (pa_le.mp (distance (x := x) (d := k) r
    (pa_le.mpr (show x+k ≤ b by omega)) t)) m

theorem Usable.margin (u : Usable H (h+1) t b U) (a : Total) (l : 1 ≤ h) :
    U 1 + c H t ≤ U (h+1) := by
  induction u with
  | @root V e g =>
    have ec : c H = critical a := funext (c_eq_v30 H a)
    rw [ec] at e
    exact Nat.le_trans (Nat.add_le_add_left g _) (pa_le.mp
      (edge_margin (h := h) e (pa_le.mpr l)))
  | image p row survive ih =>
    exact spread row ih p.column.room survive

/-- An ordered family of shorter columns, with an edge between every
pair. This packages just the output used by cell construction. -/
def Chain (b h n : Nat) (U : Nat → Nat) :=
  ∃ V : Nat → Nat → Nat,
    (∀ i, i < n → Ray.Edge b h U (V i)) ∧
    (∀ i j, i < j → j < n → Ray.Edge b h (V i) (V j)) ∧
    (∀ i, i < n → V i h < U (h+1))

theorem Chain.image {q} (l : Chain b h n U) (r : Valid (size b) q)
    (p : U (h+1) < b) (s : act b q (U (h+1)) < b) : Chain b h n (fun i => act b q (U i)) := by
  obtain ⟨V,front,middle,last⟩ := l
  have w i hi : act b q (V i h) < act b q (U (h+1)) :=
    strict r (last i hi) (pa_le.mpr (Nat.le_of_lt p)) s
  refine ⟨fun i j => act b q (V i j),?_,?_,w⟩
  · intro i hi
    exact (front i hi).carry r (fun _ _ => rfl) (fun _ _ => rfl) (Nat.lt_trans (w i hi) s)
  intro i j ij hj
  exact (middle i j ij hj).carry r (fun _ _ => rfl) (fun _ _ => rfl) (Nat.lt_trans (w j hj) s)

theorem Usable.shorter (u : Usable H (h+1) t b U) (a : Total)
    (clock : time (h+1) 0 ≤ t) (l : n ≤ digit (h+1) t + 1) : Chain b h n U := by
  induction u with
  | @root V e g =>
    have ec : c H = critical a := funext (c_eq_v30 H a)
    rw [ec] at e g
    have bound : h+1+n*stride (h+1) < t := by
      obtain ⟨x,_,d⟩ := digit_ready clock
      change t = h+1+1 + (digit (h+1) t+1) * stride (h+1) + x at d
      have := Nat.mul_le_mul_right (stride (h+1)) l
      omega
    obtain ⟨q,k⟩ := short_chain (h := h) (t := t) (n := n) e (pa_le.mpr g) bound
    exact ⟨_,k.initial,k.between,k.final⟩
  | image p row survive ih => exact ih.image row p.column.room survive

theorem Usable.protect (u : Usable H (h+1) t b U) (a : Total) (l : 1 ≤ h)
    (clock : time (h+1) 0 ≤ t) (later : t ≤ v) :
    c H v ≤ (yarn H).push t v (U 1) ∧
    (yarn H).push t v (U 1) < (budget H (h+1)).next t b v := by
  apply (budget H (h+1)).protected_prefix later (u.high (by omega))
  have w := Nat.le_trans (digit_cost clock) (c_ge H t)
  exact Nat.lt_of_le_of_lt (Nat.le_trans (Nat.add_le_add_left w _) (u.margin a l)) u.column.room

theorem Usable.survives (u : Usable H (h+1) t b U) (a : Total) (l : 1 ≤ h)
    (clock : time (h+1) 0 ≤ t) (later : t ≤ v) :
    let z := (budget H (h+1)).next t b v
    c H v < z ∧ act z (Ray.block z t (v-t)) (U 1) < z := by
  obtain ⟨w,m⟩ := u.protect a l clock later
  dsimp only
  rw [block_clipped H a later,Nat.min_eq_right (Nat.le_of_lt m)]
  exact ⟨Nat.lt_of_le_of_lt w m,m⟩

end
end YarnI3.Dyadic
