import YarnI3.Laver

/-! Critical endpoints, their cofinality, and the entire initial segment below
the first one. No well-foundedness is needed for these calculations. -/
namespace YarnI3.Dyadic
open F1PA F1PA.Machine F1PA.Machine.Ray LTF.HUGE.Finite
noncomputable section
set_option maxHeartbeats 1800000

variable (H : Periods)
def c : Nat → Nat
  | 0 => 0
  | i+1 => row H 0 (c i)

theorem c_zero : c H 0 = 0 := rfl
theorem c_step (i) : c H (i+1) = row H 0 (c H i) := rfl

theorem c_cover (i : Nat) {z} (l : c H i < z) : height (K z i) = c H i := by
  induction i with
  | zero =>
    rw [k_zero]
    exact height_size (0 : Nat)
  | succ i ih =>
    have p := row_ge H 0 (c H i)
    rw [c_step] at l ⊢
    rw [show K z (i+1) = star (size z) (K z 0) (K z i) by rw [k_zero]; exact KS z i,
      crit_app (vk z 0) (vk z i),ih (by omega)]
    exact row_read H l

theorem c_shift {i j : Nat} (g : i ≤ j) : row H i (c H j) = c H (j+1) := by
  let z := max (row H i (c H j)) (c H (j+1)) + 1
  have p := row_ge H i (c H j)
  have s : star (size z) (K z i) (K z j) = K z (j+1) := shift_K z (pa_le.mpr g)
  have q := congrArg height s
  rw [crit_app (vk z i) (vk z j),c_cover H j (by omega),c_cover H (j+1) (by omega),
    row_read H (by omega)] at q
  exact q

theorem c_strict_step (i : Nat) : c H i < c H (i+1) := by
  let z := max (c H i) (c H (i+1)) + 1
  have q : height (K z i) < z := by rw [c_cover H i (by omega)]; omega
  have k : height (K z i) < act z (K z i) (height (K z i)) := move (vk z i) q
  have x := c_shift H (Nat.le_refl i)
  rwa [c_cover H i (by omega),row_read H (by omega),x] at k

theorem c_ge (i : Nat) : i ≤ c H i := by
  induction i with
  | zero => exact Nat.zero_le _
  | succ i ih => exact Nat.lt_of_le_of_lt ih (c_strict_step H i)

theorem c_mono {i j : Nat} (l : i ≤ j) : c H i ≤ c H j := by
  induction l with
  | refl => exact Nat.le_refl _
  | step _ ih => exact Nat.le_of_lt (Nat.lt_of_le_of_lt ih (c_strict_step H _))

theorem c_strict {i j : Nat} (l : i < j) : c H i < c H j :=
  Nat.lt_of_lt_of_le (c_strict_step H i) (c_mono H l)

theorem c_eq_v30 (t : Total) (i : Nat) : c H i = critical t i := by
  induction i with
  | zero => exact (critical_zero t).symm
  | succ i ih =>
    rw [← c_shift H (Nat.le_refl i),ih,row_eq_v30 H t]
    exact value_crit t i

theorem row_fixed {x i : Nat} (l : x < c H i) : row H i x = x := by
  let z := max (row H i x) (c H i) + 1
  rw [← row_read H (z := z) (by omega)]
  exact fixed (vk z i) (by rw [c_cover H i (by omega)]; exact l)

theorem push_fixed {x i t : Nat} (l : x < c H i) : (yarn H).push i t x = x := by
  induction t with
  | zero => rfl
  | succ t ih =>
    by_cases p : i ≤ t
    · rw [Tower.push_step _ p,ih]
      exact row_fixed H (Nat.lt_of_lt_of_le l (c_mono H p))
    exact Tower.push_id _ (by omega)

theorem push_c {i t : Nat} (l : i ≤ t) (r) :
    (yarn H).push i t (c H (i+r)) = c H (t+r) := by
  induction l with
  | refl => exact Tower.push_refl _ _ _
  | @step t l ih =>
    rw [Tower.push_step _ l,ih,Nat.succ_add]
    exact c_shift H (Nat.le_add_right t r)

def anchor (r : Nat) := (yarn H).pt 0 (c H r)

theorem anchor_at (i r : Nat) : anchor H r = (yarn H).pt i (c H (i+r)) := by
  have p := push_c H (Nat.zero_le i) r
  rw [Nat.zero_add] at p
  exact ((yarn H).stage_eq (Nat.zero_le i) _).trans (congrArg _ p)

theorem anchors_increase {p q} (l : p < q) : (yarn H).lt (anchor H p) (anchor H q) :=
  ((yarn H).at_lt 0).mpr (c_strict H l)

theorem anchors_cofinal (x : (yarn H).Point) : ∃ r, (yarn H).lt x (anchor H r) := by
  obtain ⟨b,l⟩ := (yarn H).cofinal 0 x
  exact ⟨b+1,(yarn H).linear.trans l (((yarn H).at_lt _).mpr
    (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (c_ge H _)))⟩

def early (x : Nat) := (yarn H).pt (x+1) x

theorem early_at {x i} (l : x < c H i) : early H x = (yarn H).pt i x := by
  let t := max i (x+1)
  have d : x < c H (x+1) := Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (c_ge H _)
  unfold early
  rw [Tower.stage_eq _ (Nat.le_max_right i (x+1)) x,
      Tower.stage_eq _ (Nat.le_max_left i (x+1)) x,
      push_fixed H l,push_fixed H d]

theorem early_lt {x y} : (yarn H).lt (early H x) (early H y) ↔ x < y := by
  let t := max x y + 1
  have p := c_ge H t
  rw [early_at H (i := t) (x := x) (by omega),early_at H (i := t) (x := y) (by omega)]
  exact (yarn H).at_lt _

theorem below_zero (p : (yarn H).Point) :
    (yarn H).lt p (anchor H 0) ↔ ∃ x, p = early H x := by
  constructor
  · obtain ⟨i,b,rfl⟩ := (yarn H).repr p
    rw [anchor_at H i, Nat.add_zero,Tower.at_lt]
    exact fun l => ⟨b,(early_at H l).symm⟩
  rintro ⟨x,rfl⟩
  rw [anchor_at H (x+1),Nat.add_zero]
  exact ((yarn H).at_lt _).mpr (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (c_ge H _))

def omegaOrder : WO :=
  ⟨Nat,(· < ·),⟨Nat.lt_irrefl,Nat.lt_trans,Nat.lt_trichotomy⟩,Nat.lt_wfRel.wf⟩

theorem first_cut (wf : WellFounded (yarn H).lt) :
    WO.typeOf (((yarn H).order wf).cut (anchor H 0)) = WO.typeOf omegaOrder := by
  apply WO.type_eq.mpr
  let B := ((yarn H).order wf).cut (anchor H 0)
  have cover (x : B.α) : ∃ b, x.val = early H b := (below_zero H _).mp x.property
  obtain ⟨f,eq⟩ := Classical.axiomOfChoice cover
  constructor
  · refine ⟨⟨f,?_⟩⟩
    intro x y l
    apply (early_lt H).mp
    rw [← eq,← eq]
    exact l
  · exact ⟨⟨fun i => ⟨early H i,(below_zero H _).mpr ⟨i,rfl⟩⟩,fun h => (early_lt H).mpr h⟩⟩

end
end YarnI3.Dyadic
