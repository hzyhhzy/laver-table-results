import YarnI3.LiteralTables
import LT.Orbit

/-! Convert between the zero-based Hu tables, v30's top representative, and the numerical arithmetic operation. Both row and column reductions are explicit. -/
namespace YarnI3.Dyadic
open F1PA F1PA.Machine F1PA.Machine.Ray
open scoped LTF.HUGE.Finite
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 7600
variable {d a b z i x y : Nat}

theorem table_mod (p : 0 < a) (ha : a ≤ 2^z) (q : 0 < b) (hb : b ≤ 2^z) :
    Laver.table z a b = F1.table (2^z) a b % 2^z := by
  generalize f : 2^z - a = m
  induction m using Nat.strongRecOn generalizing a b with
  | ind m ih =>
    rcases Nat.lt_or_eq_of_le ha with k|rfl
    · induction b with
      | zero => omega
      | succ b j =>
        by_cases g : b = 0
        · subst b
          rw [F1.table_one k,Laver.table_one]
        have e : b < 2^z := by omega
        have l : 0 < b := by omega
        rw [F1.table_succ k l e,Laver.table_step,j l (Nat.le_of_lt e),Laver.table_mod_left]
        have t := F1.table_bound ha l (Nat.le_of_lt e)
        have u := t.2.2 k
        exact ih _ (show 2^z-F1.table (2^z) a b < m by omega) t.1 t.2.1
          (Nat.zero_lt_succ _) k rfl
    simp [Laver.table,F1.table_top]

theorem table_star (p : 0 < a) (ha : a ≤ 2^z) (q : 0 < b) (hb : b ≤ 2^z) :
    Laver.table z a b = star (2^z) a b % 2^z := by
  rw [table_mod p ha q hb,table_eq p ha q hb]

theorem v_eq_height (p : 0 < a) (h : a ≤ 2^z) : Laver.v z a = height a := by
  have u : height a ≤ z := pa_le.mp (bound ⟨p,pa_le.mpr h⟩)
  have eq (i) (q : i ≤ z) : i ≤ Laver.v z a ↔ i ≤ height a :=
    (Laver.le_v q a).trans ((divides (a:=a) (t:=i) p).trans pa_le)
  exact Nat.le_antisymm ((eq _ (Laver.v_le _ _)).mp (Nat.le_refl _)) ((eq _ u).mpr (Nat.le_refl _))

theorem act_eq (p : 0 < a) (ha : a ≤ 2^z) (h : b ≤ z) :
    Laver.act z a b = act z a b := by
  have t := Nat.pow_le_pow_right (n:=2) (by decide) h
  rw [Laver.act,table_star p ha (Nat.two_pow_pos _) t,Laver.v_mod]
  have v : Valid (size z) (star (2^z) a (2^b)) :=
    legal ⟨p,pa_le.mpr ha⟩ ⟨Nat.two_pow_pos _,pa_le.mpr t⟩
  exact v_eq_height v.1 (pa_le.mp v.2)

theorem R_eq (z i : Nat) : Laver.R z 1 i = K z i % 2^z := by
  induction i with
  | zero => rw [k_zero,Laver.R]
  | succ i ih =>
    have e : K z (i+1) = star (2^z) 1 (K z i) := KS z i
    rw [Laver.R,ih,Laver.table_mod_right,e]
    exact table_star (by decide) (Nat.two_pow_pos _) (vk z i).1 (pa_le.mp (vk z i).2)

theorem R_act (l : b ≤ z) :
    Laver.act z (Laver.R z 1 i) b = act z (K z i) b := by
  rw [R_eq,← act_eq (vk z i).1 (pa_le.mp (vk z i).2) l,Laver.act,Laver.table_mod_left]
  rfl

theorem stable_action (H : Periods) (l : row H i b < z) :
    Laver.act z (Laver.R z 1 i) b = row H i b :=
  (R_act (Nat.le_trans (row_ge H i b) (Nat.le_of_lt l))).trans (row_read H l)

end
end YarnI3.Dyadic
