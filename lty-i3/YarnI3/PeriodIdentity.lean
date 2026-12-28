import YarnI3.ZeroTables

/-! Equivalence with the original period function. The first action value is exactly the first threshold height minus one. -/
namespace YarnI3.Dyadic
open F1PA F1PA.Machine F1PA.Machine.Ray
open scoped LTF.HUGE.Finite
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 7600
variable {d a b z i x y : Nat}

theorem threshold_above (p : 2^(b+1) ≤ Laver.period z) : b < z := by
  obtain ⟨l,e⟩ := Laver.f_spec z
  rw [e,Nat.pow_le_pow_iff_right (by decide)] at p
  exact Nat.le_trans p l

theorem threshold_hit (p : b ≤ z) :
    2^(b+1) ≤ Laver.period z ↔ F1.table (2^z) 1 (2^b) ≠ 2^z := by
  have e := Nat.pow_le_pow_right (n:=2) (by decide) p
  have g : 1 ≤ 2^z := Nat.two_pow_pos _
  have t := F1.table_bound g (Nat.two_pow_pos b) e
  rw [Laver.threshold_iff,table_mod (by decide) g (Nat.two_pow_pos _) e,
    ne_eq,← Nat.dvd_iff_mod_eq_zero,F1.Finite.divisor_top t.1 t.2.1]

theorem threshold_star (p : b ≤ z) :
    2^(b+1) ≤ Laver.period z ↔ star (2^z) 1 (2^b) < 2^z := by
  have e := Nat.pow_le_pow_right (n:=2) (by decide) p
  have g : 1 ≤ 2^z := Nat.two_pow_pos _
  have t := F1.table_bound g (Nat.two_pow_pos b) e
  rw [threshold_hit p,table_eq (by decide) g (Nat.two_pow_pos _) e]
  exact ⟨Nat.lt_of_le_of_ne t.2.1,Nat.ne_of_lt⟩

theorem periods_iff_LT : Periods ↔ Laver.LT := by
  constructor
  · intro h b
    obtain ⟨z,p,t⟩ := h b
    have e := (threshold_star p).mpr t
    exact ⟨z,Nat.le_trans (Nat.zero_lt_succ b) (threshold_above e),
      Nat.le_trans (Nat.pow_le_pow_right (by decide) (Nat.le_succ _)) e⟩
  intro h b
  obtain ⟨z,_,e⟩ := h (b+1)
  have l := Nat.le_of_lt (threshold_above e)
  exact ⟨z,l,(threshold_star l).mp e⟩

theorem unbounded_iff : Periods ↔ F1.Finite.Family.Unbounded := by
  constructor
  · intro h b
    obtain ⟨z,p,t⟩ := h b
    have e := (threshold_star p).mpr t
    exact ⟨z,threshold_above e,(threshold_hit p).mp e⟩
  intro h b
  obtain ⟨z,p,t⟩ := h b
  have l := Nat.le_of_lt p
  exact ⟨z,l,(threshold_star l).mp ((threshold_hit l).mpr t)⟩

theorem first_period (H : Periods) (b z : Nat) :
    row H 0 b < z ↔ 2^(b+1) ≤ Laver.period z := by
  constructor
  · intro l
    have p := Nat.le_trans (row_ge H 0 b) (Nat.le_of_lt l)
    have g := (spec H 0 b).hits (K_query _ (pa_le.mpr p))
    rw [k_zero] at g
    exact (threshold_star p).mpr (g.mpr l)
  intro e
  have p := Nat.le_of_lt (threshold_above e)
  have g := (spec H 0 b).hits (K_query _ (pa_le.mpr p))
  rw [k_zero] at g
  exact g.mp ((threshold_star p).mp e)

theorem exact_first (H : Periods) (b : Nat) :
    2^(b+1) ≤ Laver.period (row H 0 b + 1) ∧
      ∀ z, 2^(b+1) ≤ Laver.period z → row H 0 b + 1 ≤ z :=
  ⟨(first_period H b _).mp (Nat.lt_succ_self _),fun z => (first_period H b z).mpr⟩

end
end YarnI3.Dyadic
