import Two.SmallLiteral
import Two.Endpoint

/-! Realizing all the diagrams at the order of a single nonzero word. -/
set_option autoImplicit false
noncomputable section
namespace Q5Bounds.Q5
open FiniteTable Lower

theorem nine_le_word {d : Nat} (hit : word d ≠ 0) : 9 ≤ d := by
  let m := d+9
  have high : 9 ≤ m := by omega
  have h : Third.cut tables m < d := word_live hit
  have ok : Third.cut tables m < m := by omega
  have a := (Third.gate high ok).2.1
  have b : Third.pivot tables m ≤ Third.cut tables m := by
    unfold Third.pivot Third.cut Third.triple
    rw [← Third.eightFour (F:=tables) high]
    exact act_mono tables m _ (act_mono tables m _ (act_mono tables m _ (act_mono tables m _ (by decide))))
  have low := act_from_low tables m 1 3 256 8 high (LowProducts.v1_8 (tables 9)) (by decide) (by decide)
  have c := act_mono tables m 1 (by decide : 3 ≤ 4)
  omega

theorem word_funding {d : Nat} (hit : word d ≠ 0) : Two.Funded d :=
  Two.fromCut (nine_le_word hit) (Nat.lt_of_not_le fun h => hit ((word_test d d le_rfl).mp h))

def AtOrder17 (d : Nat) : Prop := 2^17 ≤ period d 1 ∧ ∀ r < d, period r 1 < 2^17

/-- A comparison in one finite table pays for the signs of the entire bound. -/
theorem comparison_to_word {m : Nat}
    (lt : Third.cut tables m < act tables m 1 16)
    (ok : act tables m 1 16 < m) :
    ∃ c, word c ≠ 0 ∧ ∃ d, AtOrder17 d ∧ c < d := by
  let c := Third.cut tables m + 1
  let d := act tables m 1 16 + 1
  have cm : c ≤ m := lt.trans ok
  have w : word c ≠ 0 := fun he => Nat.not_succ_le_self _ ((word_test c m cm).mpr he)
  have nc (r : Nat) : (tables r).mul 1 (2^16) ≠ 0 ↔ 2^17 ≤ period r 1 := by
    obtain ⟨k,_,eq⟩ := period_is_power_two tables r 1 _ (period_spec r 1)
    constructor
    · intro hx
      have ct : 16 < k := lt_of_not_ge (fun z => hx
        (((tables r).firstZero_iff_mod (period_spec r 1) _).mpr
          (Nat.mod_eq_zero_of_dvd (eq.symm ▸ Nat.pow_dvd_pow 2 z))))
      rw [eq]
      exact Nat.pow_le_pow_right (by decide) ct
    · intro h z
      exact (Nat.pow_lt_pow_right (by decide : 1 < 2) (Nat.lt_succ_self 16)).not_ge
        (h.trans ((tables r).firstZero_le_of_zero (period_spec r 1) (Nat.one_le_pow _ _ (by decide)) z))
  have top : (tables d).mul 1 (2^16) ≠ 0 :=
    (le_act_iff tables m 1 16 d ok).not.mp (Nat.not_succ_le_self _)
  have prev (i : Nat) (hi : i < d) : (tables i).mul 1 (2^16) = 0 :=
    (le_act_iff tables m 1 16 i ((Nat.le_of_lt_succ hi).trans ok.le)).mp
      (Nat.le_of_lt_succ hi)
  refine ⟨c,w,d,⟨(nc _).mp top,?_⟩,Nat.succ_lt_succ lt⟩
  exact fun r hr => lt_of_not_ge fun k => (nc _).mpr k (prev r hr)

#print axioms word_funding
#print axioms comparison_to_word
end Q5Bounds.Q5
end
