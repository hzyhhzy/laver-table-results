import NRow
import Two.SmallThreshold
import Two.A17

set_option autoImplicit false
set_option maxHeartbeats 5300000
namespace Q5Bounds.Q5.Lower.Third
open FiniteTable Two Two.Small Q5Bounds.FiniteTable.LowProducts
variable {F : BinaryFamily} {m : Nat}
local notation "f" => act F m
local notation "σ" => signature m
set_option quotPrecheck false
local infixl:70 " ⋆ " => (F m).mul
local infixl:65 " ⊚ " => (F m).comp

theorem aux17 {i k y : Nat} (hm : 17 ≤ m) (hi : 0 < i) (li : i < A17.N)
    (l : signature 17 (A17.entry i (2^k)) = y) (h : y < 17) : f i k = y := by
  have e : (F 17).mul i (2^k) = A17.entry i (2^k) :=
    A17.correct _ A17.verified i hi li _
  have q : signature 17 ((F m).mul i (2^k)) = y := by
    apply Eq.trans _ l
    apply signature_mod_eq
    rw [(F m).projection (F 17) (Nat.pow_dvd_pow 2 hm),← e,
      Nat.mod_eq_of_lt ((F 17).mul_lt _ _)]
  exact (signature_lift hm (q.trans_lt h)).trans q

/-- Shift the block (4,5,6,7) to (12,13,14,15) after acting by j.
    No row existence hypothesis other than the first-row period 32 is used here. -/
theorem shift {a : Nat} (hm : PeriodAtLeast32 (F m)) (small : a < f 1 7) (top : f 1 15 < m) :
    let B := 1 ⋆ 4080
    σ B = f 1 4 ∧ f B (f 1 4) = f 1 12 ∧ f B a < f 1 15 := by
  intro B
  have h17 := row13_size F m (thirteenChain F m (A17.thirteen _) hm).1
  have c4 : f 4080 4 = 12 := aux17 h17 (by decide) (by decide) (by decide +kernel) (by decide)
  have c7 : f 4080 7 = 15 := aux17 h17 (by decide) (by decide) (by decide +kernel) (by decide)
  have cs : σ 4080 = 4 := signature_from_nine m 4080 4 (by omega) (by decide) (by decide)
  have b7 : f B (f 1 7) = f 1 15 := application_at F m 1 4080 rfl c7
  refine ⟨by unfold B;rw [signature_mul,cs],application_at F m 1 4080 rfl c4,?_⟩
  exact (act_strict_below_cap F m B _ _ small (b7.trans_lt top)).trans_eq b7

/-- Reduce the interpolating problem to a row staying below the much
    lower seventh image. A solution at this precision would bypass q(16). -/
theorem narrowShift {S : Nat} (hm : PeriodAtLeast32 (F m))
    (top : f 1 15 < m)
    (s1 : f S 1 = 3) (s2 : f S 2 = 8) (s3 : f S 3 ≤ 12)
    (paid : f 1 4 ≤ f S (f 7 2)) (small : f S (f 9 5) < f 1 7) :
    ∃ R, f R 1 = 3 ∧ f R 2 = 8 ∧ f 1 (f R 3) ≤ f R (f 7 2) ∧
      f R (f 9 5) < f 1 15 := by
  let B := 1 ⋆ 4080
  obtain ⟨sb,b4,bl⟩ := shift hm small top
  have h17 := row13_size F m (thirteenChain F m (A17.thirteen _) hm).1
  have cc : 16 < f 13 16 := by
    have eq := (act13 F m (A17.thirteen _)).trans (Nat.min_eq_right (by omega : 16 ≤ m))
    have room := (thirteenChain F m (A17.thirteen _) hm).2.2
    exact eq.symm.trans_lt (act_strict_below_cap F m 13 2 16 (by decide)
      (room.1.trans (room.2.1.trans room.2.2)))
  have hk : 12 < f 1 4 := by
    have room := (thirteenChain F m (A17.thirteen _) hm).2.2
    exact (show 12 < 16 by decide).trans (cc.trans (room.1.trans room.2.1))
  have fix {x : Nat} (le : x ≤ 12) : f B x = x :=
    fixes_below_signature F m B _ ((le.trans_lt hk).trans_eq sb.symm)
  refine ⟨B ⊚ S,?_,?_,?_,?_⟩
  · rw [act_composition,s1,fix (by decide)]
  · rw [act_composition,s2,fix (by decide)]
  · rw [act_composition,act_composition,fix s3]
    exact (act_mono F m 1 s3).trans (b4.ge.trans (act_mono F m B paid))
  · rw [act_composition];exact bl

#print axioms narrowShift

end Q5Bounds.Q5.Lower.Third
