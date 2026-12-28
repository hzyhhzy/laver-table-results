import WideJump
import WideCore
import Two.Tower
set_option autoImplicit false
set_option maxHeartbeats 4800000
noncomputable section
namespace Q5Bounds.FiniteTable.JWindow
open LowProducts A17
variable {F : BinaryFamily} {m a b i k z : Nat}
local notation "f" => act F m
local notation "j" => act F m 1
local notation "K" => j 4
local notation "σ" => signature m
set_option quotPrecheck false
local infixl:70 " ⋆ " => (F m).mul

open Q5.Lower Q5.Lower.Two Q5.Lower.Two.Small Q5.Lower.Third
local infixl:65 " ⊚ " => (F m).comp
open Q5Bounds.Q5.Lower.Hierarchy
namespace WideReserve

variable {C G r D h : Nat}
local notation "Z" => (G ⊚ C)
local notation "Y" => (C ⋆ 1)
local notation "A" => (f 7 2)

theorem firstBand (hm : 17 ≤ m) (paid : PeriodAtLeast32 (F m)) {t : Nat} (small : t ≤ 2) :
    ∃ T, σ T = t ∧ 8 ≤ f T t ∧ f T 8 < K := by
  have d := higherData F m paid
  have a12 : j 2 = 4 := aux17 hm (by decide) (by decide) (by decide +kernel) (by decide)
  have a20 : f 2 1 = 2 := aux17 hm (by decide) (by decide) (by decide +kernel) (by decide)
  have a22 : f 2 2 = 4 := aux17 hm (by decide) (by decide) (by decide +kernel) (by decide)
  have a30 : f 3 0 = 2 := aux17 hm (by decide) (by decide) (by decide +kernel) (by decide)
  have a32 : f 3 2 = 4 := aux17 hm (by decide) (by decide) (by decide +kernel) (by decide)
  have a82 : f 8 2 = 2 := aux17 hm (by decide) (by decide) (by decide +kernel) (by decide)
  have a90 : f 9 0 = 1 := aux17 hm (by decide) (by decide) (by decide +kernel) (by decide)
  have a91 : f 9 1 = 2 := aux17 hm (by decide) (by decide) (by decide +kernel) (by decide)
  have a92 : f 9 2 = A := by simpa only [a82,a12,d.p84] using next_small F m 8 2 (by omega) (by decide)
  have lift {b s : Nat} (sig : σ b = s) (two : f b s = 2) (four : f b 2 = 4) :
      σ (9 ⋆ b) = f 9 s ∧ 8 ≤ f (9 ⋆ b) (f 9 s) ∧ f (9 ⋆ b) 8 < K := by
    have lo := (by decide : 8 ≤ 9).trans d.mu_lower
    have gap := (act_mono F m (9 ⋆ b) lo).trans_eq (application_at F m 9 b a92 four)
    exact ⟨by rw [signature_mul,sig],by rw [act_application,two,a92];exact lo,
      gap.trans_lt d.eight_lt_upper⟩
  rcases (show t=0 ∨ t=1 ∨ t=2 by omega) with rfl|rfl|rfl
  · refine ⟨255,signature_from_nine m 255 0 (by omega) (by decide) (by decide),?_,?_⟩
    · exact (aux17 hm (i:=255) (k:=0) (y:=8) (F:=F) (by decide) (by decide)
        (by decide +kernel) (by decide)).ge
    · have a : f 255 8 = 16 := aux17 hm (by decide) (by decide) (by decide +kernel) (by decide)
      rw [a]
      have low : 16 < A := by
        have h := (A17.correct (F 17) A17.verified 7 (by decide) (by decide) 4).trans
          (by decide +kernel : A17.entry 7 4 = 0)
        exact (le_act_iff F m 7 2 17 hm).mpr h
      exact low.trans (d.mu_lt_five.trans (d.five_lt_six.trans
        (d.six_lt_seven.trans (d.seven_lt_eight.trans d.eight_lt_upper))))
  · have a := lift (signature_from_nine m 3 0 (by omega) (by decide) (by decide)) a30 a32
    rw [a90] at a
    exact ⟨9 ⋆ 3,a⟩
  · have a := lift (signature_from_nine m 2 1 (by omega) (by decide) (by decide)) a20 a22
    rw [a91] at a
    exact ⟨9 ⋆ 2,a⟩

theorem smallBand : 8 ≤ fastEpsilon 16346 := by
  have aux (n : Nat) (hn : 10 ≤ n) : 8 ≤ fastEpsilon n := by
    rw [← level_eq]
    have mono : Monotone (fun i => level i n) :=
      monotone_nat_of_le_succ (fun i => Two.level_le_next i n)
    have step : Monotone (fun i => Two.tower i 1) :=
      monotone_nat_of_le_succ (fun i => by rw [Two.tower];exact Nat.lt_two_pow_self.le)
    have lo : 8 ≤ Two.tower 3 1 := by decide
    exact (lo.trans (step (by decide : 3 ≤ 11))).trans
      ((Two.tower_le_level hn).trans (mono (by omega : 1 ≤ n)))
  exact aux _ (by decide)

#print axioms firstBand
#print axioms smallBand
end WideReserve
end Q5Bounds.FiniteTable.JWindow
