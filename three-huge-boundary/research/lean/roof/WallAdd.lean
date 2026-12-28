import WallCheck
import InitialRun
import SixteenWall
set_option autoImplicit false
set_option maxHeartbeats 4800000
noncomputable section
namespace Q5Bounds.FiniteTable.JWindow
open LowProducts A17
variable {F : BinaryFamily} {m a b i k : Nat}
local notation "f" => act F m
set_option quotPrecheck false
local infixl:70 " ⋆ " => (F m).mul

theorem wCell  (F : BinaryFamily) {x : Nat} (hx : 0 < x)
    (lt : x < 65536) (b : Nat) : (F 16).mul x b = lowerCell x b := by
  unfold lowerCell
  rw [← A17.correct (F 17) A17.verified x hx (by unfold A17.N;omega) b]
  exact ((F 17).projection (F 16) (Nat.pow_dvd_pow 2 (by decide : 16 ≤ 17)) x b).symm


def WCase (k b : Nat) : Prop :=
  (k = 2 ∧ b = 2) ∨
  (k = 4 ∧ (b = 3 ∨ b = 4 ∨ b = 5 ∨ b = 6 ∨ b = 7 ∨ b = 12)) ∨
  (k = 8 ∧ b = 240)

theorem wallAddCell (ok : WCase k b) (small : 2^k * i < 65536) :
    (F 16).mul (2^k * i) b = 2^k * i + b := by
  by_cases hz : i = 0
  · rw [hz,Nat.mul_zero,Nat.zero_add,(F 16).zero_mul]
    apply Nat.mod_eq_of_lt
    unfold WCase at ok
    omega
  have ub : i < 16384 := by
    rcases ok with ⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩ <;> omega
  have pos := Nat.mul_pos (Nat.two_pow_pos k) (Nat.pos_of_ne_zero hz)
  rw [wCell F pos small]
  have e : wallCheck i = true := wallChecked i (Nat.pos_of_ne_zero hz) ub
  rw [wallCheck,strict_eq,Bool.and_eq_true,Bool.and_eq_true] at e
  obtain ⟨⟨h2,h4⟩,h8⟩ := e
  rcases ok with ⟨rfl,rfl⟩|⟨rfl,or⟩|⟨rfl,rfl⟩
  · exact Nat.eq_of_beq_eq_true h2
  · have l : i < 4096 := by omega
    have r : Nat.blt i 4096 = true := by simpa using l
    rw [r,cond_true,strict_eq] at h4
    simp only [Bool.and_eq_true] at h4
    obtain ⟨⟨⟨⟨⟨a,b⟩,c⟩,d⟩,e⟩,z⟩ := h4
    rcases or with rfl|rfl|rfl|rfl|rfl|rfl <;> apply Nat.eq_of_beq_eq_true <;> assumption
  · have l : i < 256 := by omega
    have r : Nat.blt i 256 = true := by simpa using l
    rw [r,cond_true,strict_eq] at h8
    exact Nat.eq_of_beq_eq_true h8

theorem wallDecompose (hm : 16 ≤ m) (ok : WCase k b)
    (ha : a % 2^k = b) : ∃ D, k ≤ signature m D ∧ congruent m 16 a ((F m).mul D b) := by
  let x := a % 65536
  let D := 2^k * (x / 2^k)
  have lt : x < 65536 := Nat.mod_lt a (by decide)
  have k16 : k ≤ 16 := by unfold WCase at ok; omega
  have eq : x % 2^k = b := (Nat.mod_mod_of_dvd a (Nat.pow_dvd_pow 2 k16)).trans ha
  have add : D + b = x := by
    have u := Nat.mod_add_div x (2^k)
    rw [eq,Nat.add_comm] at u
    exact u
  have low : D < 65536 := by omega
  refine ⟨D,(le_signature m D k (k16.trans hm)).2 (Nat.mul_mod_right ..),?_⟩
  unfold congruent
  rw [Nat.min_eq_left hm,(F m).projection (F 16) (Nat.pow_dvd_pow 2 hm)]
  exact (wallAddCell ok low).trans add |>.symm

end Q5Bounds.FiniteTable.JWindow
