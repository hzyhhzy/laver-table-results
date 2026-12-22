import ThirdEntrance
import Q5Bounds.Q5.Index
import Two.Tower
import Two.Theory

/-! Convert the endpoint to one closed word, with no side condition. -/
set_option autoImplicit false
noncomputable section
namespace Q5Bounds.Q5
open FiniteTable Lower

def word (m : Nat) : Nat :=
  let T := tables m
  T.mul 7 (T.mul 7 (T.mul 7 (T.mul 8 64)))

theorem word_read (m : Nat) : signature m (word m) = Third.cut tables m := by
  unfold word
  dsimp only
  rw [signature_mul, signature_mul, signature_mul]
  rfl

theorem word_test (d m : Nat) (h : d ≤ m) :
    d ≤ Third.cut tables m ↔ word d = 0 := by
  rw [← word_read, le_signature _ _ _ h]
  have p := (tables m).projection (tables d) (Nat.pow_dvd_pow 2 h)
  have step (x y z : Nat) :
      (tables d).mul x ((tables m).mul y z) = (tables d).mul x ((tables d).mul y z) := by
    rw [← (tables d).mul_mod_right x ((tables m).mul y z),p]
  unfold word
  dsimp only
  rw [p,step,step,step]

theorem word_live {d : Nat} (w : word d ≠ 0) :
    Third.cut tables (d+9) < d :=
  Nat.lt_of_not_le (fun k => w ((word_test d (d+9) (by omega)).mp k))

/-- The order threshold for the closed word. -/
def wordIndex (h : ∃ d, word d ≠ 0) : Nat := by
  classical
  exact Nat.find h

theorem wordIndex_spec (h : ∃ d, word d ≠ 0) :
    word (wordIndex h) ≠ 0 ∧ ∀ k < wordIndex h, word k = 0 := by
  classical
  exact ⟨Nat.find_spec h,fun _ k => Classical.byContradiction (Nat.find_min h k)⟩

theorem wordIndex_eq (e : ∃ d, word d ≠ 0) {m : Nat} (h : Third.cut tables m < m) :
    wordIndex e = Third.cut tables m + 1 := by
  have hit : word (Third.cut tables m+1) ≠ 0 :=
    fun a => (Nat.not_succ_le_self _) ((word_test _ m h).mpr a)
  apply Nat.le_antisymm
  · exact le_of_not_gt (fun t => hit ((wordIndex_spec e).2 _ t))
  · by_contra t
    have a : wordIndex e ≤ Third.cut tables m := by omega
    exact (wordIndex_spec e).1 ((word_test _ m (a.trans h.le)).mp a)

theorem tower_lt_fast : Two.tower 10 1 < Hierarchy.fastEpsilon 120 := by
  have bigger (n : Nat) : Two.tower n 1 < Two.tower (n+1) 1 := by
    rw [Two.tower]
    exact Nat.lt_two_pow_self
  have h (n : Nat) (hn : 10 ≤ n) : Two.tower 11 1 ≤ Hierarchy.fastEpsilon n := by
    rw [← Hierarchy.level_eq]
    have mono : Monotone (fun i => Hierarchy.level i n) :=
      monotone_nat_of_le_succ (fun i => Two.level_le_next i n)
    exact (Two.tower_le_level hn).trans (mono (by omega : 1 ≤ n))
  exact (bigger 10).trans_le (h _ (by decide))

#print axioms word_live
#print axioms wordIndex_eq
#print axioms tower_lt_fast
end Q5Bounds.Q5
end
