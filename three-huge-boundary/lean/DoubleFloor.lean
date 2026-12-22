import BlockClass
import Mathlib.Order.Basic
set_option autoImplicit false
set_option maxHeartbeats 3400000
namespace Q5Bounds.FiniteTable.JWindow
open LowProducts A17
variable {F : BinaryFamily} {m a b i k : Nat}
local notation "f" => act F m
local notation "j" => act F m 1
set_option quotPrecheck false
local infixl:70 " ⋆ " => (F m).mul

open private readLive from BlockClass

theorem high14 (hm : 16 ≤ m) (s : signature m a = 13) : 16 ≤ f a 14 := by
  have e : a % 8192 = 0 := (le_signature m a 13 (by omega)).mp s.ge
  have p : a % 16384 ≠ 0 := fun h =>
    (show ¬ 14 ≤ signature m a by omega) ((le_signature m a 14 (by omega)).mpr h)
  have t : a % 65536 = 8192 ∨ a % 65536 = 24576 ∨
      a % 65536 = 40960 ∨ a % 65536 = 57344 := by omega
  apply le_of_not_gt
  intro l
  have r := readLive hm (by omega) l
  rcases t with t|t|t|t <;> rw [t] at r <;> revert r <;> decide +kernel

theorem double_floor (hm : 16 ≤ m) (s : 13 ≤ signature m a) :
    16 ≤ f a (f a (signature m a)) := by
  rcases eq_or_lt_of_le s with e|e
  · have t := act_gt_input F m a 13 e.ge (by omega)
    rw [← e]
    exact (high14 (F:=F) hm e.symm).trans (act_mono _ _ _ t)
  by_cases b : f a (f a (signature m a)) < 16
  · have z := (le_act F m a _ (act_le ..)).trans_lt b
    have l := (le_act F m a _ (signature_le m a)).trans_lt z
    have t := act_gt_input F m a _ le_rfl (l.trans_le hm)
    have g := act_gt_input F m a _ t.le (z.trans_le hm)
    omega
  exact le_of_not_gt b

theorem late (hm : 16 ≤ m) (h : 13 ≤ signature m b) :
    f a 16 ≤ f (a ⋆ b) (f (a ⋆ b) (signature m (a ⋆ b))) := by
  rw [signature_mul, act_application, act_application]
  exact act_mono _ _ _ (double_floor hm h)
#print axioms late
end Q5Bounds.FiniteTable.JWindow
