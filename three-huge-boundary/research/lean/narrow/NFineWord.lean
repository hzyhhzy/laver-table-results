import NFinePay
import Rich.Locate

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

theorem fineGate (h : 9 ≤ m) : f 1 4 ≤ fine F m := by
  have a := act_from_low F m 1 0 2 1 h (v1_1 (F 9)) (by decide) (by decide)
  have b := act_from_low F m 1 1 12 2 h (v1_2 (F 9)) (by decide) (by decide)
  have c := act_from_low F m 1 2 240 4 h (v1_4 (F 9)) (by decide) (by decide)
  have d := act_from_low F m 6 1 504 3 h (v6_2 (F 9)) (by decide) (by decide)
  have e := act_from_low F m 7 1 496 4 h (v7_2 (F 9)) (by decide) (by decide)
  have l := act_from_low F m 14 1 240 4 h (v14_2 (F 9)) (by decide) (by decide)
  have g := act_from_low F m 8 3 496 4 h (v8_8 (F 9)) (by decide) (by decide)
  have z (x : Nat) : f 7 (f 6 x) = f 6 (f 1 x) := Two.Small.step F m 6 x h (by decide)
  have mid : triple F m 3 = f 6 (f 1 4) := by
    unfold triple
    rw [←c,←b,←z,←z,←z,d]
  have base : f (fineRow F m) 3 = triple F m 4 := by
    have t : f (7 ⋆ 14) 4 = f 7 4 := application_at F m 7 14 e l
    unfold fineRow triple
    simp only [act_composition,g,t]
  have u : 3 ≤ f 11 6 := (show 3 ≤ 6 by decide).trans (le_act F m 11 6 (by omega))
  exact (le_act F m 6 _ (act_le ..)).trans (mid.ge.trans ((triLE F m (by decide : 3 ≤ 4)).trans
    (base.ge.trans (act_mono F m (fineRow F m) u))))

def fineWord (m : Nat) : Nat :=
  let T := tables m
  T.mul 7 (T.mul 7 (T.mul (T.mul 7 14) (T.mul 8 (T.mul 11 64))))

theorem fineRead (m : Nat) : signature m (fineWord m) = fine tables m := by
  unfold fineWord fine fineRow
  dsimp only
  rw [signature_mul,signature_mul,signature_mul,signature_mul,
    act_composition,act_composition,act_composition]
  rfl

theorem fineTest (d m : Nat) (h : d ≤ m) : d ≤ fine tables m ↔ fineWord d = 0 := by
  rw [←fineRead,le_signature _ _ _ h]
  have p := (tables m).projection (tables d) (Nat.pow_dvd_pow 2 h)
  have step (x y z : Nat) :
      (tables d).mul x ((tables m).mul y z) = (tables d).mul x ((tables d).mul y z) := by
    rw [← (tables d).mul_mod_right x ((tables m).mul y z),p]
  have left (x y z : Nat) :
      (tables d).mul ((tables m).mul x y) z = (tables d).mul ((tables d).mul x y) z := by
    rw [← (tables d).mul_mod_left ((tables m).mul x y) z,p]
  unfold fineWord
  dsimp only
  rw [p,step,step,left,step,step]

theorem fineFirst {m : Nat} (h : fine tables m < m) :
    IsLeast {d | fineWord d ≠ 0} (fine tables m + 1) := by
  refine ⟨fun he => Nat.not_succ_le_self _ ((fineTest _ m h).mpr he), ?_⟩
  intro i hi
  exact Nat.lt_of_not_ge fun v => hi ((fineTest i m (v.trans h.le)).mp v)

theorem fineFunding {d : Nat} (hit : fineWord d ≠ 0) : Narrow tables d := by
  have t : fine tables (d+9) < d :=
    lt_of_not_ge fun h => hit ((fineTest _ _ (by omega : d ≤ d+9)).mp h)
  have g := (fineGate (by omega : 9 ≤ d+9)).trans_lt t
  have v : fine tables d < d :=
    lt_of_not_ge fun h => hit ((fineTest d d le_rfl).mp h)
  intro n s hn lo hi
  exact finePay (liveFive (by omega : d ≤ d+9) g) v hn lo hi

#print axioms fineFunding
#print axioms fineFirst

end Q5Bounds.Q5.Lower.Third
