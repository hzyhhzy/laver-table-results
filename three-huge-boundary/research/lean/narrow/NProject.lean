import NShift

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

theorem readCut {a i c : Nat} (cm : c ≤ m) (h : f a i < c) :
    act F c a i = f a i := by
  have a' := (le_act_iff F c a i (f a i) h.le).2
    ((le_act_iff F m a i (f a i) (h.le.trans cm)).1 le_rfl)
  have neg : ¬ f a i + 1 ≤ act F c a i := fun k =>
    Nat.not_succ_le_self _ ((le_act_iff F m a i (f a i+1) (h.trans_le cm)).2
      ((le_act_iff F c a i (f a i+1) h).1 k))
  omega

theorem liveFive {c : Nat} (cm : c ≤ m) (h : f 1 4 < c) :
    PeriodAtLeast32 (F c) := by
  apply (periodAtLeast32_iff F c).2
  intro e
  apply Nat.not_le_of_lt h
  exact (le_act_iff F m 1 4 c cm).2 e

theorem cutFour {c R : Nat} (hm : PeriodAtLeast32 (F m)) (cm : c ≤ m)
    (r1 : f R 1 = 3) (r2 : f R 2 = 8) (gap : f 1 (f R 3) ≤ f R 4)
    (live : f R (f 9 4) < c) : Narrow F c := by
  have l := liftRows hm
  have a := (le_act F m R _ (act_le ..)).trans_lt live
  have r4c := (act_mono F m R (le_act F m 9 4 (by have := l.large;omega))).trans_lt live
  have r3c := (act_mono F m R (show 3 ≤ 4 by decide)).trans_lt r4c
  have j4 := (act_mono F m 1 (show 4 ≤ f R 3 by
    have := act_mono F m R (show 2 ≤ 3 by decide);omega)).trans_lt (gap.trans_lt r4c)
  intro n s hn lo hi
  refine narrowFour (R:=R) (liveFive cm j4) ?_ ?_ ?_ ?_ hn lo hi
  · exact (readCut cm ((act_mono F m R (show 1 ≤ 3 by decide)).trans_lt r3c)).trans r1
  · exact (readCut cm ((act_mono F m R (show 2 ≤ 3 by decide)).trans_lt r3c)).trans r2
  · rw [readCut cm r3c,readCut cm (gap.trans_lt r4c),readCut cm r4c];exact gap
  · rw [readCut cm a,readCut cm live];exact live

theorem cutLater {c R : Nat} (hm : PeriodAtLeast32 (F m)) (cm : c ≤ m)
    (r1 : f R 1 = 3) (r2 : f R 2 = 8) (gap : f 1 (f R 3) ≤ f R (f 7 2))
    (live : f R (f 9 5) < c) : Narrow F c := by
  have l := liftRows hm
  have big := l.lower
  have a := (le_act F m R _ (act_le ..)).trans_lt live
  have mu : f 7 2 ≤ f 9 5 :=
    (aux9 hm).2.2.ge.trans (act_mono F m 9 (by decide))
  have rμc := (act_mono F m R mu).trans_lt live
  have r3c := (act_mono F m R (show 3 ≤ f 7 2 by omega)).trans_lt rμc
  have j4 := (act_mono F m 1 (show 4 ≤ f R 3 by
    have := act_mono F m R (show 2 ≤ 3 by decide);omega)).trans_lt (gap.trans_lt rμc)
  intro n s hn lo hi
  refine narrowLater (R:=R) (liveFive cm j4) ?_ ?_ ?_ ?_ hn lo hi
  · exact (readCut cm ((act_mono F m R (show 1 ≤ 3 by decide)).trans_lt r3c)).trans r1
  · exact (readCut cm ((act_mono F m R (show 2 ≤ 3 by decide)).trans_lt r3c)).trans r2
  · rw [readCut cm r3c,readCut cm (gap.trans_lt rμc),readCut cm (mu.trans_lt a),readCut cm rμc];exact gap
  · rw [readCut cm a,readCut cm live];exact live

/-- The bound is at the strictly smaller table of order j(15), not at m. -/
theorem cutShift {S : Nat} (hm : PeriodAtLeast32 (F m))
    (top : f 1 15 < m)
    (s1 : f S 1 = 3) (s2 : f S 2 = 8) (s3 : f S 3 ≤ 12)
    (paid : f 1 4 ≤ f S (f 7 2)) (small : f S (f 9 5) < f 1 7) :
    Narrow F (f 1 15) := by
  obtain ⟨R,r1,r2,gap,fit⟩ := narrowShift hm top s1 s2 s3 paid small
  intro n s hn lo hi
  exact cutLater hm top.le r1 r2 gap fit hn lo hi

#print axioms cutFour
#print axioms cutShift

end Q5Bounds.Q5.Lower.Third
