import HingeGap
import HingeRows
import Two.Diagram
set_option maxHeartbeats 3400000

noncomputable section
open Cardinal Set
open scoped Classical
set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace ThreeHuge.Tree
universe u
variable {O : Type u} [LinearOrder O] [OrderTop O] [OrderBot O] [WellFoundedLT O]

open Q5Bounds.FiniteTable
namespace Chart
variable (C : Chart O)
local notation "J" => Q5Bounds.FiniteTable.act Q5Bounds.tables C.m
local notation "δ" => C.pt
local notation "F" => C.row

set_option quotPrecheck false

local notation "j" => (F 1).act
local notation "B" => (F 2).act
local notation "R" => (F 3).act
local notation "U" => (F 4).act
local notation "V" => (F 5).act
local notation "P" => (F 6).act
local notation "Y" => (F 7).act
local notation "A" => δ C.mu
local notation "L" => δ C.K


open Q5Bounds.FiniteTable.JWindow
local infixl:70 " ⋆ " => (Q5Bounds.tables C.m).mul


open Q5Bounds.Q5.Lower.Two
open private Q5Bounds.Q5.Lower.Two.residue from Two.Diagram

variable {k i n : Nat}


def mark (i : Nat) := bar (F (2^i-1)) (δ 1)

theorem init0 (hi : i < C.m) : J (2^i-1) 0 = i := by
  change signature C.m ((2^i-1) ⋆ 1) = i
  rw [(Q5Bounds.tables C.m).mul_one,Nat.sub_add_cancel (Nat.two_pow_pos i),
    Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide : 1 < 2) hi), signature_pow _ _ hi.le]

theorem init1 (hi : i < C.m) : J (2^i-1) 1 = i+1 :=
  boundary hi (aux17 C.h17.le (by decide) (by decide) (by decide +kernel) (by decide))

theorem mark_read (hi : i+1 < C.m) (ha : J n 0 = i) :
    bar (F n) (δ 1) = C.mark i := by
  have u := Q5Bounds.Q5.Lower.Two.residue (Nat.lt_of_succ_lt hi) ha
  unfold congruent at u
  rw [Nat.min_eq_left hi.le] at u
  apply bar_eq
  intro z hz
  apply dom_comp (C.good _) (C.good _) (C.cut_same hi.le u)
  have e1 : (F (2^i-1)).act (δ 1) = δ (i+1) := by
    rw [C.read,C.init1 (Nat.lt_of_succ_lt hi)]
  exact ((C.good _).strict hz (e1.trans_lt (C.live hi))).trans_eq e1

theorem mark_low (hi : i+1 < C.m) : δ i < C.mark i := by
  have h := Nat.lt_of_succ_lt hi
  have e1 : (F (2^i-1)).act (δ 1) = δ (i+1) := by rw [C.read,C.init1 h]
  have e0 : (F (2^i-1)).act (δ 0) = δ i := by rw [C.read,C.init0 h]
  exact e0.symm.trans_lt ((C.good _).lt_bar C.ord1 (C.cmp (by decide) (by decide))
    (e1.trans_lt (C.live hi)))

theorem mark_high (p : 0 < i) (hi : i+2 < C.m) : C.mark i < δ (i+1) := by
  have h := Nat.lt_of_succ_lt hi
  have e1 : (F (2^i-1)).act (δ 1) = δ (i+1) := by rw [C.read,C.init1 (by omega : i < C.m)]
  have mv : J (2^(i+1)) (i+1) = i+2 := by
    have d := (LaverWA0.MoveExactCutoffAction.exactHit Q5Bounds.tables (Nat.lt_succ_self (i+1)) hi.le).2
    have e : 2^(i+2)-2^(i+1)=2^(i+1) := by rw [Nat.pow_succ];omega
    rwa [e] at d
  have live : (F (2^(i+1))).act (δ (i+1)) < ⊤ := by rw [C.read,mv]; exact C.live hi
  exact (C.rich _).break_at (C.good _) (C.good _) live e1
    (C.strict (by omega) h.le)

theorem bar_at_one (sig : 1 ≤ signature C.m n) : bar (F n) (δ 1) = δ 1 := by
  have l : δ 1 ≤ (F n).crit := by rw [C.at_signature]; exact C.inc sig (signature_le ..)
  refine le_antisymm (bar_le ?_) (le_of_not_gt ?_)
  · intro x h
    exact ((C.good n).fix_below (h.trans_le l)).trans_le h.le
  · intro h
    obtain ⟨z,t,u⟩ := C.ord1 _ h
    exact t.not_ge (((C.good n).rise z).trans ((bar_sup (F n) (δ 1)).bound _ u))

theorem mark_shift_high (pa : 1 ≤ signature C.m n) (p : 0 < i)
    (hi : J n i + 1 < C.m) : bar (F n) (C.mark i) = C.mark (J n i) := by
  have il : i+1 < C.m := by
    by_contra l
    have t := act_mono Q5Bounds.tables C.m n (by omega : C.m - 1 ≤ i)
    have r := le_act Q5Bounds.tables C.m n _ (Nat.sub_le C.m 1)
    omega
  have cap1 := (C.read n 1).trans_lt (C.live ((act_mono Q5Bounds.tables C.m n p).trans_lt
     (Nat.lt_of_succ_lt hi)))
  have cap2 := (C.read (2^i-1) 1).trans_lt (C.live (C.init1 (Nat.lt_of_succ_lt il) ▸ il))
  have t := (C.good n).bars (C.good _) C.ord1 cap1 cap2
  rw [C.bar_at_one pa,C.mul] at t
  apply t.symm.trans
  apply C.mark_read hi
  have q := act_application Q5Bounds.tables C.m n (2^i-1) 0
  rwa [fixes_below_signature _ _ n 0 pa,C.init0 (Nat.lt_of_succ_lt il)] at q


theorem mark_shift (p : 0 < i) (hi : J n i + 1 < C.m) :
    bar (F n) (C.mark i) = C.mark (J n i) := by
  by_cases h : 1 ≤ signature C.m n
  · exact C.mark_shift_high h p hi
  have hs : signature C.m n = 0 := by omega
  have hh := (act_mono Q5Bounds.tables C.m n p).trans_lt (Nat.lt_of_succ_lt hi)
  have il : i+1 < C.m := by
    by_contra l
    have t := act_mono Q5Bounds.tables C.m n (by omega : C.m - 1 ≤ i)
    have r := le_act Q5Bounds.tables C.m n _ (Nat.sub_le C.m 1)
    omega
  have hl : 0 < J n 0 := by
    have z := signature_lt_act Q5Bounds.tables C.m n (hs.trans_lt (C.earlier (by decide)))
    rwa [hs] at z
  have a0 := (act_mono Q5Bounds.tables C.m n (Nat.zero_le i)).trans_lt (Nat.lt_of_succ_lt hi)
  have hx : 1 ≤ signature C.m (n ⋆ (2^i-1)) := by
    rw [signature_mul]
    exact hl.trans_le (act_mono _ _ _ (Nat.zero_le _))
  have app := act_application Q5Bounds.tables C.m n (2^i-1) 0
  rw [C.init0 (Nat.lt_of_succ_lt il)] at app
  have cap2 := (C.read (2^i-1) 1).trans_lt (C.live (C.init1 (Nat.lt_of_succ_lt il) ▸ il))
  have t := (C.good n).bars (C.good _) C.ord1 ((C.read n 1).trans_lt (C.live hh)) cap2
  have low : J n 0 + 1 < C.m := (Nat.succ_le_succ (act_mono _ _ _ (Nat.zero_le i))).trans_lt hi
  rw [C.mul,C.mark_read low rfl] at t
  refine t.symm.trans ?_
  have l := C.mark_shift_high hx hl (by rwa [app])
  rwa [app] at l

theorem mark_nat (hi : J n i + 1 < C.m) (ht : J n (i+1) < C.m) (hn : 2 ≤ signature C.m n) :
    (F n).act (C.mark i) = C.mark (J n i) := by
  have fix : J n 1 = 1 := fixes_below_signature _ _ _ _ hn
  have f1 := (C.read n 1).trans (congrArg C.pt fix)
  have fp : J (n ⋆ (2^i-1)) 0 = J n i := by
    have lo : i < C.m := by
      by_contra! h
      have q := (le_act Q5Bounds.tables C.m n C.m le_rfl).trans (act_mono _ _ _ h)
      omega
    have e := act_application Q5Bounds.tables C.m n (2^i-1) 0
    rwa [fixes_below_signature _ _ n 0 (show 0 < signature C.m n by omega),C.init0 lo] at e
  have il : i+1 < C.m := by
    by_contra l
    have t := act_mono Q5Bounds.tables C.m n (by omega : C.m - 1 ≤ i)
    have r := le_act Q5Bounds.tables C.m n _ (Nat.sub_le C.m 1)
    omega
  have low : (F n).act (C.mark i) < ⊤ := by
    have id := (C.read (2^i-1) 1).trans (congrArg C.pt (C.init1 (Nat.lt_of_succ_lt il)))
    have up : C.mark i ≤ δ (i+1) := ((C.good _).bar_le_act _).trans_eq id
    exact ((C.good n).mon up).trans_lt ((C.read _ _).trans_lt (C.live ht))
  have l := (C.rich _).lub (C.good _) (C.good (2^i-1))
    (f1.trans_lt (C.below _ (by decide))) low
  rw [f1,C.mul,C.mark_read hi fp] at l
  exact l.symm

#print axioms mark_shift
#print axioms mark_nat

end Chart
end ThreeHuge.Tree
