import LowStart

noncomputable section
open Cardinal Set
open scoped Classical
set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace ThreeHuge.Tree
universe u
variable {O : Type u} [LinearOrder O] [OrderTop O] [OrderBot O] [WellFoundedLT O]
variable {a b : Tree O} {x z t : O}

open Q5Bounds.FiniteTable
namespace LowChart
variable (C : LowChart O)
local notation "J" => Q5Bounds.FiniteTable.act Q5Bounds.tables C.m
local notation "δ" => C.pt
local notation "F" => C.row

set_option maxHeartbeats 2400000

theorem low17 {i k y : Nat} (hi : 0 < i) (li : i < A17.N)
    (l : signature 17 (A17.entry i (2^k)) = y) (h : y < 17) : J i k = y := by
  have e : (Q5Bounds.tables 17).mul i (2^k) = A17.entry i (2^k) :=
    A17.correct _ A17.verified i hi li _
  have q : signature 17 ((Q5Bounds.tables C.m).mul i (2^k)) = y := by
    apply Eq.trans _ l
    apply signature_mod_eq
    rw [(Q5Bounds.tables C.m).projection (Q5Bounds.tables 17) (Nat.pow_dvd_pow 2 C.h17.le),← e,
      Nat.mod_eq_of_lt ((Q5Bounds.tables 17).mul_lt _ _)]
  exact (signature_lift C.h17.le (q.trans_lt h)).trans q

theorem low_product {i j k r : Nat} (hi : 0 < i) (li : i < A17.N)
    (l : A17.entry i j % 2^r = k % 2^r) (h : r ≤ 17) :
    cut (δ r) ((F i).op (F j)) = cut (δ r) (F k) := by
  rw [C.mul]
  apply C.cut_same (h.trans C.h17.le)
  have e : (Q5Bounds.tables 17).mul i j = A17.entry i j := A17.correct _ A17.verified i hi li j
  exact (residue_agree_lower (a:=(Q5Bounds.tables C.m).mul i j) (b:=A17.entry i j)
    (r:=17) (by rw [(Q5Bounds.tables C.m).projection (Q5Bounds.tables 17)
      (Nat.pow_dvd_pow 2 C.h17.le),←e,Nat.mod_eq_of_lt ((Q5Bounds.tables 17).mul_lt _ _)]) h).trans l

theorem c1 : (F 1).crit = δ 0 := by
  rw [C.at_signature,signature_from_nine C.m 1 0 C.h9 (by decide) (by decide)]
theorem c2 : (F 2).crit = δ 1 := by
  rw [C.at_signature,signature_from_nine C.m 2 1 C.h9 (by decide) (by decide)]
theorem c3 : (F 3).crit = δ 0 := by
  rw [C.at_signature,signature_from_nine C.m 3 0 C.h9 (by decide) (by decide)]
theorem c4 : (F 4).crit = δ 2 := by
  rw [C.at_signature,signature_from_nine C.m 4 2 C.h9 (by decide) (by decide)]
theorem c5 : (F 5).crit = δ 0 := by
  rw [C.at_signature,signature_from_nine C.m 5 0 C.h9 (by decide) (by decide)]
theorem c6 : (F 6).crit = δ 1 := by
  rw [C.at_signature,signature_from_nine C.m 6 1 C.h9 (by decide) (by decide)]
theorem c7 : (F 7).crit = δ 0 := by
  rw [C.at_signature,signature_from_nine C.m 7 0 C.h9 (by decide) (by decide)]
theorem c8 : (F 8).crit = δ 3 := by
  rw [C.at_signature,signature_from_nine C.m 8 3 C.h9 (by decide) (by decide)]
theorem c9 : (F 9).crit = δ 0 := by
  rw [C.at_signature,signature_from_nine C.m 9 0 C.h9 (by decide) (by decide)]
theorem c10 : (F 10).crit = δ 1 := by
  rw [C.at_signature,signature_from_nine C.m 10 1 C.h9 (by decide) (by decide)]
theorem c11 : (F 11).crit = δ 0 := by
  rw [C.at_signature,signature_from_nine C.m 11 0 C.h9 (by decide) (by decide)]
theorem c12 : (F 12).crit = δ 2 := by
  rw [C.at_signature,signature_from_nine C.m 12 2 C.h9 (by decide) (by decide)]
theorem c13 : (F 13).crit = δ 0 := by
  rw [C.at_signature,signature_from_nine C.m 13 0 C.h9 (by decide) (by decide)]
theorem c14 : (F 14).crit = δ 1 := by
  rw [C.at_signature,signature_from_nine C.m 14 1 C.h9 (by decide) (by decide)]

theorem v1_0 : (F 1).act (δ 0) = δ 1 := by
  rw [C.read,C.low17 (i:=1) (k:=0) (y:=1) (by decide) (by decide) (by decide +kernel) (by decide)]
theorem v1_1 : (F 1).act (δ 1) = δ 2 := by
  rw [C.read,C.low17 (i:=1) (k:=1) (y:=2) (by decide) (by decide) (by decide +kernel) (by decide)]
theorem v1_2 : (F 1).act (δ 2) = δ 4 := by
  rw [C.read,C.low17 (i:=1) (k:=2) (y:=4) (by decide) (by decide) (by decide +kernel) (by decide)]
theorem v1_3 : (F 1).act (δ 3) = δ 8 := by
  rw [C.read,C.low17 (i:=1) (k:=3) (y:=8) (by decide) (by decide) (by decide +kernel) (by decide)]
theorem v2_1 : (F 2).act (δ 1) = δ 2 := by
  rw [C.read,C.low17 (i:=2) (k:=1) (y:=2) (by decide) (by decide) (by decide +kernel) (by decide)]
theorem v2_2 : (F 2).act (δ 2) = δ 4 := by
  rw [C.read,C.low17 (i:=2) (k:=2) (y:=4) (by decide) (by decide) (by decide +kernel) (by decide)]
theorem v2_3 : (F 2).act (δ 3) = δ 6 := by
  rw [C.read,C.low17 (i:=2) (k:=3) (y:=6) (by decide) (by decide) (by decide +kernel) (by decide)]
theorem v3_1 : (F 3).act (δ 1) = δ 3 := by
  rw [C.read,C.low17 (i:=3) (k:=1) (y:=3) (by decide) (by decide) (by decide +kernel) (by decide)]
theorem v3_2 : (F 3).act (δ 2) = δ 4 := by
  rw [C.read,C.low17 (i:=3) (k:=2) (y:=4) (by decide) (by decide) (by decide +kernel) (by decide)]
theorem v3_3 : (F 3).act (δ 3) = δ 5 := by
  rw [C.read,C.low17 (i:=3) (k:=3) (y:=5) (by decide) (by decide) (by decide +kernel) (by decide)]
theorem v4_2 : (F 4).act (δ 2) = δ 3 := by
  rw [C.read,C.low17 (i:=4) (k:=2) (y:=3) (by decide) (by decide) (by decide +kernel) (by decide)]
theorem v4_3 : (F 4).act (δ 3) = δ 4 := by
  rw [C.read,C.low17 (i:=4) (k:=3) (y:=4) (by decide) (by decide) (by decide +kernel) (by decide)]
theorem v5_1 : (F 5).act (δ 1) = δ 3 := by
  rw [C.read,C.low17 (i:=5) (k:=1) (y:=3) (by decide) (by decide) (by decide +kernel) (by decide)]
theorem v6_1 : (F 6).act (δ 1) = δ 3 := by
  rw [C.read,C.low17 (i:=6) (k:=1) (y:=3) (by decide) (by decide) (by decide +kernel) (by decide)]
theorem v7_0 : (F 7).act (δ 0) = δ 3 := by
  rw [C.read,C.low17 (i:=7) (k:=0) (y:=3) (by decide) (by decide) (by decide +kernel) (by decide)]
theorem v7_1 : (F 7).act (δ 1) = δ 4 := by
  rw [C.read,C.low17 (i:=7) (k:=1) (y:=4) (by decide) (by decide) (by decide +kernel) (by decide)]
theorem v8_2 : (F 8).act (δ 2) = δ 2 := by
  rw [C.read,C.low17 (i:=8) (k:=2) (y:=2) (by decide) (by decide) (by decide +kernel) (by decide)]
theorem v8_3 : (F 8).act (δ 3) = δ 4 := by
  rw [C.read,C.low17 (i:=8) (k:=3) (y:=4) (by decide) (by decide) (by decide +kernel) (by decide)]
theorem v9_1 : (F 9).act (δ 1) = δ 2 := by
  rw [C.read,C.low17 (i:=9) (k:=1) (y:=2) (by decide) (by decide) (by decide +kernel) (by decide)]
theorem v10_1 : (F 10).act (δ 1) = δ 2 := by
  rw [C.read,C.low17 (i:=10) (k:=1) (y:=2) (by decide) (by decide) (by decide +kernel) (by decide)]
theorem v11_1 : (F 11).act (δ 1) = δ 4 := by
  rw [C.read,C.low17 (i:=11) (k:=1) (y:=4) (by decide) (by decide) (by decide +kernel) (by decide)]
theorem v12_2 : (F 12).act (δ 2) = δ 4 := by
  rw [C.read,C.low17 (i:=12) (k:=2) (y:=4) (by decide) (by decide) (by decide +kernel) (by decide)]
theorem v13_1 : (F 13).act (δ 1) = δ 4 := by
  rw [C.read,C.low17 (i:=13) (k:=1) (y:=4) (by decide) (by decide) (by decide +kernel) (by decide)]
theorem v13_2 : (F 13).act (δ 2) = δ 16 := by
  rw [C.read,C.low17 (i:=13) (k:=2) (y:=16) (by decide) (by decide) (by decide +kernel) (by decide)]
theorem v14_2 : (F 14).act (δ 2) = δ 8 := by
  rw [C.read,C.low17 (i:=14) (k:=2) (y:=8) (by decide) (by decide) (by decide +kernel) (by decide)]
theorem v14_4 : (F 14).act (δ 4) = δ 16 := by
  rw [C.read,C.low17 (i:=14) (k:=4) (y:=16) (by decide) (by decide) (by decide +kernel) (by decide)]
theorem v255_7 : (F 255).act (δ 7) = δ 15 := by
  rw [C.read,C.low17 (i:=255) (k:=7) (y:=15) (by decide) (by decide) (by decide +kernel) (by decide)]

theorem p1_2 : cut (δ 16) ((F 1).op (F 2)) = cut (δ 16) (F 12) :=
  C.low_product (by decide) (by decide) (by decide +kernel) (by decide)
theorem p1_3 : cut (δ 16) ((F 1).op (F 3)) = cut (δ 16) (F 14) :=
  C.low_product (by decide) (by decide) (by decide +kernel) (by decide)
theorem p14_3 : cut (δ 16) ((F 14).op (F 3)) = cut (δ 16) (F 255) :=
  C.low_product (by decide) (by decide) (by decide +kernel) (by decide)
theorem p2_7 : cut (δ 17) ((F 2).op (F 7)) = cut (δ 17) (F 130879) :=
  C.low_product (by decide) (by decide) (by decide +kernel) (by decide)
theorem p2_3 : cut (δ 17) ((F 2).op (F 3)) = cut (δ 17) (F 130831) :=
  C.low_product (by decide) (by decide) (by decide +kernel) (by decide)

theorem v130879_1 : (F 130879).act (δ 1) = δ 7 := by
  rw [C.read,C.low17 (i:=130879) (k:=1) (y:=7) (by decide) (by decide) (by decide +kernel) (by decide)]
theorem v130831_3 : (F 130831).act (δ 3) = δ 7 := by
  rw [C.read,C.low17 (i:=130831) (k:=3) (y:=7) (by decide) (by decide) (by decide +kernel) (by decide)]
end LowChart

end ThreeHuge.Tree
