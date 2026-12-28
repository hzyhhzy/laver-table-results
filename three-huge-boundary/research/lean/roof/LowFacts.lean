import LowCells
import Rich.Bars
import Two.LowBase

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

theorem next (i : Nat) (y : O) :
    (F (i+1)).act ((F i).act y) = (F i).act ((F 1).act y) := by
  rw [← C.plus]
  exact (C.good i).op_act (C.good _) y

theorem move (i : Nat) {x y : O} (l : x < y) (v : (F i).act y < ⊤) :
    (F i).act x < (F i).act y := (C.good i).strict l v

theorem before {x y : O} (i : Nat) (l : x < y) (v : (F i).act y < ⊤) :
    (F i).act x < ⊤ := (C.move i l v).trans v

theorem atLive {x y : O} (i : Nat) (l : x ≤ y) (v : (F i).act y < ⊤) :
    (F i).act x < ⊤ := ((C.good i).mon l).trans_lt v

theorem transfer (i j : Nat) {x : O} (live : (F i).act x < ⊤)
    (v : (F i).act (bar (F j) x) < ⊤) :
    bar ((F i).op (F j)) ((F i).act x) = (F i).act (bar (F j) x) :=
  (C.rich i).lub (C.good i) (C.good j) live v

theorem bt (i : Nat) {x : O} (live : (F i).act x < ⊤)
    (v : (F i).act (bar (F 1) x) < ⊤) :
    bar (F (i+1)) ((F i).act x) = (F i).act (bar (F 1) x) := by
  rw [← C.plus]; exact C.transfer _ _ live v

theorem dom_comp {a b : Tree O} {t x : O} (ha : Good a) (hb : Good b)
    (e : cut t a = cut t b) (l : b.act x < t) : a.act x = b.act x := by
  have h := (hb.rise _).trans_lt l
  have q : (cut t a).act x = b.act x := by rw [e,hb.eval_cut h (.inl l)]
  exact (ha.eval_cut h (.inr (q.trans_lt l))).symm.trans q

theorem v1_4 : (F 1).act (δ 4) = δ C.K := C.read _ _
theorem v7_2 : (F 7).act (δ 2) = δ C.mu := C.read _ _
theorem v2_4 : (F 2).act (δ 4) = δ C.K := by
  have r := C.next 1 (δ 2)
  rw [C.v1_2,C.v1_4] at r
  exact r
theorem v3_4 : (F 3).act (δ 4) = δ C.K := by
  have r := C.next 2 (δ 2)
  rw [C.v2_2,C.v1_2,C.v2_4] at r
  exact r
theorem v4_4 : (F 4).act (δ 4) = δ C.K := by
  have r := C.next 3 (δ 2)
  rw [C.v3_2,C.v1_2,C.v3_4] at r
  exact r
theorem v5_3 : (F 5).act (δ 3) = δ C.K := by
  have r := C.next 4 (δ 2)
  rw [C.v4_2,C.v1_2,C.v4_4] at r
  exact r

theorem v6_3 : (F 6).act (δ 3) = (F 5).act (δ 2) := by
  have r := C.next 5 (δ 1)
  rw [C.v5_1,C.v1_1] at r
  exact r

theorem v7_3 : (F 7).act (δ 3) = (F 6).act (δ 2) := by
  have r := C.next 6 (δ 1)
  rw [C.v6_1,C.v1_1] at r
  exact r

theorem v8_4 : (F 8).act (δ 4) = δ C.mu := by rw [C.read,C.data.p84];rfl
theorem v9_2 : (F 9).act (δ 2) = δ C.mu := by
  have r := C.next 8 (δ 2)
  rw [C.v8_2,C.v1_2,C.v8_4] at r
  exact r

theorem v10_2 : (F 10).act (δ 2) = δ C.mu := by
  have r := C.next 9 (δ 1)
  rw [C.v9_1,C.v1_1,C.v9_2] at r
  exact r

theorem v11_2 : (F 11).act (δ 2) = δ C.mu := by rw [C.read,C.data.k2];rfl
theorem v12_4 : (F 12).act (δ 4) = δ C.mu := by
  have r := C.next 11 (δ 1)
  rw [C.v11_1,C.v1_1,C.v11_2] at r
  exact r
theorem v13_4 : (F 13).act (δ 4) = δ C.mu := by
  have r := C.next 12 (δ 2)
  rw [C.v12_2,C.v1_2,C.v12_4] at r
  exact r

theorem muLive : δ C.mu < ⊤ := C.ptMu.trans C.ptK
theorem v52K : (F 5).act (δ 2) < δ C.K :=
  (C.move 5 (C.cmp (by decide) (by decide)) (C.v5_3.trans_lt C.ptK)).trans_eq C.v5_3
theorem v63K : (F 6).act (δ 3) < δ C.K := C.v6_3.trans_lt C.v52K
theorem v62_63 : (F 6).act (δ 2) < (F 6).act (δ 3) :=
  C.move 6 (C.cmp (by decide) (by decide)) (C.v63K.trans C.ptK)
theorem v73K : (F 7).act (δ 3) < δ C.K := C.v7_3.trans_lt (C.v62_63.trans C.v63K)
theorem mu62 : δ C.mu < (F 6).act (δ 2) := by
  rw [← C.v7_2,← C.v7_3]
  exact C.move 7 (C.cmp (by decide) (by decide)) (C.v73K.trans C.ptK)
theorem smallJ {i : Nat} (l : i ≤ 4) : (F 1).act (δ i) < ⊤ :=
  C.atLive 1 (C.inc l (C.earlier (by decide)).le) (C.v1_4.trans_lt C.ptK)

theorem double_cut :
    cut (δ C.mu) (((F 3).op (F 2)).op (F 3)) = cut (δ C.mu) (F 11) := by
  have d := Q5Bounds.Q5.Lower.Two.Small.getBase Q5Bounds.tables C.m C.h9
  have n2 := mul_next_small Q5Bounds.tables C.m 2 C.h9 (by decide)
  have n10 := mul_next_small Q5Bounds.tables C.m 10 C.h9 (by decide)
  have hv : J 10 2 = C.mu := by
    have e := next_small Q5Bounds.tables C.m 10 1 C.h9 (by decide)
    rw [C.low17 (y:=2) (i:=10) (k:=1) (by decide) (by decide) (by decide +kernel) (by decide),
      C.chain.2.1,d.k2] at e
    exact e.symm
  have q := flatten_step Q5Bounds.tables C.m (c := 1) d.ten
    (by rw [signature_from_nine C.m 8 3 C.h9 (by decide) (by decide)]
        exact hv.symm.trans_le (act_mono Q5Bounds.tables C.m 10 (by decide : 2 ≤ 3)))
  rw [n10,n2] at q
  have r := congruent_trans q
    (congruent_mul Q5Bounds.tables C.m d.eight (congruent_refl _ _ 3))
  rw [C.mul,C.mul]
  have l := act_le Q5Bounds.tables C.m 7 2
  apply C.cut_same l
  unfold congruent at r
  rw [Nat.min_eq_left l] at r
  exact r.symm
end LowChart

end ThreeHuge.Tree
