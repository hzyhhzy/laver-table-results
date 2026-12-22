import Rich.Coordinates
import Two.A17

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
namespace Chart
variable (C : Chart O)
local notation "J" => Q5Bounds.FiniteTable.act Q5Bounds.tables C.m
local notation "δ" => C.pt
local notation "F" => C.row

def K : Nat := J 1 4
def mu : Nat := J 7 2

theorem five : J 1 (J 1 (J 1 (J 1 (J 1 0)))) < C.m := by
  have u : (F 1).act ((F 1).act ((F 1).act ((F 1).act ((F 1).act (δ 0))))) < ⊤ := by
    change (F 1).act ((F 1).act ((F 1).act ((F 1).act ((F 1).act (F 1).crit)))) < ⊤
    rw [C.one]
    exact C.gen.live
  rw [C.read,C.read,C.read,C.read,C.read] at u
  apply (act_le Q5Bounds.tables C.m 1 _).lt_of_ne
  intro h
  rw [h,C.cap] at u
  exact lt_irrefl _ u

theorem proj {m n a k r : Nat} (low : Q5Bounds.FiniteTable.act Q5Bounds.tables n a k = r)
    (l : r < n) (hi : Q5Bounds.FiniteTable.act Q5Bounds.tables m a k < m) :
    Q5Bounds.FiniteTable.act Q5Bounds.tables m a k = r := by
  have ge : ∀ z, z ≤ m → z ≤ n →
      (z ≤ Q5Bounds.FiniteTable.act Q5Bounds.tables m a k ↔ z ≤ r) := by
    intro z zm zn
    rw [le_act_iff _ _ _ _ _ zm,← low,le_act_iff _ _ _ _ _ zn]
  rcases lt_trichotomy (Q5Bounds.FiniteTable.act Q5Bounds.tables m a k) r with e|e|e
  · exact ((Nat.lt_succ_self _).not_ge ((ge _ hi (by omega)).mpr e)).elim
  · exact e
  · exact (Nat.not_succ_le_self r ((ge _ (by omega) l).mp e)).elim

theorem chain :
    J 1 0 = 1 ∧ J 1 1 = 2 ∧ J 1 2 = 4 ∧ C.K < C.m ∧ J 1 C.K < C.m := by
  have below (x : Nat) (e : J 1 x < C.m) : x < C.m := by
    rcases le_or_gt x C.m with h|h
    · exact (le_act Q5Bounds.tables C.m 1 x h).trans_lt e
    exact ((le_act Q5Bounds.tables C.m 1 C.m le_rfl).not_gt
      ((act_mono Q5Bounds.tables C.m 1 h.le).trans_lt e)).elim
  have p := C.five
  have q := below _ p
  have r := below _ q
  have s := below _ r
  have t := below _ s
  have eq1 := proj (act_from_low Q5Bounds.tables 9 1 0 2 1 le_rfl
    (LowProducts.v1_1 _) (by decide) (by decide)) (by decide) t
  rw [eq1] at s r q p
  have eq2 := proj (act_from_low Q5Bounds.tables 9 1 1 12 2 le_rfl
    (LowProducts.v1_2 _) (by decide) (by decide)) (by decide) s
  rw [eq2] at r q p
  have eq4 := proj (act_from_low Q5Bounds.tables 9 1 2 240 4 le_rfl
    (LowProducts.v1_4 _) (by decide) (by decide)) (by decide) r
  rw [eq4] at q p
  exact ⟨eq1,eq2,eq4,q,p⟩

theorem pays : PeriodAtLeast32 (Q5Bounds.tables C.m) :=
  (periodAtLeast32_iff _ _).mpr fun z => C.chain.2.2.2.1.not_ge
    ((le_act_iff Q5Bounds.tables C.m 1 4 C.m le_rfl).mpr z)

theorem h9 : 9 ≤ C.m := (threshold_gt_nine _ _ C.pays).le

theorem hK : C.K < C.m := C.chain.2.2.2.1

theorem data : HigherData Q5Bounds.tables C.m := higherData _ _ C.pays

theorem hmu : C.mu < C.K := by
  have v := C.data
  exact v.mu_lt_five.trans (v.five_lt_six.trans (v.six_lt_seven.trans
    (v.seven_lt_eight.trans v.eight_lt_upper)))

theorem lt_mu : 17 ≤ C.mu := by
  have lo : (Q5Bounds.tables 17).mul 7 (2^2) = 0 :=
    (A17.correct _ A17.verified 7 (by decide) (by decide) 4).trans (by decide +kernel)
  have room := C.hmu.trans C.hK
  have pos : 17 ≤ C.m := by
    by_contra! e
    have h := (Q5Bounds.tables 17).projection (Q5Bounds.tables C.m)
      (Nat.pow_dvd_pow 2 e.le) 7 (2^2)
    rw [lo,Nat.zero_mod] at h
    exact room.not_ge ((le_act_iff Q5Bounds.tables C.m 7 2 _ le_rfl).mpr h.symm)
  exact (le_act_iff Q5Bounds.tables C.m 7 2 _ pos).mpr lo

theorem h17 : 17 < C.m := C.lt_mu.trans_lt (C.hmu.trans C.hK)
theorem earlier {k : Nat} (h : k ≤ 17) : k < C.m := h.trans_lt C.h17

theorem below (i : Nat) (h : i ≤ 17) : δ i < ⊤ := C.live (C.earlier h)
theorem high : (F 1).act (δ C.K) < ⊤ := by
  rw [C.read]
  exact C.live C.chain.2.2.2.2

theorem cmp {i j : Nat} (h : i < j) (l : j ≤ 17) : δ i < δ j :=
  C.strict h (C.earlier l).le
theorem ptK : δ C.K < ⊤ := C.live C.hK
theorem ptMu : δ C.mu < δ C.K := C.strict C.hmu C.hK.le
theorem sm {i : Nat} (h : i < 17) : δ i < δ C.mu :=
  C.strict (h.trans_le C.lt_mu) (C.hmu.trans C.hK).le
end Chart

end ThreeHuge.Tree
