import StripExclude
import SecondWide
import PrefixEight
set_option maxHeartbeats 3400000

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
local notation "j" => Q5Bounds.FiniteTable.act Q5Bounds.tables C.m 1
local notation "B" => Q5Bounds.FiniteTable.act Q5Bounds.tables C.m 2
set_option quotPrecheck false

open Q5Bounds.FiniteTable.JWindow
local infixl:70 " ⋆ " => (Q5Bounds.tables C.m).mul
local notation "H" => (J 1 15)
local notation "σ" => signature C.m


theorem kTop : 16 < C.K := (show 16 < 17 by decide).trans_le (C.lt_mu.trans C.hmu.le)
theorem b16Big : H < B 16 := by
  obtain ⟨_,_,_,_,r,s,_⟩ := top17 C.locate.2.2.2
  exact C.R8.trans_le ((act_mono Q5Bounds.tables C.m 3 (by decide : 8 ≤ 16)).trans (s.le))

theorem b12low : B 12 < j 10 := B12 C.h17.le C.locate.2.2.2 C.R5 C.b16Big

theorem b8eq : B 8 = j 8 := by
  have t : j 3 = 8 := aux17 C.h17.le (by decide) (by decide) (by decide +kernel) (by decide)
  have k := next_small Q5Bounds.tables C.m 1 3 C.h9 (by decide)
  rw [t] at k
  exact k
theorem b4eq : B 4 = C.K := by
  have t : j 2 = 4 := aux17 C.h17.le (by decide) (by decide) (by decide +kernel) (by decide)
  have k := next_small Q5Bounds.tables C.m 1 2 C.h9 (by decide)
  rw [t] at k
  exact k
theorem R6eq : J 3 6 = j 8 := by
  have b : B 3 = 6 := aux17 C.h17.le (by decide) (by decide) (by decide +kernel) (by decide)
  have t : j 3 = 8 := aux17 C.h17.le (by decide) (by decide) (by decide +kernel) (by decide)
  have k := next_small Q5Bounds.tables C.m 2 3 C.h9 (by decide)
  rw [b,t,C.b8eq] at k
  exact k

theorem strictJ {a b : Nat} (lt : a < b) (le : b ≤ 15) : j a < j b :=
  act_strict_below_cap Q5Bounds.tables C.m 1 a b lt
    ((act_mono Q5Bounds.tables C.m 1 le).trans_lt C.belowH)

theorem strictB {a b : Nat} (lt : a < b) (le : b ≤ 12) : B a < B b :=
  act_strict_below_cap Q5Bounds.tables C.m 2 a b lt
    ((act_mono Q5Bounds.tables C.m 2 le).trans_lt
      (C.b12low.trans ((C.strictJ (by decide : 10<15) le_rfl).trans C.belowH)))

theorem R5B6 : J 3 5 < B 6 := by
  have t := act_application Q5Bounds.tables C.m 3 3 3
  have r : J 3 3 = 5 := aux17 C.h17.le (by decide) (by decide) (by decide +kernel) (by decide)
  rw [step3 C.h17.le,r] at t
  have v := act_application Q5Bounds.tables C.m 2 2 3
  have p : B 3 = 6 := aux17 C.h17.le (by decide) (by decide) (by decide +kernel) (by decide)
  have u : 2 ⋆ 2 = 1 ⋆ 2 := by
    have z := (Q5Bounds.tables C.m).mul_distrib 1 1 1
    rw [mul_next_small Q5Bounds.tables C.m 1 C.h9 (by decide)] at z
    exact z.symm
  rw [p,u] at v
  have live : B 6 < C.m := (C.strictB (by decide) (by decide : 8 ≤ 12)).trans
    (C.b8eq.trans_lt ((C.strictJ (by decide) le_rfl).trans C.belowH))
  exact t.symm.trans_lt ((act_strict_below_cap Q5Bounds.tables C.m _ _ _ (by decide : 5<6)
    (v.trans_lt live)).trans_eq v)

theorem R4K : J 3 4 = C.K := (commonK C.h17.le).1
theorem U4K : J 4 4 = C.K := (commonK C.h17.le).2.1
theorem V3K : J 5 3 = C.K := (commonK C.h17.le).2.2
theorem V4big : H < J 5 4 := C.six_high.1.trans_eq C.six_high.2.1
theorem R5K : C.K < J 3 5 :=
  C.R4K.ge.trans_lt (act_strict_below_cap Q5Bounds.tables C.m 3 4 5 (by decide)
    (C.R5.trans ((C.strictJ (by decide) le_rfl).trans C.belowH)))

theorem narrow4 {b : Nat} (h : J b 4 < 8) : 4 ≤ σ b := by
  have t := classify (C.earlier (by decide : 16 ≤ 17)).le (h.trans (by decide : 8<16))
  have ss := (t.2.2.2.1)
  have v := act_strict_below_cap Q5Bounds.tables C.m b 3 4 (by decide)
    (h.trans (C.earlier (by decide)))
  have d := t.1
  by_contra! bad
  have y := act_gt_input Q5Bounds.tables C.m b 3 (by omega) (C.earlier (by decide))
  omega

theorem criticalHigh {a b : Nat} (lo : 3 ≤ a) (hi : a ≤ 32) (fit : J (a ⋆ b) C.K ≤ H) :
    C.K ≤ σ (a ⋆ b) := by
  rcases lt_or_ge a 6 with sm|bg
  · rw [signature_mul]
    have p {i t : Nat} (e : J a i = C.K) (h : H < J a t) : J b i < t := by
      apply lt_of_not_ge
      intro k
      have v := act_mono Q5Bounds.tables C.m a k
      rw [←act_application,e] at v
      exact h.not_ge (v.trans fit)
    have k {i : Nat} (e : J a i = C.K) (l : i ≤ σ b) : C.K ≤ J a (σ b) :=
      e.ge.trans (act_mono Q5Bounds.tables C.m a l)
    have d : a = 3 ∨ a = 4 ∨ a = 5 := by omega
    rcases d with rfl|rfl|rfl
    · exact k C.R4K (C.narrow4 (p C.R4K C.R8))
    · exact k C.U4K (C.narrow4 ((p C.U4K C.fourth5).trans (by decide : 5<8)))
    · have h := p C.V3K C.V4big
      apply k C.V3K
      by_contra! op
      have := act_gt_input Q5Bounds.tables C.m b 3 op.le (C.earlier (by decide))
      omega
  · exact le_of_not_gt fun l =>
      (strip_relay C.belowH C.afterK.le (C.allStrips bg hi) l).not_ge fit

#print axioms criticalHigh

end Chart
end ThreeHuge.Tree
