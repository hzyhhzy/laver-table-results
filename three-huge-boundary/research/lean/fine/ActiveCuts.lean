import FirstBand
import CutRules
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


theorem heads4 {i b t : Nat} (lo : 4 ≤ i) (hi : i ≤ 32) (kt : C.K < t)
    (fit : J (i ⋆ b) t ≤ H) : H < σ (i ⋆ b) := by
  have p := C.criticalHigh (b:=b) (by omega : 3 ≤ i) hi
    ((act_mono Q5Bounds.tables C.m _ kt.le).trans fit)
  rw [signature_mul] at p ⊢
  have heavy {x : Nat} (e : J i x = C.K) (g : H < J i (x+1)) : H < J i (σ b) := by
    rcases lt_or_ge (σ b) x with h|h
    · exact False.elim (p.not_gt ((act_strict_below_cap Q5Bounds.tables C.m i _ _ h
        (e.trans_lt C.hK)).trans_eq e))
    rcases eq_or_lt_of_le h with r|r
    · have k := act_gt_input Q5Bounds.tables C.m b x r.ge (lt_of_le_of_lt
        (le_act Q5Bounds.tables C.m i _ (h.trans (signature_le ..))) (e.trans_lt C.hK))
      have d := act_application Q5Bounds.tables C.m i b x
      rw [e] at d
      exact False.elim (g.not_ge ((act_mono Q5Bounds.tables C.m i k).trans
        (d.ge.trans ((act_mono Q5Bounds.tables C.m _ kt.le).trans fit))))
    exact g.trans_le (act_mono Q5Bounds.tables C.m i r)
  rcases lt_or_ge i 6 with h|h
  · rcases (show i=4 ∨ i=5 by omega) with rfl|rfl
    · exact heavy C.U4K C.fourth5
    · exact heavy C.V3K C.V4big
  exact (C.allStrips h hi _).resolve_left p.not_gt

theorem head3 {i b : Nat} (lo : 3 ≤ i) (hi : i ≤ 32)
    (fit : J (i ⋆ b) (B 12) ≤ H) : H < σ (i ⋆ b) := by
  rcases eq_or_lt_of_le lo with l|l
  · subst i
    have d := act_mono Q5Bounds.tables C.m (3 ⋆ b) C.R7B12.le
    rw [act_application] at d
    have h : 8 ≤ σ b := by
      by_contra! r
      exact C.R8.not_ge ((act_mono Q5Bounds.tables C.m 3
        (act_gt_input Q5Bounds.tables C.m b 7 (by omega) (C.earlier (by decide)))).trans (d.trans fit))
    rw [signature_mul]
    exact C.R8.trans_le (act_mono _ _ _ h)
  exact C.heads4 l hi ((C.strictJ (by decide : 4 < 8) (by decide)).trans C.b12_9) fit

theorem head2 {i b : Nat} (lo : 2 ≤ i) (hi : i ≤ 32)
    (fit : J (i ⋆ b) (j 9) ≤ H) : H < σ (i ⋆ b) := by
  rcases eq_or_lt_of_le lo with l|l
  · subst i
    have d := act_mono Q5Bounds.tables C.m (2 ⋆ b) C.B15j9.le
    rw [act_application] at d
    have h : 16 ≤ σ b := by
      by_contra! r
      exact C.b16Big.not_ge ((act_mono Q5Bounds.tables C.m 2
        (act_gt_input Q5Bounds.tables C.m b 15 (by omega) (C.earlier (by decide)))).trans (d.trans fit))
    rw [signature_mul]
    exact C.b16Big.trans_le (act_mono _ _ _ h)
  exact C.head3 l hi ((act_mono Q5Bounds.tables C.m _ ((act_mono Q5Bounds.tables C.m 2
    (by decide : 12 ≤ 15)).trans C.B15j9.le)).trans fit)

theorem ceiling16 : H < j 16 :=
  act_strict_below_cap Q5Bounds.tables C.m 1 15 16 (by decide) C.locate.2.2.2

theorem holds8 {i b : Nat} (lo : 1 ≤ i) (hi : i ≤ 32)
    (fit : J (i ⋆ b) (j 8) ≤ H) : j 8 ≤ σ (i ⋆ b) := by
  have l : C.K < j 8 := C.strictJ (by decide) (by decide)
  rcases lt_or_ge i 4 with h|h
  · rcases (show i=1 ∨ i=2 ∨ i=3 by omega) with rfl|rfl|rfl
    · rw [signature_mul]
      exact act_mono Q5Bounds.tables C.m _ (C.fix7 (C.preimage_ge fit C.ceiling16))
    · rw [←C.b8eq] at fit ⊢
      rw [signature_mul]
      exact act_mono Q5Bounds.tables C.m _ (C.fix7 (C.preimage_ge fit C.b16Big))
    · rw [←C.R6eq] at fit ⊢
      rw [signature_mul]
      rw [act_application] at fit
      exact act_mono Q5Bounds.tables C.m _ (C.sixFix (lt_of_not_ge fun x =>
        C.R8.not_ge ((act_mono _ _ _ x).trans fit)))
  exact (C.strictJ (by decide) le_rfl).le.trans (C.heads4 h hi l fit).le

theorem holds12 {i b : Nat} (lo : 1 ≤ i) (hi : i ≤ 32)
    (fit : J (i ⋆ b) (j 12) ≤ H) : j 12 ≤ σ (i ⋆ b) := by
  rcases eq_or_lt_of_le lo with h|h
  · subst i
    rw [signature_mul]
    exact act_mono Q5Bounds.tables C.m _ (C.fix11 (C.preimage_ge fit C.ceiling16))
  have p : j 9 ≤ j 12 := act_mono Q5Bounds.tables C.m _ (by decide)
  exact (C.strictJ (by decide) le_rfl).le.trans
    (C.head2 h hi ((act_mono Q5Bounds.tables C.m _ p).trans fit)).le

theorem holdsB {i b : Nat} (lo : 2 ≤ i) (hi : i ≤ 32)
    (fit : J (i ⋆ b) (B 12) ≤ H) : B 12 ≤ σ (i ⋆ b) := by
  rcases eq_or_lt_of_le lo with h|h
  · subst i
    rw [signature_mul]
    exact act_mono Q5Bounds.tables C.m _ (C.fix11 (C.preimage_ge fit C.b16Big))
  exact (C.b12low.trans (C.strictJ (by decide) le_rfl)).le.trans (C.head3 h hi fit).le

#print axioms holds8
#print axioms holdsB
#print axioms holds12

end Chart
end ThreeHuge.Tree
