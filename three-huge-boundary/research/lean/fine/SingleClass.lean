import ActiveCuts
import InitialRun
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


theorem b12j9 : B 12 < j 9 :=
  (act_mono Q5Bounds.tables C.m 2 (by decide : 12 ≤ 15)).trans_lt C.B15j9

def Placed (x y : Nat) : Prop :=
  ∃ a u, u < B 12 ∧ J (1 ⋆ a) (j 8) < x ∧ y = J (1 ⋆ a) u

def Active (x y d : Nat) : Prop :=
  (y < j 8 ∧ j 8 ≤ d) ∨ (y < j 12 ∧ j 12 ≤ d) ∨
  (C.Placed x y ∧ B 12 ≤ d)

def Classifies (c : Nat) : Prop :=
  (∀ t, t ≤ 8 → J c t = t) ∨
  (H < J c (j 8) ∧ C.Active (J c 4) (J c 8) (J c C.K))

theorem single {i a c : Nat} (il : 1 ≤ i) (iu : i ≤ 32) (e : c = i ⋆ a)
    (cut : J c C.K ≤ H) : C.Classifies c := by
  have fix (s : C.K ≤ σ c) : C.Classifies c :=
    .inl (fun t h => fixes_below_signature Q5Bounds.tables C.m _ _
      (h.trans_lt (((by decide : 8 < 16).trans C.kTop).trans_le s)))
  by_cases high : 3 ≤ i
  · exact fix (e.symm ▸ C.criticalHigh high iu (e ▸ cut))
  have hi : J i 4 = C.K ∧ H < J i 16 := by
    have q : i = 1 ∨ i = 2 := by omega
    rcases q with rfl|rfl
    · exact ⟨rfl,act_strict_below_cap Q5Bounds.tables C.m 1 _ _ (by decide) C.locate.2.2.2⟩
    · exact ⟨C.b4eq,C.b16Big⟩
  have ac (t : Nat) : J c (J i t) = J i (J a t) := by rw [e,act_application]
  have price := ac 4
  rw [hi.1] at price
  have diff : J a 4 < 16 :=
    lt_of_not_ge fun u => hi.2.not_ge ((act_mono _ _ _ u).trans (price.ge.trans cut))
  obtain ⟨choices,_,val2,val3,tail⟩ := classify (C.earlier (by decide : 16 ≤ 17)).le diff
  have sig : σ c = J i (σ a) := by rw [e,signature_mul]
  have val8 (p : 0 < J a 0) : 16 ≤ J a 8 :=
    le_of_not_gt fun t => p.ne' (tail t).1
  have alt (p : 0 < J a 0) : H < J c (j 8) := by
    have l : J i 8 = j 8 := by
      rcases (show i=1 ∨ i=2 by omega) with rfl|rfl
      · rfl
      · exact C.b8eq
    exact hi.2.trans_le ((act_mono Q5Bounds.tables C.m i (val8 p)).trans
      ((ac 8).ge.trans (congrArg (J c) l).le))
  rcases choices with h|p
  · have b : 4 ≤ σ a := by
      by_contra! g
      have y' := act_gt_input Q5Bounds.tables C.m a 3 (by omega) (C.earlier (by decide))
      omega
    exact fix ((hi.1.ge.trans (act_mono Q5Bounds.tables C.m i b)).trans sig.ge)
  have pos : 0 < J a 0 := by omega
  refine Or.inr ⟨alt pos,?_⟩
  have v4 : J c 4 = J i (J a 0 + 2) := by
    have t : J i 2 = 4 := by
      rcases (show i=1 ∨ i=2 by omega) with rfl|rfl <;>
        exact aux17 C.h17.le (by decide) (by decide) (by decide +kernel) (by decide)
    have l := ac 2
    rwa [t,val2] at l
  have lt := act_strict_below_cap Q5Bounds.tables C.m a 3 4 (by decide)
    (diff.trans (C.earlier (by decide)))
  have budget : J i (J a 0 + 4) ≤ J c C.K :=
    (act_mono _ _ _ (show J a 0 + 4 ≤ J a 4 by omega)).trans price.ge
  rcases (show i=1 ∨ i=2 by omega) with rfl|rfl
  · have v8 := ac 3
    have t : j 3 = 8 := aux17 C.h17.le (by decide) (by decide) (by decide +kernel) (by decide)
    rw [t,val3] at v8
    rcases p with h|h <;> rw [h] at v8 budget
    · exact .inl ⟨v8.trans_lt (C.strictJ (by decide) (by decide)),budget⟩
    · exact .inr (.inl ⟨v8.trans_lt (C.strictJ (by decide) (by decide)),budget⟩)
  · rcases p with h|h <;> rw [h] at v4 val3 budget
    · have g := congruent_transport Q5Bounds.tables C.m
        (congruent_symm (mod4 C.h17.le h val3)) 2
      have l := (C.B15eight.trans (C.strictJ (by decide : 5 < 8) (by decide))).trans_eq C.b8eq.symm
      refine .inl ⟨?_,C.b8eq.ge.trans budget⟩
      rw [e]
      exact (congruent_read _ _ g l).symm.trans_lt (l.trans_eq C.b8eq)
    · have g := congruent_transport Q5Bounds.tables C.m
        (congruent_symm (mod8 C.h17.le h val3)) 2
      have l : J (2 ⋆ 255) 8 < B 12 := by
        have x := act_application Q5Bounds.tables C.m 2 255 4
        have t : J 255 4 = 12 := aux17 C.h17.le (by decide) (by decide) (by decide +kernel) (by decide)
        rw [t,C.b4eq] at x
        exact (act_strict_below_cap Q5Bounds.tables C.m _ _ _ ((by decide : 8 < 16).trans C.kTop)
          (x.trans_lt (C.b12low.trans ((C.strictJ (by decide) le_rfl).trans C.belowH)))).trans_eq x
      have t8 : J c 8 < B 12 := e.symm ▸ (congruent_read _ _ g l).symm.trans_lt l
      refine .inr (.inr ⟨⟨0,J c 8,t8,?_,?_⟩,budget⟩)
      · have f := fixes_below_signature Q5Bounds.tables C.m (1 ⋆ 0) (j 8)
        rw [signature_mul,signature_zero] at f
        exact (f (((C.strictJ (by decide) le_rfl).trans C.belowH).trans_le (le_act Q5Bounds.tables C.m 1 C.m le_rfl))).trans_lt (C.b10_12.1.trans_eq v4.symm)
      · have f := fixes_below_signature Q5Bounds.tables C.m (1 ⋆ 0) (J c 8)
        rw [signature_mul,signature_zero] at f
        exact (f ((t8.trans (C.b12j9.trans ((C.strictJ (by decide) le_rfl).trans C.belowH))).trans_le
          (le_act Q5Bounds.tables C.m 1 C.m le_rfl))).symm
#print axioms single

end Chart
end ThreeHuge.Tree
