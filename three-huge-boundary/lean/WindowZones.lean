import WindowLow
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


def Zone (r d : Nat) : Prop :=
  (r = 8 ∧ C.K ≤ d) ∨
  (J 3 5 < r ∧ r < j 7 ∧ j 8 ≤ d) ∨
  (j 10 < r ∧ r < j 11 ∧ j 12 ≤ d) ∨
  (j 8 < r ∧ r < j 9 ∧ r < B 12 ∧ B 12 ≤ d)

theorem b10_12 : j 8 < B 10 ∧ B 10 < B 12 :=
  ⟨C.b8eq.ge.trans_lt (C.strictB (by decide) (by decide)),C.strictB (by decide) le_rfl⟩

theorem b12_9 : j 8 < B 12 := C.b10_12.1.trans C.b10_12.2

theorem zones {c y r d x : Nat} (rule : y = c ⋆ 1)
    (src : J c 2 < x) (dst : x < J c 4) (edge : J y x = r)
    (lift : J c 4 < r) (pay : J y r ≤ d) (top : d ≤ H)
    (form : C.K ≤ σ c ∨ ∃ i a, 1 ≤ i ∧ i ≤ 32 ∧ c = i ⋆ a) :
    C.Zone r d := by
  have ev (t : Nat) : J y (J c t) = J c (j t) := by rw [rule,act_application]
  have paid : J c C.K ≤ d :=
    (ev 4).ge.trans ((act_mono Q5Bounds.tables C.m y lift.le).trans pay)
  have cut := paid.trans top
  have base : C.K ≤ d := (le_act Q5Bounds.tables C.m _ _ C.hK.le).trans paid
  have fix (s : C.K ≤ σ c) : C.Zone r d := by
    have low (z : Nat) (h : z ≤ 8) : J c z = z :=
      fixes_below_signature Q5Bounds.tables C.m _ _ (h.trans_lt
        (((by decide : 8 < 16).trans C.kTop).trans_le s))
    have t : j 3 = 8 := aux17 C.h17.le (by decide) (by decide) (by decide +kernel) (by decide)
    have b := ev 3
    rw [low 3 (by decide),t,low 8 le_rfl] at b
    rw [low 2 (by decide)] at src
    rw [low 4 (by decide)] at dst
    rw [show x = 3 by omega] at edge
    exact Or.inl ⟨edge.symm.trans b,base⟩
  rcases form with sa|⟨i,a,il,iu,e⟩
  · exact fix sa
  by_cases high : 3 ≤ i
  · exact fix (e.symm ▸ C.criticalHigh high iu (e ▸ cut))
  have end8 (cg : H < J c (j 8)) : r < J c 8 := by
    apply lt_of_not_ge
    intro q
    have b := act_mono Q5Bounds.tables C.m y q
    rw [ev 8] at b
    exact cg.not_ge (b.trans (pay.trans top))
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
  have alt (p : 0 < J a 0) : r < J c 8 := by
    apply end8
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
  have rr := alt pos
  have v4 : J c 4 = J i (J a 0 + 2) := by
    have t : J i 2 = 4 := by
      rcases (show i=1 ∨ i=2 by omega) with rfl|rfl <;>
        exact aux17 C.h17.le (by decide) (by decide) (by decide +kernel) (by decide)
    have l := ac 2
    rwa [t,val2] at l
  have rr0 := v4.ge.trans_lt lift
  have lt := act_strict_below_cap Q5Bounds.tables C.m a 3 4 (by decide)
    (diff.trans (C.earlier (by decide)))
  have budget : J i (J a 0 + 4) ≤ d :=
    (act_mono _ _ _ (show J a 0 + 4 ≤ J a 4 by omega)).trans (price.ge.trans paid)
  rcases (show i=1 ∨ i=2 by omega) with rfl|rfl
  · have v8 := ac 3
    have t : j 3 = 8 := aux17 C.h17.le (by decide) (by decide) (by decide +kernel) (by decide)
    rw [t,val3] at v8
    have up := rr.trans_eq v8
    rcases p with h|h <;> rw [h] at rr0 up budget
    · exact .inr (.inl ⟨C.R5.trans rr0,up,budget⟩)
    · exact .inr (.inr (.inl ⟨rr0,up,budget⟩))
  · rcases p with h|h <;> rw [h] at rr0 val3 budget
    · have g := congruent_transport Q5Bounds.tables C.m
        (congruent_symm (mod4 C.h17.le h val3)) 2
      have l := (C.B15eight.trans (C.strictJ (by decide : 5 < 8) (by decide))).trans_eq C.b8eq.symm
      rw [e] at rr
      have q := rr.trans_eq (congruent_read _ _ g l).symm
      exact .inr (.inl ⟨C.R5B6.trans rr0,
        q.trans (C.B15eight.trans (C.strictJ (by decide) (by decide))), C.b8eq.ge.trans budget⟩)
    · have g := congruent_transport Q5Bounds.tables C.m
        (congruent_symm (mod8 C.h17.le h val3)) 2
      have u := B255eight C.h17.le C.locate.2.2.2 C.B15eight C.b16Big
      have l : J (2 ⋆ 255) 8 < B 12 := by
        have x := act_application Q5Bounds.tables C.m 2 255 4
        have t : J 255 4 = 12 := aux17 C.h17.le (by decide) (by decide) (by decide +kernel) (by decide)
        rw [t,C.b4eq] at x
        exact (act_strict_below_cap Q5Bounds.tables C.m _ _ _ ((by decide : 8 < 16).trans C.kTop)
          (x.trans_lt (C.b12low.trans ((C.strictJ (by decide) le_rfl).trans C.belowH)))).trans_eq x
      rw [e] at rr
      have q := rr.trans_eq (congruent_read _ _ g l).symm
      exact .inr (.inr (.inr ⟨C.b10_12.1.trans rr0,q.trans u,q.trans l,budget⟩))

#print axioms zones

end Chart
end ThreeHuge.Tree
