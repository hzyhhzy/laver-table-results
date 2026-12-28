import JumpStock
set_option autoImplicit false
set_option maxHeartbeats 4800000
noncomputable section
namespace Q5Bounds.FiniteTable.JWindow
open LowProducts A17
variable {F : BinaryFamily} {m a b i k z : Nat}
local notation "f" => act F m
local notation "j" => act F m 1
local notation "K" => j 4
local notation "σ" => signature m
set_option quotPrecheck false
local infixl:70 " ⋆ " => (F m).mul

open Q5.Lower Q5.Lower.Two Q5.Lower.Two.Small Q5.Lower.Third
local infixl:65 " ⊚ " => (F m).comp
open Q5Bounds.Q5.Lower.Hierarchy
namespace WideReserve

variable {C G r D h : Nat}
local notation "Z" => (G ⊚ C)
local notation "Y" => (C ⋆ 1)
local notation "A" => (f 7 2)

/-- Readings alone. We do not need the extra point w or the grid
requirements. Y is the public actor and C is any predecessor. -/
structure Cross (F : BinaryFamily) (m C G r D h : Nat) : Prop where
  cut : act F m C 4 < r
  above : r < D
  near : act F m ((F m).mul C 1) r ≤ D
  critical : signature m G = r
  jump : D ≤ act F m G r
  last : act F m G D ≤ act F m 1 h
  live : act F m 1 h < m

variable (X : Cross F m C G r D h)
include X

theorem order : f G D < m ∧ D < f G D ∧ D < j h ∧ D < m := by
  have t := X.last.trans_lt X.live
  have up := X.jump.trans_lt (act_strict_below_cap F m G _ _ X.above t)
  exact ⟨t,up,up.trans_le X.last,up.trans t⟩

theorem sandwich : r < f C h ∧ 4 < h ∧ D < f Z h := by
  have b := order X
  have first : r < f C h := by
    by_contra! hr
    have low := (act_mono F m Y hr).trans X.near
    rw [act_application] at low
    exact b.2.2.1.not_ge ((le_act F m C _ (act_le ..)).trans low)
  have four : 4 < h := by
    by_contra! e
    exact (X.cut.trans first).not_ge (act_mono F m C e)
  refine ⟨first,four,?_⟩
  rw [act_composition]
  by_cases l : f G (f C h) < m
  · exact X.jump.trans_lt (act_strict_below_cap F m G _ _ first l)
  · exact b.2.2.2.trans_le (Nat.le_of_not_lt l)

theorem reaches (i : Nat) (below : f C i < r) :
    j i ≤ f C (j i) ∧ f C (j i) < D ∧ f Z (j i) < f G D ∧ i < h := by
  have live := X.near.trans_lt (order X).2.2.2
  have small := (act_strict_below_cap F m Y _ _ below live).trans_le X.near
  rw [act_application] at small
  have lt := act_strict_below_cap F m G _ _ small (order X).1
  have t := (sandwich X).1
  refine ⟨le_act F m C _ (act_le ..),small,?_,?_⟩
  · rwa [act_composition]
  · by_contra! e
    exact (below.trans t).not_ge (act_mono F m C e)

theorem crossLeft : K < D ∧ f Z K < f G D ∧ K < m := by
  obtain ⟨a,b,c,_⟩ := reaches X 4 X.cut
  exact ⟨a.trans_lt b,c,(a.trans_lt b).trans (order X).2.2.2⟩

theorem agree (i : Nat) (below : f C i < r) : f Z i = f C i := by
  rw [act_composition]
  exact fixes_below_signature F m G _ (below.trans_eq X.critical.symm)

theorem braced {t : Nat} (lo : f C t < r) (hi : r ≤ f C (t+1)) :
    f Z t = f C t ∧ f C (j t) < D ∧ D ≤ f Z (t+1) ∧ f Z (j t) < j h := by
  obtain ⟨_,a,b,_⟩ := reaches X t lo
  exact ⟨agree X t lo,a,X.jump.trans ((act_mono F m G hi).trans_eq
    (act_composition F m G C (t+1)).symm),b.trans_le X.last⟩
#print axioms sandwich
#print axioms reaches
end WideReserve
end Q5Bounds.FiniteTable.JWindow
