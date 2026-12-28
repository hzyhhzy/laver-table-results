import WideBand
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

variable {u n : Nat}

theorem compression (hm : 17 ≤ m) (paid : PeriodAtLeast32 (F m))
    (cap : f u K < m) (up : K ≤ f u 8) (lift : n ≤ f u 8)
    (base : 2 ≤ σ u ∨ ∃ t, t ≤ 2 ∧ 2 ≤ f u t ∧ f u t ≤ fastEpsilon 16346) :
    fastEpsilon (fastEpsilon n) < f u K := by
  have diag {a : Nat} (s : 2 ≤ σ a) (l : f a K ≤ f u K) (h0 : n ≤ f a (fastEpsilon 16346)) :
      fastEpsilon (fastEpsilon n) < f u K := by
    obtain ⟨v,y,size,g,z⟩ := stock hm paid s (l.trans_lt cap) h0
    have step := Reserve.diagon g (D:=fastEpsilon n) (by omega)
    exact (step.trans z).trans_le l
  rcases base with sig|⟨t,small,sig,size⟩
  · exact diag sig le_rfl (lift.trans (act_mono F m u smallBand))
  obtain ⟨T,sT,t8,tK⟩ := firstBand hm paid small
  have sa : 2 ≤ σ (u ⋆ T) := by rw [signature_mul,sT];exact sig
  have la := (act_mono F m (u ⋆ T) up).trans_eq (act_application F m u T 8)
  refine diag sa (la.trans (act_mono F m u tK.le)) ?_
  exact lift.trans (((act_mono F m u t8).trans_eq (act_application F m u T t).symm).trans
    (act_mono F m (u ⋆ T) size))

/-- Either of the first two points may serve as the starting point
of the extra action. If they are both fixed we use the line argument. -/
def Modest (F : BinaryFamily) (m C : Nat) : Prop :=
  (2 ≤ act F m C 0 ∧ act F m C 0 ≤ fastEpsilon 16346) ∨
    act F m C 1 ≤ fastEpsilon 16346

theorem lowTransfer (X : Cross F m C G r D h) (low : Modest F m C) :
    2 ≤ σ Z ∨ ∃ t, t ≤ 2 ∧ 2 ≤ f Z t ∧ f Z t ≤ fastEpsilon 16346 := by
  have hi := X.above.trans (order X).2.2.2
  have lo := X.cut.trans hi
  have b := act_strict_below_cap F m C _ _ (by decide : 1 < 4) lo
  have a := act_strict_below_cap F m C _ _ (by decide : 0 < 1) (b.trans lo)
  have e0 := agree X 0 (a.trans (b.trans X.cut))
  have e1 := agree X 1 (b.trans X.cut)
  rcases low with ⟨h₀,h₁⟩|h₁
  · exact .inr ⟨0,by decide, h₀.trans_eq e0.symm,e0.trans_le h₁⟩
  by_cases c : 2 ≤ f C 1
  · exact .inr ⟨1,by decide, c.trans_eq e1.symm,e1.trans_le h₁⟩
  left
  by_contra! e
  have m4 := (le_act F m C m le_rfl)
  have m2 : 2 < m := by
    by_contra! h
    exact lo.not_ge (m4.trans (act_mono F m C (h.trans (by decide : 2 ≤ 4))))
  have moved := signature_lt_act F m Z (e.trans m2)
  rcases (show σ Z = 0 ∨ σ Z = 1 by omega) with Eq|Eq
  · rw [Eq,e0] at moved
    omega
  · rw [Eq,e1] at moved
    omega

theorem crossPenalty (X : Cross F m C G r D h) (hm : 17 ≤ m) (le8 : h ≤ 8)
    (low : Modest F m C) {n : Nat} (lo : n ≤ D+1) :
    fastEpsilon (fastEpsilon n) < f Z K ∧ f Z K < f G D ∧ f G D ≤ j h := by
  have a := sandwich X
  have b := crossLeft X
  have paid := aliveShort (F:=F) le_rfl b.2.2
  have endpt := b.2.1.trans (order X).1
  have up := a.2.2.trans_le (act_mono F m Z le8)
  exact ⟨compression hm paid endpt (b.1.trans up).le (lo.trans up) (lowTransfer X low),
    b.2.1,X.last⟩

#print axioms compression
#print axioms crossPenalty
end WideReserve
end Q5Bounds.FiniteTable.JWindow
