import JumpCross
set_option autoImplicit false
set_option maxHeartbeats 3400000
namespace Q5Bounds.FiniteTable.JWindow
open LowProducts A17
variable {F : BinaryFamily} {m a b i k : Nat}
local notation "f" => act F m
local notation "j" => act F m 1
set_option quotPrecheck false
local infixl:70 " ⋆ " => (F m).mul

open Q5.Lower Q5.Lower.Two Q5.Lower.Two.Small Q5.Lower.Third
local infixl:65 " ⊚ " => (F m).comp
open Q5Bounds.Q5.Lower.Hierarchy
namespace Reserve
local notation "S" => ((3:Nat) ⋆ 2)
local notation "P" => (S ⋆ 3)
local notation "C" => (P ⋆ 1)
local notation "K" => (j 4)
local notation "A" => (f 7 2)
local notation "X" => (8 ⋆ 8)
local notation "B" => ((C ⊚ 7) ⋆ (2^A-1))
local notation "M" => ((C ⊚ 7) ⊚ 11)
local notation "Y" => (7 ⋆ (8 ⋆ 3))
local notation "Z" => (Y ⋆ 9)
local notation "R" => (B ⋆ Z)


variable {D N G : Nat} {x : Nat → Nat}


def allowanceAt (w : Nat) := max allowance (2 ^ fastEpsilon w)

theorem billFrom (g : GridSeed F m N x) (space : 4*D + 166 ≤ N) (rich : allowance ≤ D) :
    bill (allowanceAt D)+4 ≤ x (4*D+165) := by
  let i := 4*D+130
  have fit : i ≤ N := by unfold i; omega
  have h := diagon (D:=D) (g.trim fit) le_rfl
  have p : 2 ^ fastEpsilon D ≤ x (i+2) :=
    (Nat.pow_le_pow_right (by decide) h.le).trans
      (g.gap (i:=4*D+129) (by omega) (by omega))
  have q : allowance ≤ x (i+2) := rich.trans ((by unfold i; omega : D ≤ i+2).trans
    (g.index_le (by unfold i; omega)))
  have pay : bill (allowanceAt D) ≤ x (i+18) :=
    g.price16 («j»:=i+2) (L:=allowanceAt D) (by unfold i;omega) (by unfold i;omega)
      (max_le q p) le_rfl le_rfl
  have a := g.strict (i:=i+18) («j»:=i+19) (by omega) (by unfold i;omega)
  have b := g.strict (i:=i+19) («j»:=i+20) (by omega) (by unfold i;omega)
  have c := g.strict (i:=i+20) («j»:=i+21) (by omega) (by unfold i;omega)
  have d := g.strict (i:=i+21) («j»:=4*D+165) (by unfold i;omega) (by omega)
  omega

theorem initial (hm : PeriodAtLeast32 (F m)) : allowance ≤ K ∧ 65517 < K := by
  obtain ⟨x,g,hx,small⟩ := before_six hm
  have a := higherData F m hm
  have high := hx.trans (a.six_lt_seven.trans (a.seven_lt_eight.trans a.eight_lt_upper))
  exact ⟨allowance_le_limit.trans ((small.trans_le (g.mono (by decide) le_rfl)).trans high).le,
    (g.index_le (by decide : 65517 ≤ 65535)).trans_lt
      ((g.mono (by decide) le_rfl).trans_lt high)⟩

theorem billStock (m17 : 17 ≤ m) (hm : PeriodAtLeast32 (F m)) (sig : 3 ≤ signature m G)
    (live : f G K < m) (hD : D ≤ f G 5) (rich : allowance ≤ D) :
    ∃ v y, bill (allowanceAt D)+4 ≤ v ∧ GridSeed F m v y ∧ y v < f G K := by
  obtain ⟨sy,lo,hi⟩ := shiftWindow m17 hm
  have a7 : f (G ⊚ Y) (theta F m 7) < f G K := by
    rw [act_composition]
    exact act_strict_below_cap F m G _ _ hi live
  have a6 : f G (theta F m 7) ≤ f (G ⊚ Y) (theta F m 6) := by
    rw [act_composition]
    exact act_mono F m G lo
  have h := higherData F m hm
  have gt : f G (theta F m 7) < m :=
    (act_mono F m G (h.seven_lt_eight.trans h.eight_lt_upper).le).trans_lt live

  have gap : D+6 ≤ f G 11 := by
    have l := (initial hm).2
    suffices ∀ i, i ≤ 6 → D + i ≤ f G (5+i) from this 6 le_rfl
    intro i hi
    induction i with
    | zero => exact hD
    | succ i ih =>
      exact Nat.lt_of_le_of_lt (ih (by omega)) (act_strict_below_cap F m G _ _
        (Nat.lt_succ_self _) ((act_mono F m G (by omega)).trans_lt live))
  obtain ⟨n,x,b,g,c⟩ := prim hm sig gt (gap.trans (act_mono F m G (by decide : 11 ≤ 65517)))
  have cost := billFrom g (by omega) rich
  obtain ⟨v,y,sv,gy,hy⟩ := grow hm (mix sig sy.ge) (a7.trans live) g (c.le.trans a6)
    (t:=4*D+165) (by omega) (by omega)
  exact ⟨v,y,cost.trans sv.le,gy,hy.trans a7⟩
#print axioms billStock

end Reserve
end Q5Bounds.FiniteTable.JWindow
