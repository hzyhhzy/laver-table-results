import JumpTilt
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

theorem extra (g : GridSeed F m N x) {i : Nat} (start : 4 ≤ i) (endx : i+11 ≤ N)
    (small : D ≤ x i) : 4*D+142 ≤ x (i+11) := by
  have space : D + 9 ≤ x (i+9) := by
    suffices ∀ l, l ≤ 9 → D + l ≤ x (i+l) from this 9 le_rfl
    intro l hi
    induction l with
    | zero => exact small
    | succ l ih =>
      exact Nat.lt_of_le_of_lt (ih (by omega)) (g.strict (Nat.lt_succ_self _) (by omega))
  have power : 4*D+142 ≤ 2^(D+9) := by
    rw [Nat.pow_add, show (2:Nat)^9 = 512 by decide]
    have : D < 2^D := Nat.lt_two_pow_self
    omega
  exact power.trans ((Nat.pow_le_pow_right (by decide) space).trans
    (g.gap (i:=i+8) (by omega) endx))

theorem prim (hm : PeriodAtLeast32 (F m)) (sig : 3 ≤ signature m G)
    (live : f G (theta F m 7) < m) (hD : D ≤ f G 65517) :
    ∃ v y, 4*D+142 ≤ v ∧ GridSeed F m v y ∧ y v < f G (theta F m 7) := by
  obtain ⟨x,g,hx,_⟩ := before_six hm
  have h := higherData F m hm
  have h6 : x 65535 < theta F m 7 := hx.trans h.six_lt_seven
  have fix (i : Nat) (lo : i < 3) := fixes_below_signature F m G i (lo.trans_le sig)
  have gg := g.image G (fix 0 (by decide)) (fix 1 (by decide))
    ((act_mono F m G h6.le).trans_lt live)
  have price := extra gg (i:=65517) (by decide) (by decide)
    (hD.trans (act_mono F m G (g.index_le (by decide))))
  obtain ⟨v,y,sz,gy,hy⟩ := grow hm sig live gg (act_mono F m G hx.le)
    (t:=65528) (by decide) (by decide)
  exact ⟨v,y,price.trans sz.le,gy,hy⟩

theorem pump (hm : PeriodAtLeast32 (F m)) (sig : 3 ≤ signature m G)
    (live : f G (theta F m 7) < m)
    (bound : 4*D+142 ≤ N) (seed : GridSeed F m N x) (cap : x N ≤ f G (theta F m 6)) :
    ∃ v y, 4*fastEpsilon D+142 ≤ v ∧ GridSeed F m v y ∧ y v < f G (theta F m 7) := by
  let i := 4*D+130
  have slice : i ≤ N := by unfold i; omega
  have height : fastEpsilon D < x i := diagon (seed.trim slice) le_rfl
  have extraHeight := extra seed (i:=i) (by unfold i;omega) (by unfold i;omega) height.le
  obtain ⟨v,y,sz,gy,hy⟩ := grow hm sig live seed cap (t:=i+11) (by omega) (by unfold i; omega)
  exact ⟨v,y,extraHeight.trans sz.le,gy,hy⟩

theorem stock (m17 : 17 ≤ m) (hm : PeriodAtLeast32 (F m)) (sig : 3 ≤ signature m G)
    (live : f G K < m) (hD : D ≤ f G 65517) :
    ∃ v y, 4*fastEpsilon D+142 ≤ v ∧ GridSeed F m v y ∧ y v < f G K := by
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
  obtain ⟨n,x,b,g,c⟩ := prim hm sig gt hD
  obtain ⟨v,y,sv,gy,hy⟩ := pump hm (mix sig sy.ge) (a7.trans live) b g (c.le.trans a6)
  exact ⟨v,y,sv,gy,hy.trans a7⟩
#print axioms stock

end Reserve
end Q5Bounds.FiniteTable.JWindow
