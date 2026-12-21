import Two.SmallScale

set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace Q5Bounds.Q5.Lower.Two.Small
open Q5Bounds.FiniteTable
variable {F : BinaryFamily} {m cut n s : Nat}
local notation "f" => act F m
local notation "σ" => signature m
set_option quotPrecheck false
local infixl:70 " ⋆ " => (F m).mul
local infixl:65 " ⊚ " => (F m).comp

open Hierarchy
open private Q5Bounds.Q5.Lower.below_bill from Q5Bounds.Q5.Lower.Epsilon

/-- A line of 2^2048 - 1 links is available before the final
transport.  Use an exponent at most 2^2046, leaving the last
few links free for the decoder. -/
def types : Nat := 2^2046

/-- Both the table's earlier crossing and a hierarchy calculation fit in
the same run.  No comparison between these inputs is presupposed. -/
def budget (r : Nat) :=
  max (max symbolLimit r) (level types (max types r))

theorem budget_fixed (r : Nat) : symbolLimit ≤ budget r :=
  le_trans (le_max_left ..) (le_max_left ..)

theorem budget_table (r : Nat) : r ≤ budget r :=
  le_trans (le_max_right ..) (le_max_left ..)

theorem budget_diagonal (r : Nat) : level types (max types r) ≤ budget r :=
  le_max_right ..

set_option exponentiation.threshold 2048 in
private theorem length_margin :
    idx (types+2)+32 ≤ 1 * 2^2048-1 ∧ 65535 ≤ idx (types+2) := by
  unfold idx types
  decide

/- Use a variable tree budget for proofs that may have been shared:
one more exponential than the displayed length is covered. -/
set_option exponentiation.threshold 2048 in
theorem Core.seedAt (p : Core F m cut) (hn : n ≤ bill (2^budget (p.ξ+1))) :
    ∃ x, GridSeed F m (n+4) x ∧ x (n+4) < last p := by
  obtain ⟨⟨y,ll,yy⟩,H,h0,h1,hA⟩ := p.scales
  have lo := p.lo
  obtain ⟨xt,tu,uv⟩ := p.bounds
  obtain ⟨x,g,sm,pin⟩ := p.pair.ofLineAt (by omega) p.big ll xt
  let j := idx (types+2)
  have margin : j+32 ≤ 1 * 2^2048-1 := length_margin.1
  have sj : 65535 ≤ j := length_margin.2
  have sl : 65535 ≤ 1 * 2^2048-1 := by omega
  have t0 : types < coords x 0 := by
    have e : 65536 ≤ x 18 :=
      (show 2^16 ≤ 2^x 16 from Nat.pow_le_pow_right (by decide) (g.index_le (by omega))).trans
        (g.gap (i:=15) (by decide) (by omega))
    have ht : types ≤ x 20 :=
      (Nat.pow_le_pow_right (n:=2) (by decide) (show 2046 ≤ x 18 by omega)).trans
        (g.gap (i:=17) (by decide) (by omega))
    exact ht.trans_lt (g.strict (by decide : 20 < 124) (by omega : 124 ≤ 1*2^2048-1))
  have r : p.ξ+1 ≤ x 2 := pin (by omega)
  have q : p.ξ+1 < coords x 0 :=
    r.trans_lt (g.strict (by decide : 2 < 124) (by omega : 124 ≤ 1*2^2048-1))
  have diag : level types (max types (p.ξ+1)) < x j :=
    level_lt (g.trim (show j ≤ 1 * 2^2048-1 by omega)) le_rfl (max_lt t0 q)
  have old : symbolLimit < x j := by
    have a : level 120 120 < x j :=
      level_lt (g.trim (show j ≤ 1 * 2^2048-1 by omega)) (by unfold idx;omega)
        (Nat.lt_of_lt_of_le (by decide : 120 < 124) (g.index_le (by omega : 124 ≤ 1*2^2048-1)))
    rw [level_eq] at a
    have big : allowance < x j :=
      ((Nat.pow_le_pow_right (n:=2) (by decide) (g.index_le (by omega : 257 ≤ 1 * 2^2048-1))).trans
        (g.gap (i:=256) (by decide) (by omega))).trans_lt (g.strict (by omega : 259 < j) (by omega))
    exact max_lt big a
  have room0 : budget (p.ξ+1) < x j :=
    max_lt (max_lt old (r.trans_lt (g.strict (by omega : 2 < j) (by omega)))) diag
  have doubled : 2^budget (p.ξ+1) ≤ x (j+2) := by
    have gap := g.gap (i:=j-1) (by omega) (by omega)
    rw [show j-1+1=j by omega,show j-1+3=j+2 by omega] at gap
    exact (Nat.pow_le_pow_right (by decide) room0.le).trans gap
  have paid : bill (2^budget (p.ξ+1)) ≤ x (j+18) :=
    g.price16 (by omega : 100 ≤ j+2) (by omega) doubled le_rfl le_rfl
  obtain ⟨t,z,line,room,cap⟩ := g.lowLine (by omega : 2 < j+22) (by omega)
  have live := cap.trans_lt ((g.mono (by omega) le_rfl).trans_lt (sm.trans yy))
  have cmp := act_strict_below_cap F m H _ _ live (hA.trans (p.lastν.trans p.live))
  have mapped := line.map H (cmp.trans (hA.trans (p.lastν.trans p.live)))
  rw [h0,h1] at mapped
  have ab := p.ad.trans p.db
  obtain ⟨w,v,b⟩ := p.shiftPair.ofLine (by omega) (p.bx.trans xt) mapped tu
  have h₁ := g.strict (by omega : j+18 < j+19) (by omega)
  have h₂ := g.strict (by omega : j+19 < j+20) (by omega)
  have h₃ := g.strict (by omega : j+20 < j+21) (by omega)
  have h₄ := g.strict (by omega : j+21 < j+22) (by omega)
  have fit : n+4 ≤ t := by omega
  exact ⟨w,v.trim fit,(v.mono fit le_rfl).trans_lt (b.trans (cmp.trans hA))⟩

private theorem pay_fixed {B : Nat} (h : symbolLimit ≤ B) : gridLimit ≤ bill (2^B) :=
  costCompare (h.trans Nat.lt_two_pow_self.le)
where
  costCompare {i j : Nat} (l : i ≤ j) : bill i ≤ bill j :=
    Q5Bounds.Q5.Lower.below_bill (L:=i) (B:=j) l le_rfl le_rfl

theorem Core.coversFixed (p : Core F m cut) : gridLimit ≤ bill (2^budget (p.ξ+1)) :=
  pay_fixed (budget_fixed _)

theorem Core.seed (p : Core F m cut) (hn : n ≤ gridLimit) :
    ∃ x, GridSeed F m (n+4) x ∧ x (n+4) < last p :=
  p.seedAt (hn.trans p.coversFixed)

#print axioms Core.seedAt
#print axioms Core.seed
end Q5Bounds.Q5.Lower.Two.Small
