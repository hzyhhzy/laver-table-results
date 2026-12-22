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
open private Q5Bounds.Q5.Lower.pay from Q5Bounds.Q5.Lower.Epsilon

set_option exponentiation.threshold 512 in
theorem paid493 {x : Nat → Nat} (g : GridSeed F m 65535 x) : gridLimit ≤ x 509 := by
  have low : 120 < coords x 0 :=
    Nat.lt_of_lt_of_le (by decide : 120 < 124) (g.index_le (by decide))
  have room := g.trim (by decide : 493 ≤ 65535)
  have a : level 120 120 < x 493 := level_lt room (by decide) low
  rw [level_eq] at a
  have large : allowance < x 493 := by
    have first : 2 ^ 257 ≤ 2 ^ x 257 :=
      Nat.pow_le_pow_right (by decide) (g.index_le (by decide))
    have mid : 2 ^ 257 ≤ x 259 :=
      first.trans (g.gap (i := 256) (by decide) (by decide))
    exact mid.trans_lt (g.strict (by decide : 259 < 493) (by decide))
  exact Q5Bounds.Q5.Lower.pay g (max_lt large a)

set_option exponentiation.threshold 2048 in
theorem Core.seed (p : Core F m cut) (hn : n ≤ gridLimit) :
    ∃ x, GridSeed F m (n+4) x ∧ x (n+4) < last p := by
  obtain ⟨⟨y,ll,yy⟩,H,h0,h1,hA⟩ := p.scales
  have lo := p.lo
  obtain ⟨xt,tu,uv⟩ := p.bounds
  obtain ⟨x,gg,sm⟩ := p.pair.ofLine (by omega) p.big ll xt
  have size : 65535 ≤ 1 * 2^2048 - 1 := by
    have h : 65536 ≤ 2^2048 := Nat.pow_le_pow_right (n:=2) (by decide) (by decide : 16 ≤ 2048)
    rw [Nat.one_mul]
    exact Nat.le_sub_one_of_lt (Nat.lt_of_lt_of_le (by decide : 65535 < 65536) h)
  have g := gg.trim size
  have paid := paid493 g
  have endpt : x 65535 < upper p := (gg.mono size le_rfl).trans_lt (sm.trans yy)
  obtain ⟨t,z,line,room,cap⟩ := g.lowLine (by decide : 2 < 515) (by decide)
  have live := cap.trans_lt ((g.mono (by decide) le_rfl).trans_lt endpt)
  have cmp := act_strict_below_cap F m H _ _ live (hA.trans (p.lastν.trans p.live))
  have mapped := line.map H (cmp.trans (hA.trans (p.lastν.trans p.live)))
  rw [h0,h1] at mapped
  have ab := p.ad.trans p.db
  obtain ⟨w,v,b⟩ := p.shiftPair.ofLine (by omega) (p.bx.trans xt) mapped tu
  have h₁ := g.strict (by decide : 509 < 510) (by decide)
  have h₂ := g.strict (by decide : 510 < 511) (by decide)
  have h₃ := g.strict (by decide : 511 < 512) (by decide)
  have h₄ := g.strict (by decide : 512 < 515) (by decide)
  have fit : n+4 ≤ t := by omega
  exact ⟨w,v.trim fit,(v.mono fit le_rfl).trans_lt (b.trans (cmp.trans hA))⟩

#print axioms Core.seed
end Q5Bounds.Q5.Lower.Two.Small
