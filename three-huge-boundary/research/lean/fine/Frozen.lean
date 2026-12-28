import StripWide
import StripPlateau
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
local notation "δ" => C.pt
local notation "F" => C.row

set_option quotPrecheck false

local notation "j" => (F 1).act
local notation "B" => (F 2).act
local notation "R" => (F 3).act
local notation "U" => (F 4).act
local notation "V" => (F 5).act
local notation "P" => (F 6).act
local notation "Y" => (F 7).act
local notation "A" => δ C.mu
local notation "L" => δ C.K


open Q5Bounds Q5Bounds.ThirdBarrier
local notation "H" => (J 1 15)

theorem plateaux {i : Nat} (lo : 6 ≤ i) (hi : i ≤ 32)
    {r : Nat} (p : C.K ≤ r) (q : r ≤ H+1) : period r i = period C.K i := by
  obtain ⟨e,_,pe⟩ := period_is_power_two Q5Bounds.tables C.K i _ (period_spec C.K i)
  rw [pe]
  apply exponent_iff (m:=C.m) (q.trans C.belowH)
  have t := exponent_at C.hK.le pe
  intro k
  exact ⟨fun s => (t k).mp (p.trans s),
    fun s => q.trans ((C.allStrips lo hi k).resolve_left ((t k).mpr s).not_gt)⟩

theorem restored {i r : Nat} (lo : 1 ≤ i) (hi : i ≤ 15) (p : 17 ≤ r) (q : r ≤ H+1) :
    period r (16+i) = period 8 i := by
  obtain ⟨e,_,pe⟩ := period_is_power_two Q5Bounds.tables 8 i _ (period_spec 8 i)
  rw [pe]
  apply exponent_iff (m:=C.m) (q.trans C.belowH)
  intro x
  exact (C.shiftPeriod lo hi p q x).trans
    (exponent_at (C.earlier (by decide)).le pe x)

theorem small_translate {i r : Nat} (lo : 1 ≤ i) (hi : i ≤ 16) (p : 17 ≤ r) (q : r ≤ H+1) :
    (Q5Bounds.tables r).mul 16 i = 16 + i := by
  have x := congruent_lower (C.translate16 lo hi) q
  unfold congruent at x
  rw [Nat.min_eq_left (q.trans C.belowH), (Q5Bounds.tables C.m).projection
    (Q5Bounds.tables r) (Nat.pow_dvd_pow 2 (q.trans C.belowH))] at x
  have b : 2^17 ≤ 2^r := Nat.pow_le_pow_right (by decide) p
  rwa [Nat.mod_eq_of_lt (by omega : 16 + i < 2^r),eq_comm] at x

end Chart
end ThreeHuge.Tree

namespace Q5Bounds.ThirdBarrier
open FiniteTable
universe w

theorem frozen (h : ThreeHuge.H4.{w}) :
    ∃ a b, FirstAt 1 (2^5) a ∧ FirstAt 1 (2^16) b ∧ a < b ∧
    (∀ i, 6 ≤ i → i ≤ 32 → ∀ r, a-1 ≤ r → r ≤ b →
      period r i = period (a-1) i) ∧
    (∀ r, 17 ≤ r → r ≤ b → period r 16 = 256 ∧ period r 32 = 256 ∧
      (∀ i, 1 ≤ i → i ≤ 15 → period r (16+i) = period 8 i) ∧
      (∀ i, 1 ≤ i → i ≤ 16 → (tables r).mul 16 i = 16 + i)) := by
  apply h.suffices
  intro O i₀ l₀ k₀ d₀ x g
  let w : ThreeHuge.Tree.State O := ⟨x,g.valid⟩
  obtain ⟨m,p⟩ := (ThreeHuge.Tree.algebra O).orderAt w
  let C : ThreeHuge.Tree.Chart O := ⟨w,m,p,g⟩
  refine ⟨_,_,cross_action C.hK,cross_action C.belowH,Nat.succ_lt_succ C.afterK,?_,?_⟩
  · simp only [Nat.add_sub_cancel]
    exact fun i il iu r lo hi => C.plateaux il iu lo hi
  · intro r lo hi
    have le := hi.trans C.belowH
    exact ⟨exponent_iff (e:=8) le (C.dyad (Or.inl rfl) lo hi),
      exponent_iff (e:=8) le (C.dyad (Or.inr rfl) lo hi),
      fun _ l t => C.restored l t lo hi, fun _ l t => C.small_translate l t lo hi⟩

#print axioms frozen
end Q5Bounds.ThirdBarrier
