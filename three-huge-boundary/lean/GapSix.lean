import Rich.Locate
import Q5Bounds.Q5.Lower.AtlasDyadic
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

/-- The sixth row jumps over the entire strip, including both endpoints. -/
theorem sixth_strip (i : Nat) : J 6 i < C.K ∨ J 1 15 < J 6 i := by
  rcases lt_or_ge (δ i) (V C.s) with l|l
  · left
    have t : V C.u < L :=
      (C.move 5 C.u3 (C.v5_3.trans_lt C.ptK)).trans_eq C.v5_3
    have b : bar (F 6) (V C.s) = V C.u :=
      C.bt 5 C.VsLive (t.trans C.ptK)
    have h : P (δ i) < L := ((bar_sup _ _).bound _ l).trans_lt (b.trans_lt t)
    rw [C.read] at h
    exact C.LT (act_le ..) h
  · right
    have h : j (δ 15) < P (δ i) := calc
      _ < j (j C.w) := C.move 1 C.jw15 C.jjwLive
      _ ≤ V (j C.s) := C.jjw
      _ = P (V C.s) := (C.next 5 _).symm
      _ ≤ _ := (C.good 6).mon l
    rw [C.read,C.read] at h
    exact C.LT (act_le ..) h

theorem fifth_strip (i : Nat) : J 5 i ≤ C.K ∨ J 1 15 < J 5 i := by
  rcases le_or_gt i 3 with l|l
  · have e : J 5 3 = C.K := by
      have b := C.v5_3
      rw [C.read] at b
      rcases lt_trichotomy (J 5 3) C.K with h|h|h
      · exact False.elim ((C.strict h (show C.K ≤ C.m from act_le ..)).ne b)
      · exact h
      · exact False.elim ((C.strict h (act_le ..)).ne b.symm)
    exact Or.inl ((act_mono Q5Bounds.tables C.m 5 l).trans_eq e)
  · right
    have t := C.inc (show 4 ≤ min i C.m from le_min l
      (C.earlier (by decide)).le) (min_le_right _ _)
    have h : j (δ 15) < V (δ (min i C.m)) := calc
      _ < j (j C.w) := C.move 1 C.jw15 C.jjwLive
      _ ≤ V (j C.s) := C.jjw
      _ ≤ _ := (C.good 5).mon (C.js4.le.trans t)
    rw [C.read,C.read] at h
    exact (C.LT (act_le ..) h).trans_le (act_mono Q5Bounds.tables C.m 5 (min_le_left _ _))
end Chart
end ThreeHuge.Tree

namespace Q5Bounds.FiniteTable
variable {F : BinaryFamily} {m a b H k : Nat}

/-- Any action whose attained indices avoid a closed interval forces its
left multiples to leave the interval in a single step, unless they fix it. -/
theorem strip_relay (h : H < m) (lo : k ≤ H)
    (skip : ∀ i, act F m a i < k ∨ H < act F m a i)
    (crit : signature m ((F m).mul a b) < k) :
    H < act F m ((F m).mul a b) k := by
  rw [signature_mul] at crit
  have existsOut : ∃ i : Nat, k ≤ act F m a i :=
    ⟨m, (lo.trans h.le).trans (le_act F m a m le_rfl)⟩
  let i := Nat.find existsOut
  have out : k ≤ act F m a i := Nat.find_spec existsOut
  have high : H < act F m a i := (skip i).resolve_left out.not_gt
  have cap : i ≤ m := Nat.find_min' existsOut ((lo.trans h.le).trans (le_act F m a m le_rfl))
  have si : signature m b < i := by
    by_contra! bad
    exact crit.not_ge (out.trans (act_mono F m a bad))
  have prev : act F m a (i-1) < k :=
    lt_of_not_ge (Nat.find_min existsOut (show i-1 < i from by omega))
  have leap : i ≤ act F m b (i-1) := by
    have := act_gt_input F m b (i-1) (by omega) (by omega)
    omega
  exact high.trans_le ((act_mono F m a leap).trans
    ((act_application F m a b (i-1)).symm.le.trans
     (act_mono F m ((F m).mul a b) prev.le)))

end Q5Bounds.FiniteTable
