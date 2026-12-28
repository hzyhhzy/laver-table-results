import TileSmall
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


open Q5Bounds.FiniteTable.JWindow
local infixl:70 " ⋆ " => (Q5Bounds.tables C.m).mul


local notation "T" => (1 ⋆ 2)
local notation "σ" => signature C.m
local notation "N7" => J 1 7
local notation "S7" => δ (J 1 7)

local notation "N16" => J 1 16
open Q5Bounds.FiniteTable.LowProducts

theorem beyondEntry {a i z : Nat} {u : O} (s : σ a = z)
    (ex : ∃ x < δ z, u ≤ (F i).act x) :
    (F a).act u ≤ δ (J (a ⋆ i) z) := by
  obtain ⟨x,l,h⟩ := ex
  have p := (C.good a).op_act (C.good i) x
  rw [(C.good _).fix_below (show x < (F a).crit by rwa [C.at_signature,s]),C.mul] at p
  exact ((((C.good a).mon h).trans_eq p.symm).trans ((C.good _).mon l.le)).trans_eq (C.read _ _)

theorem consecutive {a i n r : Nat} (p : ∀ b, 0 < b → b < n →
      r ≤ J (a ⋆ b) (σ a)) (l : 0 < i) (u : i ≤ n) :
    congruent C.m r (a + i) (a ⋆ i) := by
  induction i with
  | zero => omega
  | succ i ih =>
    have plus {b : Nat} : congruent C.m r (b+1) (b ⋆ 1) := by
      rw [(Q5Bounds.tables C.m).mul_one]
      unfold congruent
      exact (Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (Nat.min_le_right r C.m))).symm
    by_cases e : i = 0
    · subst i
      exact plus
    have pre := ih (by omega) (by omega)
    have step := congruent_action_ge Q5Bounds.tables C.m (congruent_symm pre) (p i (by omega) u)
    have f0 := flatten_step Q5Bounds.tables C.m (c:=1) pre step
    exact congruent_trans (congruent_trans (by rw [← Nat.add_assoc];exact plus) f0)
      (congruent_mul Q5Bounds.tables C.m (congruent_refl ..) (congruent_symm plus))

theorem firstChunk {a i r : Nat} (s : σ a = 8) (l : 0 < i) (h : i ≤ 240)
    (live : r ≤ C.m) (cutA : δ r ≤ (F a).act (j C.v)) :
    congruent C.m r (a+i) (a ⋆ i) := by
  apply C.consecutive (n:=240) _ l h
  intro b blo bhi
  rw [s]
  have t := cutA.trans (C.beyondEntry s (C.step240 blo bhi))
  by_contra! low
  exact (C.strict low live).not_ge t

theorem firstPrice {a i : Nat} (s : σ a = 8) (l : 0 < i) (h : i < 240) :
    (F a).act (j C.v) ≤ δ (J (a+i) 8) := by
  by_contra! low
  have bound (b : Nat) (blo : 0 < b) (bhi : b < 240) :
      J (a+i) 8 + 1 ≤ J (a ⋆ b) (σ a) := by
    rw [s]
    exact C.LT (act_le ..) (low.trans_le (C.beyondEntry s (C.step240 blo bhi)))
  have e := C.consecutive bound l h.le
  have k := congruent_action_ge Q5Bounds.tables C.m (congruent_symm e) (bound i l h)
  rw [s] at k
  exact (Nat.lt_irrefl _) k

theorem lastChunk {a i r : Nat} (s : σ a = 4) (l : 0 < i) (h : i ≤ 14)
    (live : r ≤ C.m) (cutA : δ r ≤ (F a).act (δ 16)) :
    congruent C.m r (a+i) (a ⋆ i) := by
  apply C.consecutive (n:=14) _ l h
  intro b blo bhi
  rw [s]
  have t := cutA.trans (C.beyondEntry s (C.fourOuter blo (by omega : b ≤ 13)))
  by_contra! low
  exact (C.strict low live).not_ge t

theorem shifted240 {z i : Nat} (sz : σ z = 3) (l : 0 < i) (hi : i ≤ 240) :
    congruent C.m N16 ((1 ⋆ z)+i) ((1 ⋆ z) ⋆ i) :=
  C.firstChunk (C.tileHead sz).1 l hi (act_le ..) (C.tileHead sz).2

theorem atTile8 {z i : Nat} (sz : σ z = 3) (l : 0 < i) (hi : i < 240) :
    N16 ≤ J ((1 ⋆ z)+i) 8 := by
  have e := C.beyondEntry (C.tileHead sz).1 (C.step240 l hi)
  apply congruent_action_ge Q5Bounds.tables C.m (congruent_symm (C.shifted240 sz l hi.le))
  by_contra! low
  exact (C.strict low (act_le ..)).not_ge ((C.tileHead sz).2.trans e)


end Chart
end ThreeHuge.Tree
