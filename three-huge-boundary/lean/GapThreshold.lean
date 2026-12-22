import GapSix
import ThirdPeriods
import FineLocate
set_option maxHeartbeats 3900000

namespace Q5Bounds.ThirdBarrier
open FiniteTable
variable {m r e a : Nat}

/-- The least preimage of a cut is the exponent of the period at that cut. -/
theorem exponent_at (le : r ≤ m) (pe : period r a = 2^e) (i : Nat) :
    r ≤ act tables m a i ↔ e ≤ i := by
  have c := le_act_iff tables m a i r le
  rw [← not_iff_not, show ¬e ≤ i ↔ e > i from not_le]
  rw [c]
  change (tables r).mul a (2^i) ≠ 0 ↔ i < e
  rw [nonzero_iff_cross,pe]
  exact ⟨fun h => Nat.lt_of_not_ge fun t =>
    (Nat.pow_lt_pow_right (by decide : 1 < 2) (show e < i+1 from Nat.lt_succ_of_le t)).not_ge h,
    fun h => Nat.pow_le_pow_right (by decide) h⟩

theorem exponent_iff (le : r ≤ m)
    (c : ∀ i, r ≤ act tables m a i ↔ e ≤ i) :
    period r a = 2^e := by
  obtain ⟨e',_,pe⟩ := period_is_power_two tables r a _ (period_spec r a)
  have h := exponent_at le pe
  have eq : e' = e := le_antisymm ((h e).mp ((c e).mpr le_rfl))
    ((c e').mp ((h e').mpr le_rfl))
  rwa [←eq]

end Q5Bounds.ThirdBarrier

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

open Q5Bounds.ThirdBarrier
theorem six_low : J 6 (J 7 C.mu) < C.K := by
  have a := C.bt 5 (C.v5_1.trans_lt (C.below _ (by decide))) C.VsLive
  rw [C.v5_1] at a
  have t : Y A < V C.s :=
    (((C.good 7).mon C.AZ.le).trans C.YZ).trans_lt
      (((C.good 6).lt_bar C.ord3 C.u3 (C.v63K.trans C.ptK)).trans_eq a)
  have l := C.move 5 C.u3 (C.v5_3.trans_lt C.ptK)
  have b : bar (F 6) (V C.s) = V C.u :=
    C.bt 5 C.VsLive (l.trans (C.v5_3.trans_lt C.ptK))
  have s : P (Y A) < L :=
    ((bar_sup _ _).bound _ t).trans_lt (b.trans_lt (l.trans_eq C.v5_3))
  rw [C.read,C.read] at s
  exact C.LT (act_le ..) s

theorem six_high :
    J 1 15 < J 6 (J 5 2) ∧ J 6 (J 5 2) = J 5 4 ∧
    J 5 4 < J 6 C.K ∧ J 6 C.K < J 1 16 := by
  have a : j (δ 15) < V (δ 4) :=
    (C.move 1 C.jw15 C.jjwLive).trans_le
      (C.jjw.trans ((C.good 5).mon C.js4.le))
  have c : P L < j (δ 16) :=
    ((C.good 6).mon (C.v1_4.symm.trans_le ((C.good 1).mon
       (C.cmp (by decide) (by decide) : δ 4 < δ 8).le))).trans_lt C.upper
  have p : V (δ 8) = P L := by rw [←C.v1_3,←C.next 5 _,C.v5_3]
  have k : V (δ 4) < P L :=
    (C.move 5 (C.cmp (by decide) (by decide)) (p.trans_lt (c.trans (C.smallJ (by decide))))).trans_eq p
  have y : P (V (δ 2)) = V (δ 4) := by rw [C.next 5 _,C.v1_2]
  simp only [C.read] at a c k y
  have yy : J 6 (J 5 2) = J 5 4 := by
    rcases lt_trichotomy (J 6 (J 5 2)) (J 5 4) with h|h|h
    · exact False.elim ((C.strict h (act_le ..)).ne y)
    · exact h
    · exact False.elim ((C.strict h (act_le ..)).ne y.symm)
  exact ⟨(C.LT (act_le ..) a).trans_eq yy.symm, yy,C.LT (act_le ..) k,C.LT (act_le ..) c⟩
end Chart
end ThreeHuge.Tree

namespace ThreeHuge.Tree.Chart
open Q5Bounds Q5Bounds.FiniteTable Q5Bounds.ThirdBarrier
universe u
variable {O : Type u} [LinearOrder O] [OrderTop O] [OrderBot O] [WellFoundedLT O]
variable (C : ThreeHuge.Tree.Chart O)
local notation "J" => Q5Bounds.FiniteTable.act Q5Bounds.tables C.m

theorem measuredPlateau (e : Nat) (pe : period C.K 6 = 2^e) :
    (∀ r, C.K ≤ r → r ≤ J 1 15 + 1 → period r 6 = 2^e) ∧
    J 7 C.mu < e ∧ e ≤ J 5 2 ∧
    J 1 15 < J 6 e ∧ J 6 e ≤ J 5 4 ∧
    J 5 4 < J 6 C.K ∧ J 6 C.K < J 1 16 ∧
    (∀ a, signature C.m ((Q5Bounds.tables C.m).mul 6 a) < C.K →
       J 1 15 < J ((Q5Bounds.tables C.m).mul 6 a) C.K) := by
  have le := act_mono Q5Bounds.tables C.m 1 (show 4 ≤ 15 from by decide)
  have t := C.locate
  have high := t.1.trans (t.2.1.trans (t.2.2.1.trans t.2.2.2))
  have eq := exponent_at (m:=C.m) C.hK.le pe
  have z := C.six_high
  have s : e ≤ J 5 2 := (eq _).mp (le.trans z.1.le)
  have cross := (C.sixth_strip e).resolve_left ((eq e).mpr le_rfl).not_gt
  refine ⟨?_,not_le.mp (fun h => C.six_low.not_ge ((eq _).mpr h)),s,cross,
    (act_mono Q5Bounds.tables C.m 6 s).trans_eq z.2.1,z.2.2.1,z.2.2.2,
    fun a sc => strip_relay high le C.sixth_strip sc⟩
  intro r lower upper
  apply exponent_iff (upper.trans high)
  intro i
  constructor
  · exact fun h => (eq i).mp (lower.trans h)
  · exact fun h => upper.trans (show J 1 15 < J 6 i from
      cross.trans_le (act_mono Q5Bounds.tables C.m 6 h))
end ThreeHuge.Tree.Chart

namespace Q5Bounds.ThirdBarrier
open FiniteTable
universe u

/-- The sixth row stays at its old period on the entire closed interval.
At the first later doubling the first row is still at period 65536. -/
theorem rowSix (h : ThreeHuge.H4.{u}) :
    ∃ a b c d e f t, FirstAt 1 (2^5) a ∧ FirstAt 1 (2^16) b ∧ FirstAt 1 (2^17) c ∧
      FirstAt 6 (2^(t+1)) d ∧ FirstAt 5 (2^5) e ∧ FirstAt 6 (2^a) f ∧
      (∀ r, a-1 ≤ r → r ≤ b → period r 6 = 2^t) ∧ a < b ∧ b < d ∧ d ≤ e ∧ e < f ∧ f < c := by
  apply h.suffices
  intro O i j k l x w
  let g : ThreeHuge.Tree.State O := ⟨x,w.valid⟩
  obtain ⟨m,p⟩ := (ThreeHuge.Tree.algebra O).orderAt g
  let C : ThreeHuge.Tree.Chart O := ⟨g,m,p,w⟩
  obtain ⟨t,_,pe⟩ := period_is_power_two tables C.K 6 _ (period_spec C.K 6)
  obtain ⟨z,_,_,b1,b2,b3,b4,_⟩ := C.measuredPlateau t pe
  have h16 := C.locate.2.2.2
  have v := b4.trans h16
  have v5 := b3.trans v
  have v6 := b2.trans_lt v5
  have v1 := b1.trans v6
  have lower : C.K < act tables C.m 1 15 :=
    act_strict_below_cap tables C.m 1 _ _ (show 4 < 15 by decide) v1
  exact ⟨_,_,_,_,_,_,t,cross_action C.hK,cross_action v1,cross_action h16,
    cross_action v6,cross_action v5,cross_action v,z,Nat.succ_lt_succ lower,
    Nat.succ_lt_succ b1,Nat.succ_le_succ b2,Nat.succ_lt_succ b3,Nat.succ_lt_succ b4⟩

#print axioms rowSix
#print axioms ThreeHuge.Tree.Chart.measuredPlateau
end Q5Bounds.ThirdBarrier
