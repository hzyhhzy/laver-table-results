import GapSix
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


/-- A cut is an ordinal of the chart, not necessarily a critical point. -/
structure Strip (i : Nat) (z : O) : Prop where
  low : ∀ x, x < z → (F i).act x < L
  high : j (δ 15) < (F i).act z

theorem stripStep {i : Nat} {z x : O} (h : C.Strip i z)
    (lo : bar (F 1) x < z) (hi : z ≤ j x)
    (live : (F i).act x < ⊤) : C.Strip (i+1) ((F i).act x) := by
  have v := h.low _ lo
  have b := C.bt i live (v.trans C.ptK)
  exact ⟨fun w l => ((bar_sup _ _).bound _ l).trans_lt (b.trans_lt v),
    (h.high.trans_le ((C.good i).mon hi)).trans_eq (C.next i _).symm⟩

theorem stripTable {i : Nat} {z : O} (h : C.Strip i z) (a : Nat) :
    J i a < C.K ∨ J 1 15 < J i a := by
  rcases lt_or_ge (δ a) z with l|l
  · have t := h.low _ l
    rw [C.read] at t
    exact Or.inl (C.LT (act_le ..) t)
  · have t := h.high.trans_le ((C.good i).mon l)
    rw [C.read,C.read] at t
    exact Or.inr (C.LT (act_le ..) t)

theorem core6 : C.Strip 6 (V C.s) := by
  have t := (C.move 5 C.u3 (C.v5_3.trans_lt C.ptK)).trans_eq C.v5_3
  have b : bar (F 6) (V C.s) = V C.u := C.bt 5 C.VsLive (t.trans C.ptK)
  exact ⟨fun _ l => ((bar_sup _ _).bound _ l).trans_lt (b.trans_lt t),
    ((C.move 1 C.jw15 C.jjwLive).trans_le C.jjw).trans_eq (C.next 5 _).symm⟩

theorem j2s : j C.s2 < L :=
  (C.move 1 C.s2High (C.v1_4.trans_lt C.ptK)).trans_eq C.v1_4

theorem b2s : B C.s2 < j C.s2 := by
  have h := C.bt 1 (C.v1_2.trans_lt (C.below _ (by decide))) (C.j2s.trans C.ptK)
  rw [C.v1_2] at h
  exact ((C.good 2).lt_bar C.ord4 C.s2High (C.v2_4.trans_lt C.ptK)).trans_eq h

theorem r2s : R C.s2 < B C.s2 := by
  have h := C.bt 2 (C.v2_2.trans_lt (C.below _ (by decide)))
    (C.b2s.trans (C.j2s.trans C.ptK))
  rw [C.v2_2] at h
  exact ((C.good 3).lt_bar C.ord4 C.s2High (C.v3_4.trans_lt C.ptK)).trans_eq h

theorem u2s : U C.s2 < R C.s2 := by
  have h := C.bt 3 (C.v3_2.trans_lt (C.below _ (by decide)))
    (C.r2s.trans (C.b2s.trans (C.j2s.trans C.ptK)))
  rw [C.v3_2] at h
  exact ((C.good 4).lt_bar C.ord4 C.s2High (C.v4_4.trans_lt C.ptK)).trans_eq h

theorem vs2s : V C.s < j C.s2 :=
  C.Vs.trans_lt ((C.move 4 C.jsHigh (C.before 4 C.s2High (C.v4_4.trans_lt C.ptK))).trans
    (C.u2s.trans (C.r2s.trans C.b2s)))

theorem vsA : A < V C.s := by
  have h := C.bt 5 (C.v5_1.trans_lt (C.below _ (by decide))) C.VsLive
  rw [C.v5_1] at h
  exact C.mu62.trans (((C.good 6).lt_bar C.ord3
    (C.cmp (by decide) (by decide)) (C.v63K.trans C.ptK)).trans_eq h)

theorem p2s : P C.s2 < j C.s2 := by
  have g : V C.u < U C.s2 := by
    have h := C.bt 4 (C.v4_2.trans_lt (C.below _ (by decide)))
      (C.before 4 C.s2High (C.v4_4.trans_lt C.ptK))
    rw [C.v4_2] at h
    exact ((C.good 5).lt_bar C.ord3 C.u3 (C.v5_3.trans_lt C.ptK)).trans_eq h
  have d := g.trans (C.u2s.trans (C.r2s.trans C.b2s))
  have h : bar (F 6) (V C.s) = V C.u :=
    C.bt 5 C.VsLive (d.trans (C.j2s.trans C.ptK))
  have v := C.s2High.trans ((C.sm (by decide)).trans C.vsA)
  exact ((bar_sup _ _).bound _ v).trans_lt (h.trans_lt d)

theorem bar2s : bar (F 1) C.s2 = (F 10).act C.s := by
  have e := bar_comp (C.good 1) (C.good 1) C.ord2
    (C.v1_2.trans_lt (C.below _ (by decide))) (c:=F 11) (fun _ i => (C.square11 i).symm)
  have b := C.bt 10 (C.v10_1.trans_lt (C.below _ (by decide)))
    (C.before 10 C.sHigh (C.v10_2.trans_lt C.muLive))
  rw [C.v10_1] at b
  exact e.symm.trans b

theorem bar2sA : bar (F 1) C.s2 < A :=
  C.bar2s.trans_lt ((C.move 10 C.sHigh (C.v10_2.trans_lt C.muLive)).trans_eq C.v10_2)

end Chart
end ThreeHuge.Tree
