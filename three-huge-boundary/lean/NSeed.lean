import Flexible
import Two.SmallGate
import Q5Bounds.Q5.Lower.Precision

set_option autoImplicit false
set_option maxHeartbeats 5300000
namespace Q5Bounds.Q5.Lower.Third
open FiniteTable Two Two.Small Q5Bounds.FiniteTable.LowProducts
variable {F : BinaryFamily} {m : Nat}
local notation "f" => act F m
local notation "σ" => signature m
set_option quotPrecheck false
local infixl:70 " ⋆ " => (F m).mul
local infixl:65 " ⊚ " => (F m).comp

open private Q5Bounds.Q5.Lower.pay from Q5Bounds.Q5.Lower.Epsilon

theorem getSeed {n : Nat} (hm : PeriodAtLeast32 (F m)) (hn : n ≤ gridLimit) :
    ∃ u, GridSeed F m (n+4) u ∧ u (n+4) ≤ f 9 3 := by
  obtain ⟨x,g,hx,small⟩ := before_six hm
  have paid := Q5Bounds.Q5.Lower.pay g small
  obtain ⟨t,z,line,room,cap⟩ := g.lowLine (by decide : 2 < 515) (by decide)
  have liv := cap.trans ((g.mono (by decide) le_rfl).trans hx.le)
  obtain ⟨y,gg,hy⟩ := liftLowLine hm line liv
  have gap : x 509 + 4 ≤ x 515 := by
    have h₁ := g.strict (by decide : 509 < 510) (by decide)
    have h₂ := g.strict (by decide : 510 < 511) (by decide)
    have h₃ := g.strict (by decide : 511 < 512) (by decide)
    have h₄ := g.strict (by decide : 512 < 515) (by decide)
    omega
  have fit : n+4 ≤ t :=
    (Nat.add_le_add_right (hn.trans paid) 4).trans (gap.trans room.le)
  exact ⟨_,gg.trim fit,(gg.mono fit le_rfl).trans hy.le⟩


open private Q5Bounds.FiniteTable.LowProducts.correct from Q5Bounds.Q5.Lower.AtlasProducts

private theorem b144 (T : FiniteTable 512) : T.mul 14 4 = 256 := Q5Bounds.FiniteTable.LowProducts.correct T 14 (by decide) 4
private theorem b1516 (T : FiniteTable 512) : T.mul 15 16 = 256 := Q5Bounds.FiniteTable.LowProducts.correct T 15 (by decide) 16
private theorem b91 (T : FiniteTable 512) : T.mul 9 1 = 10 := Q5Bounds.FiniteTable.LowProducts.correct T 9 (by decide) 1

theorem smallT (hm : PeriodAtLeast32 (F m)) :
    ∃ T L, σ T = 1 ∧ f T 1 = f 7 2 ∧ f L 0 = f 7 2 ∧ f L 1 = f T (f 7 2) ∧
      f L 2 < f 10 3 := by
  let l := liftRows hm
  let h9 := l.large
  let d := getBase F m h9
  have a := act_from_low F m 14 1 240 4 h9 (v14_2 (F 9)) (by decide) (by decide)
  have b := act_from_low F m 14 2 256 8 h9 (b144 (F 9)) (by decide) (by decide)
  have c := act_from_low F m 15 0 16 4 h9 (v15_1 (F 9)) (by decide) (by decide)
  have e := act_from_low F m 15 4 256 8 h9 (b1516 (F 9)) (by decide) (by decide)
  have y : f 14 4 = f 13 2 := by
    have h := Two.Small.step F m 13 1 h9 (by decide)
    rw [d.b1,l.j1] at h
    exact h
  refine ⟨13 ⋆ 15,13 ⊚ (14 ⊚ 1),?_,?_,?_,?_,?_⟩
  · rw [signature_mul,signature_from_nine m 15 0 h9 (by decide) (by decide),d.b0]
  · rw [←d.b0,act_application,c,d.b4]
  · rw [act_composition,act_composition,l.j0,a,d.b4]
  · have eq : f (13 ⋆ 15) (f 7 2) = f 13 8 := by
      rw [←d.b4,act_application,e]
    rw [eq,act_composition,act_composition,l.j1,b]
  · rw [act_composition,act_composition,l.j2,y]
    have up := precisionGap hm
    have le := act_mono F m 11 (show 4 ≤ 5 by decide)
    exact (fromFirstRow F m hm).2.1.trans (Nat.lt_of_le_of_lt le up)

theorem aux9 (hm : PeriodAtLeast32 (F m)) :
    f 9 0 = 1 ∧ f 9 1 = 2 ∧ f 9 2 = f 7 2 := by
  let l := liftRows hm
  let h9 := l.large
  have a := act_from_low F m 9 0 10 1 h9 (b91 (F 9)) (by decide) (by decide)
  have b := act_from_low F m 9 1 508 2 h9 (v9_2 (F 9)) (by decide) (by decide)
  have c := (ten_low F m hm).2.2
  have e := next_small F m 9 1 h9 (by decide)
  rw [b,l.j1,c] at e
  exact ⟨a,b,e.symm⟩

theorem auxX (hm : PeriodAtLeast32 (F m)) :
    ∃ X, σ X = 1 ∧ f X 1 = f 9 3 ∧ f X 2 = f 9 4 := by
  have h := (liftRows hm).large
  obtain ⟨a,b,_⟩ := aux9 hm
  have c := act_from_low F m 7 0 8 3 h (v7_1 (F 9)) (by decide) (by decide)
  have d := act_from_low F m 7 1 496 4 h (v7_2 (F 9)) (by decide) (by decide)
  refine ⟨9 ⋆ 7,?_,?_,?_⟩
  · rw [signature_mul,signature_from_nine m 7 0 h (by decide) (by decide),a]
  · exact application_at F m 9 7 a c
  · exact application_at F m 9 7 b d

theorem auxX' (hm : PeriodAtLeast32 (F m)) :
    ∃ X, σ X = 1 ∧ f X 1 = f 9 4 ∧ f X 2 = f 9 5 := by
  have h := (liftRows hm).large
  obtain ⟨a,b,_⟩ := aux9 hm
  have c := act_from_low F m 15 0 16 4 h (v15_1 (F 9)) (by decide) (by decide)
  refine ⟨9 ⋆ 15,?_,?_,?_⟩
  · rw [signature_mul,signature_from_nine m 15 0 h (by decide) (by decide),a]
  · exact application_at F m 9 15 a c
  · exact application_at F m 9 15 b (liftRows hm).a151

#print axioms getSeed
#print axioms smallT
#print axioms auxX'

end Q5Bounds.Q5.Lower.Third
