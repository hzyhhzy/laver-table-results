import FineLocate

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

/-! A lower 3-huge witness threshold. The row lifting the public orbit is
    7 ∘ 7 ∘ 8. Both its inputs 3 and 7(2) are read exactly. -/

def slopeRow (F : BinaryFamily) (m : Nat) : Nat := (F m).comp 7 ((F m).comp 7 8)
def slope (F : BinaryFamily) (m : Nat) := act F m (slopeRow F m) (act F m 10 6)

theorem slopeLow (hm : PeriodAtLeast32 (F m)) :
    f (slopeRow F m) 3 = triple F m 1 ∧
    f (slopeRow F m) (f 7 2) = triple F m 4 := by
  have l := liftRows hm
  have y := act_from_low F m 7 0 8 3 l.large (v7_1 (F 9)) (by decide) (by decide)
  have point (a : Nat) : f (slopeRow F m) (f 7 a) = triple F m (f 1 a) := by
    unfold slopeRow triple
    rw [act_composition,act_composition,Two.Small.step F m 7 a l.large (by decide)]
  have a := point 0
  have b := point 2
  rw [y,l.j0] at a
  rw [l.j2] at b
  exact ⟨a,b⟩

theorem slopePrices (hm : PeriodAtLeast32 (F m)) (live : slope F m < m) :
    f 9 3 < f 1 4 ∧ f 1 4 ≤ triple F m 3 ∧ triple F m 3 < triple F m 4 ∧
    triple F m 4 < f (slopeRow F m) (f 11 4) ∧
    f (slopeRow F m) (f 11 4) < f (slopeRow F m) (f 10 4) ∧
    f (slopeRow F m) (f 10 4) < slope F m := by
  have d := higherData F m hm
  obtain ⟨a,b⟩ := threePrice hm
  obtain ⟨_,e⟩ := slopeLow hm
  have t : f 10 6 < m := (le_act F m (slopeRow F m) _ (act_le ..)).trans_lt live
  have x := act_strict_below_cap F m 10 4 6 (by decide) t
  have y := act_strict_below_cap F m (slopeRow F m) _ _ x live
  have z := act_strict_below_cap F m (slopeRow F m) _ _ d.five_lt_six (y.trans live)
  have v := e.symm.trans_lt (act_strict_below_cap F m (slopeRow F m) _ _
    d.mu_lt_five (z.trans (y.trans live)))
  exact ⟨a,b,triLT (by decide) (v.trans (z.trans (y.trans live))),v,z,y⟩

theorem slopeRelay (hm : PeriodAtLeast32 (F m)) (live : slope F m < m) :
    ∃ R, f R 0 = 1 ∧ f R 1 = 2 ∧ f (slopeRow F m) (f 10 4) < f R 2 ∧
      f R (f 9 3) < m := by
  have l := liftRows hm
  obtain ⟨a,b,c,d,e,w⟩ := slopePrices hm live
  obtain ⟨n0,n2,_,_⟩ := next15 hm
  have h := act_from_low F m 7 0 8 3 l.large (v7_1 (F 9)) (by decide) (by decide)
  let C := 7 ⊚ (8 ⊚ (10 ⊚ 15))
  let B := 7 ⋆ C
  have reach (i : Nat) : f B (f 7 i) = f (slopeRow F m) (f 10 (f 15 i)) := by
    unfold B C slopeRow
    rw [act_application];simp only [act_composition]
  have b3 := reach 0
  rw [h,n0] at b3
  have b2 := reach 2
  rw [n2] at b2
  have up : f B 8 < m := by
    have hi := l.lower
    exact (act_mono F m B (show 8 ≤ f 7 2 by omega)).trans_lt (b2.trans_lt live)
  have bound := (a.trans_le b).trans (c.trans (d.trans e))
  have g : 3 < f B 3 := by
    have t : 3 ≤ triple F m 3 :=
      (le_act F m 7 _ (by have := l.large;omega)).trans
        ((le_act F m 7 _ (act_le ..)).trans (le_act F m 7 _ (act_le ..)))
    exact (t.trans_lt (c.trans (d.trans e))).trans_eq b3.symm
  have pos : σ C = 0 := by
    by_contra bad
    have p := fixes_below_signature F m C 0 (by omega)
    have y := act_application F m 7 C 0
    rw [h,p,h] at y
    exact g.ne y.symm
  have sb : σ B = 3 := by unfold B;rw [signature_mul,pos,h]
  have fix (i : Nat) (hi : i < 3) := fixes_below_signature F m B i (hi.trans_eq sb.symm)
  have j3 := act_from_low F m 1 3 256 8 l.large (v1_8 (F 9)) (by decide) (by decide)
  refine ⟨B ⋆ 1,?_,?_,?_,?_⟩
  · exact (application_at F m B 1 (fix 0 (by decide)) l.j0).trans (fix 1 (by decide))
  · exact (application_at F m B 1 (fix 1 (by decide)) l.j1).trans (fix 2 (by decide))
  · rw [application_at F m B 1 (fix 2 (by decide)) l.j2]
    exact b3.symm.trans_lt (act_strict_below_cap F m B _ _ (by decide)
      ((act_mono F m B (show 4 ≤ 8 by decide)).trans_lt up))
  · have top := act_application F m B 1 3
    rw [j3] at top
    exact (act_mono F m (B ⋆ 1) (bound.trans_eq b3.symm).le).trans_lt (top.trans_lt up)

#print axioms slopeRelay

end Q5Bounds.Q5.Lower.Third
