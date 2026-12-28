import NWarpGrid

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
theorem smallerBridge (hm : PeriodAtLeast32 (F m)) (live : reduced F m < m) :
    ∃ B, σ B = 3 ∧ f B 3 = middle F m ∧ f B 8 < m := by
  have l := liftRows hm
  obtain ⟨a,b,c,_⟩ := next15 hm
  have p := price hm live
  have low := act_from_low F m 7 0 8 3 l.large (v7_1 (F 9)) (by decide) (by decide)
  let P := 7 ⊚ (7 ⊚ (14 ⊚ (15 ⊚ 15)))
  let B := 7 ⋆ P
  have reach (i : Nat) : f B (f 7 i) = triple F m (f 14 (f 15 (f 15 i))) := by
    unfold B P triple
    simp only [act_application,act_composition]
  have h3 := reach 0
  rw [a,c,low] at h3
  have h2 := reach 2
  rw [b] at h2
  have up : f B 8 < m := by
    have q := l.lower
    exact (act_mono F m B (show 8 ≤ f 7 2 by omega)).trans_lt (h2.trans_lt live)
  have pos : σ P = 0 := by
    by_contra bad
    have e := fixes_below_signature F m P 0 (by omega)
    have low0 := act_application F m 7 P 0
    rw [low,e,low] at low0
    have rise := p.2.2.1.trans p.2.2.2.1
    have t : 3 ≤ triple F m 3 :=
      (le_act F m 7 _ (by have := l.large;omega)).trans
        ((le_act F m 7 _ (act_le ..)).trans (le_act F m 7 _ (act_le ..)))
    change f B 3 = 3 at low0
    exact (t.trans_lt rise).ne (low0.symm.trans h3)
  exact ⟨B,by unfold B;rw [signature_mul,pos,low],h3,up⟩

theorem reducedPay (hm : PeriodAtLeast32 (F m)) (live : reduced F m < m)
    (gap : f 11 4 < f 7 3) : Narrow F m := by
  have h := concrete hm
  have one : f 7 1 = 4 := act_from_low F m 7 1 496 4 h.m17 (v7_2 (F 9)) (by decide) (by decide)
  have zero : f 7 0 = 3 := act_from_low F m 7 0 8 3 h.m17 (v7_1 (F 9)) (by decide) (by decide)
  obtain ⟨a,b,c,d,e⟩ := price hm live
  obtain ⟨B,bs,b3,b8⟩ := smallerBridge hm live
  obtain ⟨M,m0,m1,m2⟩ := warpedBudget hm live gap
  obtain ⟨R,r0,r1,r2,rr⟩ := gridBridge hm bs (m2.trans_eq b3.symm)
    (((a.trans_le b).trans (c.trans d)).trans_eq b3.symm).le b8
  let T := 7 ⊚ (7 ⊚ 7)
  have tr (x : Nat) : f T x = triple F m x := by
    unfold T triple;rw [act_composition,act_composition]
  let G := T ⋆ 14
  have gs : σ G = triple F m 1 := by unfold G; rw [signature_mul,h.ts,tr]
  have g1 : f G (triple F m 1) = triple F m 4 := by
    unfold G; rw [←tr,act_application,h.t1,tr]
  have g4 : f G (triple F m 4) = triple F m (f 14 4) := by
    unfold G; rw [←tr,act_application,tr]
  have j : f 7 (triple F m 1) = triple F m 4 := by unfold triple;rw [one]
  have t := j.trans_lt (d.trans (e.trans live))
  obtain ⟨h1,h2,h3,h4,h5,h6⟩ := interleave (by decide : 0 < 1)
    (show 1 < f 7 0 by omega) t
  intro n s hn lo hi
  exact payWindow hm (signature_from_nine m 7 0 h.m17 (by decide) (by decide))
    (by omega : 0 < f 7 0) (h1.trans h2) h3 h4 h5 rfl rfl rfl rfl gs g1 j.le
    m0 (g4.trans m1.symm).le r0 r1 r2 rr hn lo hi

#print axioms reducedPay

end Q5Bounds.Q5.Lower.Third
