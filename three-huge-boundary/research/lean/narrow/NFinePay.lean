import NFine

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

theorem fineRelay (hm : PeriodAtLeast32 (F m)) (live : fine F m < m) :
    ∃ R, f R 0 = 1 ∧ f R 1 = 2 ∧ f (fineRow F m) (f 11 4) < f R 2 ∧
      f R (f 9 3) < m := by
  have l := liftRows hm
  obtain ⟨a,b,c,d,e,w⟩ := finePrices hm live
  obtain ⟨n0,n2,_,_⟩ := next15 hm
  have h := act_from_low F m 7 0 8 3 l.large (v7_1 (F 9)) (by decide) (by decide)
  let C := 7 ⊚ (((7 ⋆ 14) ⊚ 8) ⊚ (11 ⊚ 15))
  let B := 7 ⋆ C
  have reach (i : Nat) : f B (f 7 i) = f (fineRow F m) (f 11 (f 15 i)) := by
    unfold B C fineRow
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

theorem finePay (hm : PeriodAtLeast32 (F m)) (live : fine F m < m) : Narrow F m := by
  have h := concrete hm
  have one : f 7 1 = 4 := act_from_low F m 7 1 496 4 h.m17 (v7_2 (F 9)) (by decide) (by decide)
  have zero : f 7 0 = 3 := act_from_low F m 7 0 8 3 h.m17 (v7_1 (F 9)) (by decide) (by decide)
  obtain ⟨a,b,c,d,e,w⟩ := finePrices hm live
  obtain ⟨V,v0,v1,v2⟩ := warpExact hm
  obtain ⟨R,r0,r1,r2,rr⟩ := fineRelay hm live
  let M := fineRow F m ⊚ V
  have m0 : f M 0 = triple F m 4 := by
    unfold M;rw [act_composition,v0,zero,(fineLow hm).1]
  have m1 : f M 1 = triple F m (f 14 4) := by
    unfold M;rw [act_composition,v1,(fineLow hm).2]
  have m2 : f M 2 = f (fineRow F m) (f 11 4) := by unfold M;rw [act_composition,v2]
  rw [←m2] at r2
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
  have t := j.trans_lt (d.trans (e.trans (w.trans live)))
  obtain ⟨h1,h2,h3,h4,h5,h6⟩ := interleave (by decide : 0 < 1)
    (show 1 < f 7 0 by omega) t
  intro n s hn lo hi
  exact payWindow hm (signature_from_nine m 7 0 h.m17 (by decide) (by decide))
    (by omega : 0 < f 7 0) (h1.trans h2) h3 h4 h5 rfl rfl rfl rfl gs g1 j.le
    m0 (g4.trans m1.symm).le r0 r1 r2 rr hn lo hi


#print axioms finePay

end Q5Bounds.Q5.Lower.Third
