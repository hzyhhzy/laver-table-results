import FineBase
import Rich.Locate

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

def Narrow (F : BinaryFamily) (m : Nat) : Prop :=
  ∀ {n s : Nat}, n ≤ gridLimit → 2 ≤ s → s < n → Diagram3 F m n s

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

  have y : 9 ≤ f 7 2 := (liftRows hm).lower
  have δ : 4 < f 9 3 := by
    have := h.μν
    omega
  have θ := δ.trans (a.trans_le b)
  have sig0 : σ 7 = 0 := signature_from_nine m 7 0 h.m17 (by decide) (by decide)
  intro n s hn lo hi
  obtain ⟨x,g,hx⟩ := getSeed hm hn
  have cap := (act_mono F m R hx).trans_lt rr
  have gap : f 1 (1+1) < f R 2 := by
    rw [(liftRows hm).j2]
    exact θ.trans (c.trans (d.trans (e.trans (m2.symm.trans_lt r2))))
  exact gridFlexible (Y₀:=7) (M:=M) (G₀:=G) (C:=1) (R:=R) (k:=1) h.j0 lo hi sig0 (by decide : 0 < 1) (by omega) rfl
    gs g1 j (by omega) (by decide : 0 < 1) m0 (g4.trans m1.symm).le r0 r1 r2
    h.j0 h.j1 gap g cap

#print axioms finePay

theorem liveFive {c : Nat} (cm : c ≤ m) (h : f 1 4 < c) :
    PeriodAtLeast32 (F c) := by
  apply (periodAtLeast32_iff F c).2
  intro e
  apply Nat.not_le_of_lt h
  exact (le_act_iff F m 1 4 c cm).2 e

theorem fineGate (h : 9 ≤ m) : f 1 4 ≤ fine F m := by
  have a := act_from_low F m 1 0 2 1 h (v1_1 (F 9)) (by decide) (by decide)
  have b := act_from_low F m 1 1 12 2 h (v1_2 (F 9)) (by decide) (by decide)
  have c := act_from_low F m 1 2 240 4 h (v1_4 (F 9)) (by decide) (by decide)
  have d := act_from_low F m 6 1 504 3 h (v6_2 (F 9)) (by decide) (by decide)
  have e := act_from_low F m 7 1 496 4 h (v7_2 (F 9)) (by decide) (by decide)
  have l := act_from_low F m 14 1 240 4 h (v14_2 (F 9)) (by decide) (by decide)
  have g := act_from_low F m 8 3 496 4 h (v8_8 (F 9)) (by decide) (by decide)
  have z (x : Nat) : f 7 (f 6 x) = f 6 (f 1 x) := Two.Small.step F m 6 x h (by decide)
  have mid : triple F m 3 = f 6 (f 1 4) := by
    unfold triple
    rw [←c,←b,←z,←z,←z,d]
  have base : f (fineRow F m) 3 = triple F m 4 := by
    have t : f (7 ⋆ 14) 4 = f 7 4 := application_at F m 7 14 e l
    unfold fineRow triple
    simp only [act_composition,g,t]
  have u : 3 ≤ f 11 6 := (show 3 ≤ 6 by decide).trans (le_act F m 11 6 (by omega))
  exact (le_act F m 6 _ (act_le ..)).trans (mid.ge.trans ((triLE F m (by decide : 3 ≤ 4)).trans
    (base.ge.trans (act_mono F m (fineRow F m) u))))

def fineWord (m : Nat) : Nat :=
  let T := tables m
  T.mul 7 (T.mul 7 (T.mul (T.mul 7 14) (T.mul 8 (T.mul 11 64))))

theorem fineRead (m : Nat) : signature m (fineWord m) = fine tables m := by
  unfold fineWord fine fineRow
  dsimp only
  rw [signature_mul,signature_mul,signature_mul,signature_mul,
    act_composition,act_composition,act_composition]
  rfl

theorem fineTest (d m : Nat) (h : d ≤ m) : d ≤ fine tables m ↔ fineWord d = 0 := by
  rw [←fineRead,le_signature _ _ _ h]
  have p := (tables m).projection (tables d) (Nat.pow_dvd_pow 2 h)
  have step (x y z : Nat) :
      (tables d).mul x ((tables m).mul y z) = (tables d).mul x ((tables d).mul y z) := by
    rw [← (tables d).mul_mod_right x ((tables m).mul y z),p]
  have left (x y z : Nat) :
      (tables d).mul ((tables m).mul x y) z = (tables d).mul ((tables d).mul x y) z := by
    rw [← (tables d).mul_mod_left ((tables m).mul x y) z,p]
  unfold fineWord
  dsimp only
  rw [p,step,step,left,step,step]

theorem fineFirst {m : Nat} (h : fine tables m < m) :
    IsLeast {d | fineWord d ≠ 0} (fine tables m + 1) := by
  refine ⟨fun he => Nat.not_succ_le_self _ ((fineTest _ m h).mpr he), ?_⟩
  intro i hi
  exact Nat.lt_of_not_ge fun v => hi ((fineTest i m (v.trans h.le)).mp v)

theorem fineFunding {d : Nat} (hit : fineWord d ≠ 0) : Narrow tables d := by
  have t : fine tables (d+9) < d :=
    lt_of_not_ge fun h => hit ((fineTest _ _ (by omega : d ≤ d+9)).mp h)
  have g := (fineGate (by omega : 9 ≤ d+9)).trans_lt t
  have v : fine tables d < d :=
    lt_of_not_ge fun h => hit ((fineTest d d le_rfl).mp h)
  intro n s hn lo hi
  exact finePay (liveFive (by omega : d ≤ d+9) g) v hn lo hi

#print axioms fineFunding
#print axioms fineFirst

end Q5Bounds.Q5.Lower.Third
