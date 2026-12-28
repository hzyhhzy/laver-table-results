import Slope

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

theorem slopePay (hm : PeriodAtLeast32 (F m)) (live : slope F m < m) : Narrow F m := by
  have h := concrete hm
  have one : f 7 1 = 4 := act_from_low F m 7 1 496 4 h.m17 (v7_2 (F 9)) (by decide) (by decide)
  have zero : f 7 0 = 3 := act_from_low F m 7 0 8 3 h.m17 (v7_1 (F 9)) (by decide) (by decide)
  obtain ⟨a,b,c,d,e,w⟩ := slopePrices hm live
  obtain ⟨V,v0,v1,v2⟩ := warpExact hm
  obtain ⟨R,r0,r1,r2,rr⟩ := slopeRelay hm live
  have l := liftRows hm
  have k := higherData F m hm
  let A := slopeRow F m
  let M := A ⊚ (11 ⊚ 11)
  have m0 : f M 0 = triple F m 4 := by
    unfold M A;rw [act_composition,act_composition,k.k0,k.k2,(slopeLow hm).2]
  have m1 : f M 1 = f (slopeRow F m) (f 11 4) := by
    unfold M A;rw [act_composition,act_composition,k.k1]
  have m2 : f M 2 = f (slopeRow F m) (f 10 4) := by
    unfold M A;rw [act_composition,act_composition,k.k2,k.k_mu]
  rw [←m2] at r2
  let L := A ⊚ V
  have l0 : f L 0 = triple F m 1 := by
    unfold L A; rw [act_composition,v0,zero,(slopeLow hm).1]
  have l1 : f L 1 = triple F m 4 := by
    unfold L A; rw [act_composition,v1,(slopeLow hm).2]
  have l2 : f L 2 = f (slopeRow F m) (f 11 4) := by
    unfold L A; rw [act_composition,v2]
  let G := L ⋆ 1
  have gs : σ G = triple F m 1 := by
    unfold G; rw [signature_mul,signature_from_nine m 1 0 l.large (by decide) (by decide),l0]
  have g1 : f G (triple F m 1) = triple F m 4 := by
    exact (application_at F m L 1 l0 l.j0).trans l1
  have g4 : f G (triple F m 4) = f (slopeRow F m) (f 11 4) := by
    exact (application_at F m L 1 l1 l.j1).trans l2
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

#print axioms slopePay

theorem slopeGate (h : 9 ≤ m) : f 1 4 ≤ slope F m := by
  have a := act_from_low F m 1 0 2 1 h (v1_1 (F 9)) (by decide) (by decide)
  have b := act_from_low F m 1 1 12 2 h (v1_2 (F 9)) (by decide) (by decide)
  have c := act_from_low F m 1 2 240 4 h (v1_4 (F 9)) (by decide) (by decide)
  have d := act_from_low F m 6 1 504 3 h (v6_2 (F 9)) (by decide) (by decide)
  have e := act_from_low F m 7 1 496 4 h (v7_2 (F 9)) (by decide) (by decide)
  have z (x : Nat) : f 7 (f 6 x) = f 6 (f 1 x) := Two.Small.step F m 6 x h (by decide)
  have mid : triple F m 3 = f 6 (f 1 4) := by
    unfold triple
    rw [←c,←b,←z,←z,←z,d]
  have a8 := act_from_low F m 8 2 12 2 h (v8_4 (F 9)) (by decide) (by decide)
  have a9 := act_from_low F m 9 1 508 2 h (v9_2 (F 9)) (by decide) (by decide)
  have z7 := Two.Small.step F m 7 2 h (by decide)
  have z8 := Two.Small.step F m 8 2 h (by decide)
  have z9 := Two.Small.step F m 9 1 h (by decide)
  have z6 := Two.Small.step F m 7 1 h (by decide)
  rw [c] at z7
  rw [a8,c] at z8
  rw [a9,b] at z9
  rw [e,b] at z6
  have t : f 7 3 ≤ f 8 (f 10 6) := by
    calc
      _ ≤ f 7 4 := act_mono F m 7 (by decide)
      _ = f 8 (f 10 2) := by rw [z9,z8,z6,z7]
      _ ≤ _ := act_mono F m 8 (act_mono F m 10 (by decide))
  unfold slope slopeRow
  simp only [act_composition]
  exact (le_act F m 6 _ (act_le ..)).trans (mid.ge.trans
    (act_mono F m 7 (act_mono F m 7 t)))

def slopeWord (m : Nat) : Nat :=
  let T := tables m
  T.mul 7 (T.mul 7 (T.mul 8 (T.mul 10 64)))

theorem slopeRead (m : Nat) : signature m (slopeWord m) = slope tables m := by
  unfold slopeWord slope slopeRow
  dsimp only
  rw [signature_mul,signature_mul,signature_mul,
    act_composition,act_composition]
  rfl

theorem slopeTest (d m : Nat) (h : d ≤ m) : d ≤ slope tables m ↔ slopeWord d = 0 := by
  rw [←slopeRead,le_signature _ _ _ h]
  have p := (tables m).projection (tables d) (Nat.pow_dvd_pow 2 h)
  have step (x y z : Nat) :
      (tables d).mul x ((tables m).mul y z) = (tables d).mul x ((tables d).mul y z) := by
    rw [← (tables d).mul_mod_right x ((tables m).mul y z),p]
  unfold slopeWord
  dsimp only
  rw [p,step,step,step]

theorem slopeFirst {m : Nat} (h : slope tables m < m) :
    IsLeast {d | slopeWord d ≠ 0} (slope tables m + 1) := by
  refine ⟨fun he => Nat.not_succ_le_self _ ((slopeTest _ m h).mpr he), ?_⟩
  intro i hi
  exact Nat.lt_of_not_ge fun v => hi ((slopeTest i m (v.trans h.le)).mp v)

theorem slopeFunding {d : Nat} (hit : slopeWord d ≠ 0) : Narrow tables d := by
  have t : slope tables (d+9) < d :=
    lt_of_not_ge fun h => hit ((slopeTest _ _ (by omega : d ≤ d+9)).mp h)
  have g := (slopeGate (by omega : 9 ≤ d+9)).trans_lt t
  have v : slope tables d < d :=
    lt_of_not_ge fun h => hit ((slopeTest d d le_rfl).mp h)
  intro n s hn lo hi
  exact slopePay (liveFive (by omega : d ≤ d+9) g) v hn lo hi

#print axioms slopeFunding
#print axioms slopeFirst

end Q5Bounds.Q5.Lower.Third
