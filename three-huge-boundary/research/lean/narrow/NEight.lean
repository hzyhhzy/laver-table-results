import NWindow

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

/-- The public row may be j itself, with its last edge raised later.
    The only new demand here is the existence of one row E. -/
theorem narrowEight {E T : Nat} (hm : PeriodAtLeast32 (F m))
    (e1 : f E 1 = 8) (jump : f 1 8 ≤ f E 2) (pace : f 9 8 ≤ f E 2)
    (st : σ T = 1) (t1 : f 7 2 ≤ f T 1) (live : f E (f T 2) < m) :
    Narrow F m := by
  let l := liftRows hm
  have large := l.large
  have h1 := act_from_low F m 1 3 256 8 large (v1_8 (F 9)) (by decide) (by decide)
  have h2 := act_from_low F m 2 1 12 2 large (v2_2 (F 9)) (by decide) (by decide)
  have h3 := act_from_low F m 2 2 304 4 large (v2_4 (F 9)) (by decide) (by decide)
  have s1 := signature_from_nine m 1 0 large (by decide) (by decide)
  let G := E ⋆ 2
  let M := E ⊚ 11
  let B := E ⋆ T
  let R := B ⋆ 9
  have sg : σ G = 8 := by
    unfold G;rw [signature_mul,signature_from_nine m 2 1 large (by decide) (by decide),e1]
  have g8 : f G 8 = f E 2 := application_at F m E 2 e1 h2
  have m0 : f M 0 = f E 2 := by unfold M; rw [act_composition,l.k0]
  have md : f G (f E 2) = f M 1 := by
    unfold M G;rw [act_application,h3,act_composition,l.k1]
  have sb : σ B = 8 := by unfold B;rw [signature_mul,st,e1]
  have b8 : f B 8 = f E (f T 1) := application_at F m E T e1 rfl
  have bc : f B (f E 2) < m := (act_application F m E T 2).trans_lt live
  have bfix (x) (h : x < 8) : f B x = x := fixes_below_signature F m B x (by omega)
  obtain ⟨a,b,c⟩ := aux9 hm
  have r0 : f R 0 = 1 := (application_at F m B 9 (bfix 0 (by decide)) a).trans (bfix 1 (by decide))
  have r1 : f R 1 = 2 := (application_at F m B 9 (bfix 1 (by decide)) b).trans (bfix 2 (by decide))
  have a9 := l.lower
  have small : f 7 2 < f T 2 :=
    t1.trans_lt (act_strict_below_cap F m T 1 2 (by decide) ((le_act F m E _ (act_le ..)).trans_lt live))
  have edge : f 7 2 ≤ f E 2 := by
    have upper := higherData F m hm
    exact (upper.mu_lt_five.trans (upper.five_lt_six.trans (upper.six_lt_seven.trans
      (upper.seven_lt_eight.trans upper.eight_lt_upper)))).le.trans
      ((act_mono F m 1 (show 4 ≤ 8 by decide)).trans jump)
  have r2 : f M 2 < f R 2 := by
    unfold M R
    rw [act_composition,l.k2,application_at F m B 9 (bfix 2 (by decide)) c]
    have cap := (act_mono F m B edge).trans_lt bc
    exact ((act_mono F m E t1).trans b8.ge).trans_lt
      (act_strict_below_cap F m B 8 (f 7 2) (by omega) cap)
  have wide : f 9 3 ≤ f B 8 := by
    rw [b8]
    exact (act_mono F m 9 (show 3 ≤ 8 by decide)).trans (pace.trans
      (act_mono F m E ((show 2 ≤ f 7 2 by omega).trans t1)))
  have rc : f R (f 9 3) < m := by
    have lim : f R (f B 8) = f B (f 9 8) := act_application ..
    exact (act_mono F m R wide).trans_lt
      (lim.trans_lt ((act_mono F m B pace).trans_lt bc))
  intro n s hn lo hi
  exact payWindow hm s1 (show 0 < 1 by decide) (show 1 < 2 by decide)
    (show 2 < 3 by decide) (show 3 < 4 by decide) (show 4 < 8 by decide)
    l.j0 l.j1 l.j2 h1 sg g8 jump m0 md.le r0 r1 r2 rc hn lo hi

theorem narrowEightConcrete {E : Nat} (hm : PeriodAtLeast32 (F m))
    (e1 : f E 1 = 8) (jump : f 1 8 ≤ f E 2) (pace : f 9 8 ≤ f E 2)
    (live : f E (f (13 ⋆ 15) 2) < m) : Narrow F m := by
  have h := (liftRows hm).large
  have d := getBase F m h
  have old := act_from_low F m 15 0 16 4 h (v15_1 (F 9)) (by decide) (by decide)
  have st : σ (13 ⋆ 15) = 1 := by
    rw [signature_mul,signature_from_nine m 15 0 h (by decide) (by decide),d.b0]
  have act1 : f (13 ⋆ 15) 1 = f 7 2 := (application_at F m 13 15 d.b0 old).trans d.b4
  intro n s hn lo hi
  exact narrowEight hm e1 jump pace st act1.ge live hn lo hi

#print axioms narrowEightConcrete

end Q5Bounds.Q5.Lower.Third
