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

/-- One variable R contributes both the low window and the bridge.
    X is any short auxiliary row covering the two costs on the input side. -/
theorem narrowByRow {R X t : Nat} (hm : PeriodAtLeast32 (F m))
    (r1 : f R 1 = 3) (r2 : f R 2 = 8)
    (gap : f 1 (f R 3) ≤ f R t)
    (sx : σ X = 1) (xi : f 9 3 ≤ f X 1) (cost : f 10 t ≤ f X 1)
    (live : f R (f X 2) < m) : Narrow F m := by
  let l := liftRows hm
  have h9 := l.large
  obtain ⟨s10,a10,b10⟩ := ten_low F m hm
  obtain ⟨T,L,st,t1,l0,l1,l2⟩ := smallT hm
  let H := R ⋆ 10
  let Y := H ⋆ 1
  let G := Y ⋆ (R ⋆ T)
  let M := Y ⊚ (R ⊚ L)
  let B := R ⋆ X
  have xc : f X 2 < m := (le_act F m R _ (act_le ..)).trans_lt live
  have x12 := act_strict_below_cap F m X 1 2 (by decide) xc
  have live1 := (act_mono F m R x12.le).trans_lt live
  have sh : σ H = 3 := by unfold H;rw [signature_mul,s10,r1]
  have fh (x) (h : x < 3) : f H x = x := fixes_below_signature F m H x (by omega)
  have h3 : f H 3 = 8 := (application_at F m R 10 r1 a10).trans r2
  have h8 : f H 8 = f R (f 7 2) := application_at F m R 10 r2 b10
  have budget : f H (f 1 (f R 3)) ≤ f R (f X 1) :=
    (act_mono F m H gap).trans ((act_application F m R 10 t).trans_le (act_mono F m R cost))
  have ub : f H (f R 3) < m := by
    have lt : f 1 (f R 3) < m := (le_act F m H _ (act_le ..)).trans_lt (budget.trans_lt live1)
    have le := le_act F m 1 _ (act_le F m R 3)
    exact (act_mono F m H le).trans_lt (budget.trans_lt live1)
  have r3 : 8 < f R 3 := by
    have rc := (le_act F m H _ (act_le ..)).trans_lt ub
    have e := act_strict_below_cap F m R 2 3 (by decide) rc
    rwa [r2] at e
  have h8c := (act_mono F m H r3.le).trans_lt ub
  have sy : σ Y = 0 := by
    unfold Y
    rw [signature_mul,signature_from_nine m 1 0 h9 (by decide) (by decide),fh 0 (by decide)]
  have y0 : f Y 0 = 1 := (application_at F m H 1 (fh 0 (by decide)) l.j0).trans (fh 1 (by decide))
  have y1 : f Y 1 = 2 := (application_at F m H 1 (fh 1 (by decide)) l.j1).trans (fh 2 (by decide))
  have y2 : f Y 2 = f H 4 := application_at F m H 1 (fh 2 (by decide)) l.j2
  have y8 : f Y 8 = f H 8 :=
    application_at F m H 1 h3 (act_from_low F m 1 3 256 8 h9 (v1_8 (F 9)) (by decide) (by decide))
  have y3lt := act_strict_below_cap F m Y 3 8 (by decide) (y8.trans_lt h8c)
  have y3c := y3lt.trans (y8.trans_lt h8c)
  have vbig : 3 < f Y 2 := by
    rw [y2]
    have hh := act_mono F m H (show 3 ≤ 4 by decide)
    omega
  have sG : σ G = f Y 3 := by unfold G;rw [signature_mul,signature_mul,st,r1]
  have g3 : f G (f Y 3) = f M 0 := by
    unfold M G
    rw [act_application,application_at F m R T r1 t1,act_composition,act_composition,l0]
  have below : f Y (f Y 3) ≤ f M 0 := by
    unfold M
    rw [act_composition,act_composition,l0]
    exact act_mono F m Y (y3lt.trans_eq (y8.trans h8)).le
  have next : f G (f M 0) = f M 1 := by
    unfold G M
    rw [act_composition,act_composition,l0,act_application,act_application,
      act_composition,act_composition,l1]
  have low : f M 2 < f R (f X 1) := by
    have a : f R (f L 2) < f H (f R 3) := by
      unfold H at ub ⊢
      rw [act_application] at ub ⊢
      exact act_strict_below_cap F m R _ _ l2 ub
    have b : f Y (f H (f R 3)) = f H (f 1 (f R 3)) := act_application ..
    unfold M
    rw [act_composition,act_composition]
    exact (act_strict_below_cap F m Y _ _ a (b.trans_lt (budget.trans_lt live1))).trans_le
      (b.trans_le budget)
  have b3 : f B 3 = f R (f X 1) := application_at F m R X r1 rfl
  have b8 : f B 8 = f R (f X 2) := application_at F m R X r2 rfl
  have bound : f 9 3 ≤ f B 3 := by
    rw [b3];exact xi.trans (le_act F m R _ (act_le ..))
  have bσ : σ B = 3 := by unfold B;rw [signature_mul,sx,r1]
  obtain ⟨U,u0,u1,u2,uc⟩ := gridBridge hm bσ (low.trans_eq b3.symm) bound (b8.trans_lt live)
  intro n i hn lo hi
  exact payWindow hm sy (by decide) (by decide) (by decide) vbig
    (act_strict_below_cap F m Y 2 3 (by decide) y3c)
    y0 y1 rfl rfl sG g3 below rfl next.le u0 u1 u2 uc hn lo hi

/-- The original four-test criterion. -/
theorem narrowFour {R : Nat} (hm : PeriodAtLeast32 (F m))
    (r1 : f R 1 = 3) (r2 : f R 2 = 8)
    (gap : f 1 (f R 3) ≤ f R 4) (live : f R (f 9 4) < m) :
    Narrow F m := by
  obtain ⟨X,s,e1,e2⟩ := auxX hm
  have up := upperWindowData F m hm
  have h : f 10 4 < f 9 3 := (higherData F m hm).six_lt_seven.trans up.c_nu
  intro n i hn lo hi
  exact narrowByRow hm r1 r2 gap s e1.ge (h.le.trans e1.ge) (by rwa [e2]) hn lo hi

/-- The jump can be delayed from input 4 all the way to 7(2). -/
theorem narrowLater {R : Nat} (hm : PeriodAtLeast32 (F m))
    (r1 : f R 1 = 3) (r2 : f R 2 = 8)
    (gap : f 1 (f R 3) ≤ f R (f 7 2)) (live : f R (f 9 5) < m) :
    Narrow F m := by
  obtain ⟨X,s,e1,e2⟩ := auxX' hm
  have l := liftRows hm
  obtain ⟨_,_,c⟩ := aux9 hm
  have k := next_small F m 9 2 l.large (by decide)
  rw [c,l.j2] at k
  intro n i hn lo hi
  exact narrowByRow hm r1 r2 gap s ((act_mono F m 9 (show 3 ≤ 4 by decide)).trans e1.ge)
    (k.trans e1.symm).le (by rwa [e2]) hn lo hi

#print axioms narrowFour
#print axioms narrowLater

end Q5Bounds.Q5.Lower.Third
