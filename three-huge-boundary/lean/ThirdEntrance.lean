import Two.LowBase

/-! A six-edge entrance using no suprema. The endpoint and the entire
interpolation actor use only ordinary table rows and action coordinates. -/
set_option autoImplicit false
set_option maxHeartbeats 3200000
namespace Q5Bounds.Q5.Lower.Third
open FiniteTable Two Two.Small
variable {F : BinaryFamily} {m : Nat}
local notation "f" => act F m
local notation "σ" => signature m
set_option quotPrecheck false
local infixl:70 " ⋆ " => (F m).mul
local infixl:65 " ⊚ " => (F m).comp

def triple (F : BinaryFamily) (m x : Nat) : Nat :=
  act F m 7 (act F m 7 (act F m 7 x))

def cut (F : BinaryFamily) (m : Nat) : Nat := triple F m (act F m 8 6)
def pivot (F : BinaryFamily) (m : Nat) : Nat := triple F m (act F m 7 2)

theorem smaller (h : 9 ≤ m) :
    f 1 4 < pivot F m ∨ pivot F m = m := by
  have h70 := act_from_low F m 7 0 8 3 h (v7_1 (F 9)) (by decide) (by decide)
  have h10 := act_from_low F m 1 0 2 1 h (LowProducts.v1_1 (F 9)) (by decide) (by decide)
  have h11 := act_from_low F m 1 1 12 2 h (LowProducts.v1_2 (F 9)) (by decide) (by decide)
  have h12 := act_from_low F m 1 2 240 4 h (LowProducts.v1_4 (F 9)) (by decide) (by decide)
  have h60 : f 6 0 = 0 := by
    apply fixes_below_signature
    rw [signature_from_nine m 6 1 h (by decide) (by decide)]
    decide
  have transfer (x : Nat) : f 7 (f 6 x) = f 6 (f 1 x) := step F m 6 x h (by decide)
  have mid : triple F m 3 = f 6 (f 1 4) := by
    unfold triple
    have y : f 6 1 = 3 := by simpa only [h60,h70,h10] using (transfer 0).symm
    rw [←h12,←h11,←transfer,←transfer,←transfer,y]
  have a := (getBase F m h).mu
  have inc (x y : Nat) (xy : x < y) (live : f 7 y < m) :=
    act_strict_below_cap F m 7 x y xy live
  have lm (x : Nat) (live : f 7 x < m) (hx : x ≤ m) := Nat.lt_of_le_of_lt (le_act F m 7 x hx) live
  by_cases fin : pivot F m = m
  · exact .inr fin
  left
  have cap : f 7 (f 7 (f 7 (f 7 2))) < m :=
    Nat.lt_of_le_of_ne (act_le ..) fin
  have cap1 := lm _ cap (act_le ..)
  have cap2 := lm _ cap1 (act_le ..)
  have hlt : triple F m 3 < pivot F m := inc _ _ (inc _ _ (inc _ _ (by omega) cap2) cap1) cap
  rw [mid] at hlt
  exact Nat.lt_of_le_of_lt (le_act F m 6 _ (act_le ..)) hlt

theorem eightFour (h : 9 ≤ m) : f 8 4 = f 7 2 := by
  have h71 := act_from_low F m 7 1 496 4 h (LowProducts.v7_2 (F 9)) (by decide) (by decide)
  have h11 := act_from_low F m 1 1 12 2 h (LowProducts.v1_2 (F 9)) (by decide) (by decide)
  simpa only [h71,h11] using step F m 7 1 h (by decide)

theorem gate (h : 9 ≤ m) (live : cut F m < m) :
    PeriodAtLeast32 (F m) ∧ f 1 4 < pivot F m ∧ pivot F m < m := by
  have a : pivot F m ≤ cut F m := by
    unfold pivot cut triple
    rw [←eightFour (F:=F) h]
    exact act_mono F m _ (act_mono F m _ (act_mono F m _ (act_mono F m _ (by decide))))
  have pm := Nat.lt_of_le_of_lt a live
  have lt := (smaller (F:=F) h).resolve_right (Nat.ne_of_lt pm)
  refine ⟨(periodAtLeast32_iff F m).2 ?_, lt, pm⟩
  intro hz
  have c := lt.trans pm
  change σ (1 ⋆ 16) < m at c
  rw [hz,signature_zero] at c
  omega

theorem relay (h : 9 ≤ m) (live : cut F m < m) :
    ∃ R, f R 0 = 1 ∧ f R 1 = 2 ∧ pivot F m < f R 2 ∧ f R (pivot F m) < m := by
  have l := liftRows (gate h live).1
  have j3 := act_from_low F m 1 3 256 8 h (LowProducts.v1_8 (F 9)) (by decide) (by decide)
  have y0 := act_from_low F m 7 0 8 3 h (v7_1 (F 9)) (by decide) (by decide)
  have e0 := act_from_low F m 15 0 16 4 h (v15_1 (F 9)) (by decide) (by decide)
  have e2 := act_from_low F m 15 2 64 6 h (v15_4 (F 9)) (by decide) (by decide)
  let C := 7 ⊚ (7 ⊚ (8 ⊚ 15))
  let B := 7 ⋆ C
  let R := B ⋆ 1
  have cy : ∀ x, f C x = f 7 (f 7 (f 8 (f 15 x))) := by
    intro x
    unfold C
    simp only [act_composition]
  have b : ∀ x, f B (f 7 x) = triple F m (f 8 (f 15 x)) := by
    intro x
    unfold B triple
    rw [act_application,cy]
  have b3 : f B 3 = pivot F m := by
    simpa only [y0,e0,eightFour (F:=F) h,pivot] using b 0
  have top : f B (f 7 2) < m := by rw [b,e2];exact live
  have pos : σ C = 0 := by
    have c0 : f C 0 = f 7 (f 7 (f 7 2)) := by rw [cy,e0,eightFour h]
    have a := le_act F m 7 (f 7 2) (act_le ..)
    have d := le_act F m 7 (f 7 (f 7 2)) (act_le ..)
    have u := l.lower
    by_contra neq
    have g := fixes_below_signature F m C 0 (by omega)
    omega
  have s : σ B = 3 := by unfold B; rw [signature_mul,pos,y0]
  have low (x : Nat) (hx : x < 3) : f B x = x := fixes_below_signature F m B x (by omega)
  have move (x : Nat) : f R (f B x) = f B (f 1 x) := act_application ..
  have rise (x : Nat) (hx : x ≤ 8) : f B x < m := Nat.lt_of_le_of_lt
    (act_mono F m _ (hx.trans ((by decide : 8 ≤ 9).trans l.lower))) top
  refine ⟨R,?_,?_,?_,?_⟩
  · simpa only [low 0 (by decide),l.j0,low 1 (by decide)] using move 0
  · simpa only [low 1 (by decide),l.j1,low 2 (by decide)] using move 1
  · have t := move 2
    rw [low 2 (by decide),l.j2] at t
    rw [t,←b3]
    exact act_strict_below_cap F m B 3 4 (by decide) (rise 4 (by decide))
  · rw [←b3,move,j3]; exact rise 8 (by decide)
#print axioms relay
end Q5Bounds.Q5.Lower.Third
