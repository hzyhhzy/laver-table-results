import Q5Bounds.Q5.Lower.Grid

/-! Raising the critical point of the line. The line used to have critical
point 2, whereas here we use the image of 2 under any actor fixing 0 and 1.
We retain both original starting points of the resulting grid. -/
namespace Q5Bounds.Q5.Lower
open FiniteTable
open private Q5Bounds.Q5.Lower.Prepared Q5Bounds.Q5.Lower.start
  Q5Bounds.Q5.Lower.Prepared.push Q5Bounds.Q5.Lower.readBefore
  Q5Bounds.Q5.Lower.Prepared.toGridSeed from Q5Bounds.Q5.Lower.Grid
namespace Wide

variable {A : BinaryFamily} {m n a b c : Nat} {x : Nat → Nat}
local notation "f" => act A m

/-- The two congruence readings give
`Q(4) < (Q*10)(2) < (Q*9)(2)`. All comparisons occur below saturation. -/
private theorem extend (g : Q5Bounds.Q5.Lower.Prepared A m n x) (hm : PeriodAtLeast32 (A m))
    (Q : Nat) (sig : 2 ≤ signature m Q) (startQ : f Q 2 = a)
    (high : f Q (f 7 2) < b) (ha : 2 < a) (hb : b < m) (hx : x n < a) :
    ∃ y, Q5Bounds.Q5.Lower.Prepared A m (n+1) y ∧ y (n+1) < b := by
  have h9 : 9 ≤ m := Nat.le_of_lt (threshold_gt_nine A m hm)
  have μ := low_mu A m h9
  have j0 := act_from_low A m 1 0 2 1 h9 (LowProducts.v1_1 (A 9)) (by decide) (by decide)
  have j1 := act_from_low A m 1 1 12 2 h9 (LowProducts.v1_2 (A 9)) (by decide) (by decide)
  have j2 := act_from_low A m 1 2 240 4 h9 (LowProducts.v1_4 (A 9)) (by decide) (by decide)
  have nine0 := act_from_low A m 9 0 10 1 h9
    ((A 9).mul_one 9) (by decide) (by decide)
  have nine1 := act_from_low A m 9 1 508 2 h9 (LowProducts.v9_2 (A 9)) (by decide) (by decide)
  obtain ⟨_, ten1, ten2⟩ := ten_low A m hm
  have nine2 : f 9 2 = f 7 2 := by
    have he := next_small A m 9 1 h9 (by decide)
    rw [nine1, j1, ten2] at he
    exact he.symm
  let D := (A m).mul Q 1
  let R := (A m).mul Q 9
  let T := (A m).mul Q 10
  have q0 := fixes_below_signature A m Q 0 (by omega)
  have q1 := fixes_below_signature A m Q 1 (by omega)
  have d0 : f D 0 = 1 := (application_at A m Q 1 q0 j0).trans q1
  have d1 : f D 1 = a := (application_at A m Q 1 q1 j1).trans startQ
  have r0 : f R 0 = 1 := (application_at A m Q 9 q0 nine0).trans q1
  have r1 : f R 1 = a := (application_at A m Q 9 q1 nine1).trans startQ
  have t1 : f T 1 = a := (application_at A m Q 10 q1 ten1).trans startQ
  have rbound : f R a < b := by
    unfold R
    rw [application_at A m Q 9 startQ nine2]
    exact high
  have live : f R (x n) < b := Nat.lt_of_le_of_lt (act_mono A m R (Nat.le_of_lt hx)) rbound
  have rcap : f R 2 < m :=
    Nat.lt_of_le_of_lt (act_mono A m R (by omega : 2 ≤ a)) (Nat.lt_trans rbound hb)
  have hd : congruent m 2 D 1 := by
    exact congruent_lower (app_critical A m Q 1) sig
  have tlt : f T 2 < f R 2 := by
    have h := Q5Bounds.Q5.Lower.readBefore R D hd j1 r1 (by omega : 2 < a) rcap
    unfold R D at h
    rw [← (A m).mul_distrib, mul_next_small A m 9 h9 (by decide)] at h
    exact h
  have dlt : f D (f R 1) < f T 2 := by
    have h := Q5Bounds.Q5.Lower.readBefore T D hd j1 t1 (by omega : 1 < a) (Nat.lt_trans tlt rcap)
    unfold T D at h
    rw [← (A m).mul_distrib, mul_next_small A m 10 h9 (by decide),
        application_at A m Q 11 q1 (higherData A m hm).k1] at h
    unfold D
    rw [r1, application_at A m Q 1 startQ j2]
    exact h
  exact ⟨_, Q5Bounds.Q5.Lower.Prepared.push g R D r0 d0 (d1.trans r1.symm) (by omega) (Nat.lt_trans dlt tlt)
    (Nat.lt_trans live hb), live⟩

theorem jointly {u v t : Nat} (hu : t ≤ signature m u) (hv : t ≤ signature m v) :
    t ≤ signature m ((A m).comp u v) := by
  by_contra! h
  have c := signature_lt_act A m ((A m).comp u v) (h.trans_le (hu.trans (signature_le m u)))
  rw [act_composition,fixes_below_signature A m v _ (h.trans_le hv),
    fixes_below_signature A m u _ (h.trans_le hu)] at c
  exact c.false

private theorem buildGrid {k : Nat} (hm : PeriodAtLeast32 (A m))
    (G : Nat) (gs : 2 ≤ signature m G)
    (line : Lined A m (f G 2) k a b) (ha : f G (f 7 2) < a)
    (g : Q5Bounds.Q5.Lower.Prepared A m n x) (hx : x n < a) :
    ∃ y, Q5Bounds.Q5.Lower.Prepared A m (n+k) y ∧ y (n+k) < b := by
  induction line generalizing n x with
  | nil _ => exact ⟨x, g, hx⟩
  | @cons k a b c Q sig startQ nextQ ab tail ih =>
    have hb := Nat.lt_of_le_of_lt tail.endpoints.1 tail.endpoints.2
    have l2 : 2 ≤ f G 2 := le_act A m G 2 (gs.trans (signature_le m G))
    have sQ : 2 ≤ signature m Q := l2.trans_eq sig.symm
    have sR : 2 ≤ signature m ((A m).comp Q G) := jointly sQ gs
    have ha2 : 2 < a := lt_of_le_of_lt
      (show 2 ≤ f G (f 7 2) from
        (show 2 ≤ 9 by decide).trans ((higherData A m hm).mu_lower.trans
          (le_act A m G _ (act_le ..)))) ha
    have hk : f ((A m).comp Q G) 2 = a := (act_composition ..).trans startQ
    have grow : f ((A m).comp Q G) (f 7 2) < b := by
      rw [act_composition]
      exact (act_strict_below_cap A m Q _ _ ha (nextQ.trans_lt hb)).trans_eq nextQ
    obtain ⟨y, gy, hy⟩ := extend g hm _ sR hk grow ha2 hb hx
    rw [show n + (k+1) = n+1+k by omega]
    exact ih (Nat.lt_trans ha ab) gy hy

/-- The line is consumed one link at a time. Its lower endpoint exceeds
`7(2)`, and its upper endpoint bounds the entire resulting grid strictly. -/
theorem gridOfLine (hm : PeriodAtLeast32 (A m)) (G : Nat) (gs : 2 ≤ signature m G)
    (line : Lined A m (f G 2) n a b) (ha : f G (f 7 2) < a) : ∃ x, GridSeed A m n x ∧ x n < b := by
  have pos := threshold_gt_nine A m hm
  obtain ⟨x, g, hx⟩ := buildGrid hm G gs line ha (Q5Bounds.Q5.Lower.start A (m := m) (by omega)) (by omega)
  rw [Nat.zero_add] at g hx
  exact ⟨x, Q5Bounds.Q5.Lower.Prepared.toGridSeed g, hx⟩

#print axioms gridOfLine
end Wide
end Q5Bounds.Q5.Lower
