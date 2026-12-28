import Two.SmallSeed

/-! # A much longer line between K(b) and ν

First build a line of length 8 times 2^2048 from 1 to ξ with root 0.
The row X is usable at the right endpoint even when K ∘ K saturates
there. On 0 and 1 the two actions agree strictly below that endpoint.
-/
set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace Q5Bounds.Q5.Lower.Two.Small
open Q5Bounds.FiniteTable
variable {F : BinaryFamily} {m cut n s : Nat}
local notation "f" => act F m
local notation "σ" => signature m
set_option quotPrecheck false
local infixl:70 " ⋆ " => (F m).mul
local infixl:65 " ⊚ " => (F m).comp


open Hierarchy


def span : Nat := 8 * 2^2048

variable (p : Core F m cut)
include p

set_option exponentiation.threshold 2048 in
theorem Core.toEarly : Lined F m 0 span 1 p.ξ := by
  have h9 := p.m9
  have z := getBase F m h9
  have sm := signature_from_nine m 1 0 h9 (by decide) (by decide)
  have s3 := signature_from_nine m 3 0 h9 (by decide) (by decide)
  have j0 := act_from_low F m 1 0 2 1 h9 (LowProducts.v1_1 (F 9)) (by decide) (by decide)
  have j1 := act_from_low F m 1 1 12 2 h9 (LowProducts.v1_2 (F 9)) (by decide) (by decide)
  have z0 := act_from_low F m 3 0 4 2 h9 (v3_1 (F 9)) (by decide) (by decide)
  have z2 := act_from_low F m 3 2 464 4 h9 (LowProducts.v3_4 (F 9)) (by decide) (by decide)
  have two : Lined F m 0 2 1 4 :=
    .cons 1 sm j0 j1 (by decide) (.cons 3 s3 z0 z2 (by decide) (.nil (by omega)))
  have b4 := z.b4.trans p.a2.symm
  have am := p.big.trans (p.xn.trans p.live)
  have q := two.map 13 (by rw [b4]; exact am)
  rw [z.b0,z.b1,b4] at q
  have t : Lined F m 0 8 1 p.a := two.multiply q (by decide)
  have h := t.map p.g (by rw [p.ga];exact p.bx.trans (p.xn.trans p.live))
  rw [p.g0,p.g1,p.ga] at h
  have u := t.map p.K (p.ka.trans_lt (p.xn.trans p.live))
  rw [p.k0,p.k1,p.ka] at u
  have v : Lined F m 1 2048 p.a p.ξ := h.multiply u ((by decide : 1 < 9).trans_le p.lo)
  exact t.multiply v (by decide)

theorem Core.longer : Lined F m p.ξ span (mid p) p.ν := by
  have v := p.toEarly.map p.X (p.xx.trans_lt p.live)
  have zero : f (p.K ⊚ p.K) 0 = p.ξ := by rw [act_composition,p.k0,p.ka]
  have one : f (p.K ⊚ p.K) 1 = mid p := by rw [act_composition,p.k1]; rfl
  have low := p.bounds.2.1.trans (p.bounds.2.2.trans p.lastν)
  have z := (congruent_read F m (congruent_symm p.sq) (zero.trans_lt p.xn)).symm.trans zero
  have o := (congruent_read F m (congruent_symm p.sq) (one.trans_lt low)).symm.trans one
  rwa [z,o,p.xx] at v

/-- At a link with root b, keep a fixed, and start the next line at j.
The whole interval below j lands below k since K(b) ≤ j. -/
theorem Core.atB {Q j k : Nat} (h : mid p ≤ j)
    (sq : σ Q = p.b) (b : f Q p.b = j) (step : f Q j = k) :
    ∃ H, f H 0 = p.a ∧ f H 1 = j ∧ f H j ≤ k := by
  have ab := p.ad.trans p.db
  have lo := p.lo
  have stable (i : Nat) (hi : i ≤ p.a) := fixes_below_signature F m Q i (by omega)
  refine ⟨Q ⋆ p.K, (application_at F m _ _ (stable 0 (by omega)) p.k0).trans
    (stable _ le_rfl), (application_at F m _ _ (stable 1 (by omega)) p.k1).trans b,?_⟩
  rw [application_at F m Q p.K b rfl]
  exact (act_mono F m Q h).trans_eq step

/-- At a link with root ξ, insert one more pair of applications.
Now b is the fixed root and the final image is still bounded by k. -/
theorem Core.atEarly {P j k : Nat} (h : mid p ≤ j)
    (sp : σ P = p.ξ) (px : f P p.ξ = j) (step : f P j = k) :
    ∃ B, f B 0 = p.b ∧ f B 1 = j ∧ f B j ≤ k := by
  let D := P ⋆ p.K
  let E := D ⋆ p.g
  let B := E ⋆ p.K
  have lo := p.lo
  have ab := p.ad.trans p.db
  have bx := p.bx
  have pf (i : Nat) (hi : i ≤ p.b) := fixes_below_signature F m P i (by omega)
  have d0 : f D 0 = p.a := (application_at F m _ _ (pf 0 (by omega)) p.k0).trans (pf _ ab.le)
  have d1 : f D 1 = p.b := (application_at F m _ _ (pf 1 (by omega)) p.k1).trans (pf _ le_rfl)
  have da : f D p.a = j := (application_at F m _ _ (pf _ ab.le) p.ka).trans px
  have db : f D p.b ≤ k := (application_at F m _ _ (pf _ le_rfl) rfl).le.trans
    ((act_mono F m P h).trans_eq step)
  have es : σ E = p.a := by unfold E; rw [signature_mul,p.sg,d0]
  have ea : f E p.a = p.b := (application_at F m _ _ d0 p.g0).trans d1
  have eb : f E p.b = j := (application_at F m _ _ d1 p.g1).trans da
  have et : f E j ≤ k := (application_at F m _ _ da p.ga).le.trans db
  have ef (i : Nat) (hi : i < p.a) := fixes_below_signature F m E i (by omega)
  have b0 : f B 0 = p.b := (application_at F m _ _ (ef _ (by omega)) p.k0).trans ea
  have b1 : f B 1 = j := (application_at F m _ _ (ef _ (by omega)) p.k1).trans eb
  have bt : f B j ≤ k := (application_at F m E p.K eb rfl).le.trans ((act_mono F m E h).trans et)
  exact ⟨B,b0,b1,bt⟩

#print axioms Core.longer

end Q5Bounds.Q5.Lower.Two.Small
