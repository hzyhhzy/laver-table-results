import NWindow
/-! Split the two comparisons at an arbitrary intermediate D. -/
set_option autoImplicit false
set_option maxHeartbeats 3200000
namespace Q5Bounds.Q5.Lower.Third
open FiniteTable Two
variable {F : BinaryFamily} {m : Nat}
local notation "f" => act F m
local notation "σ" => signature m
set_option quotPrecheck false
local infixl:70 " ⋆ " => (F m).mul
local infixl:65 " ⊚ " => (F m).comp

theorem separate {Y G w r D : Nat} (wr : w < r) (rd : r < D) (yw : f Y w = r)
    (yr : f Y r = D) (sig : σ G = r) (jump : D ≤ f G r) (live : f G D < m) :
    ∃ W U, congruent m (f (G ⋆ Y) r) (G ⋆ Y) W ∧ D ≤ σ U ∧
       f W D = f G D ∧ f U D = f G D := by
  have high := jump.trans_lt (act_strict_below_cap F m G _ _ rd live)
  obtain ⟨us,ud⟩ := LaverWA0.MoveExactCutoffAction.exactHit F high live.le
  have low : D ≤ f (G ⋆ Y) w := by
    rw [application_at F m G Y (fixes_below_signature F m G w (by omega)) yw]
    exact jump
  have bd : f (G ⋆ Y) D ≤ f G D := by
    have h := act_mono F m (G ⋆ Y) jump
    rwa [act_application,yr] at h
  have mid := low.trans_lt (act_strict_below_cap F m (G ⋆ Y) _ _ (wr.trans rd) (bd.trans_lt live))
  rcases bd.eq_or_lt with e|lt
  · exact ⟨_,_,congruent_refl ..,us.ge,e,ud⟩
  let C := 2 ^ (f G D) - 2 ^ (f (G ⋆ Y) D)
  have cs : σ C = f (G ⋆ Y) D := (LaverWA0.MoveExactCutoffAction.exactHit F lt live.le).1
  have ce : f C (f (G ⋆ Y) D) = f G D := (LaverWA0.MoveExactCutoffAction.exactHit F lt live.le).2
  have fix : f C D = D := fixes_below_signature F m C _ (by omega)
  refine ⟨C ⋆ (G ⋆ Y),_,?_,us.ge,?_,ud⟩
  · exact congruent_symm (congruent_lower (app_critical F m C (G ⋆ Y))
       ((act_mono F m (G ⋆ Y) rd.le).trans_eq cs.symm))
  · exact (application_at F m C (G ⋆ Y) fix rfl).trans ce

theorem alignSplit {W U G H D M k b : Nat}
    (gen : f 1 0 = 1) (hz : f H 0 = 0) (pos : 0 < k)
    (small : k+1 < m) (jp : f W D = f G D) (gp : f U D = f G D)
    (large : 0 < D) (m0 : f M 0 = D) (cross : f G D ≤ f M k)
    (paid : f M (k+1) < m) (room : f H (f M (k+1)) < m)
    (split : b < f H (k+1))
    (short : ∀ x, x < f H 1 → f (H ⋆ (2^k-1)) x < b) :
    let A := H ⋆ W
    let B := H ⋆ U
    let V := H ⋆ G
    let Z := H ⋆ M
    ∀ x, x < f H 1 →
      f A (f Z x) = f V (f Z x) ∧
      f B (f Z x) = f V (f Z x) ∧
      f V (f Z x) < f Z b := by
  intro A B V Z x hx
  have lt := act_strict_below_cap F m M k _ (Nat.lt_succ_self k) paid
  have up : f M k + 1 ≤ f M (k+1) := lt
  have live := Nat.lt_of_le_of_lt (act_mono F m H up) room
  have cap : f H (f G D + 1) < m :=
    Nat.lt_of_le_of_lt (act_mono F m H (Nat.succ_le_succ cross)) live
  have pq : f G D + 1 < m := by omega
  have v0 : f (G ⊚ M) 0 = f G D := by rw [act_composition,m0]
  have same (X : Nat) (p : f X D = f G D) :
      f (H ⋆ X) (f Z x) = f V (f Z x) := by
    have v1 : f (X ⊚ M) 0 = f G D := by
      rw [act_composition,m0,p]
    have eqn := low pq v1 v0 (boundary pq.le gen) cap hx
    rw [(F m).mul_comp,(F m).mul_comp,
        act_composition,act_composition] at eqn
    exact eqn
  refine ⟨same W jp,same U gp,?_⟩
  have m1 : f (M ⊚ (2^k-1)) 0 = f M k := by
    rw [act_composition,headAt pos (by omega)]
  have src : 0 < f G D := by
    have le := le_act F m G D (by have h := act_mono F m M (Nat.zero_le (k+1));omega)
    omega
  have lowbound := lowLe gen hz src v0 m1 cross (by omega) live hx
  rw [(F m).mul_comp,(F m).mul_comp,act_composition,act_composition] at lowbound
  have endpt : f Z (f H (k+1)) < m := by unfold Z; rw [act_application]; exact room
  have fit := (act_strict_below_cap F m Z _ _ split endpt).trans endpt
  exact Nat.lt_of_le_of_lt lowbound (act_strict_below_cap F m Z _ _ (short x hx) fit)


#print axioms separate
#print axioms alignSplit
end Q5Bounds.Q5.Lower.Third
