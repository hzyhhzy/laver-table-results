import ProofLength.LongLine

/-! The extra strict inequality needed to update the low row, equation (12).
This file concerns one finite line step only. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace LaverLowerBounds.FiniteTable.ProofSize

variable {F : BinaryFamily} {m : Nat}

theorem headroom (w : Bridge F m) (R x y : Nat) (rs : signature m R = w.a)
    (rx : act F m R w.a = x) (ry : act F m R x = y)
    (ux : w.u ≤ x) (ym : y < m) :
    let T := (F m).mul R w.S
    act F m R (act F m w.z w.δ) < act F m T w.a ∧
    act F m ((F m).mul T w.g) 1 = act F m R w.b ∧
    congruent m (act F m R w.δ) ((F m).mul T w.g) ((F m).mul R w.z) := by
  let T := (F m).mul R w.S
  let G := (F m).mul R w.g
  let A := (F m).mul G w.g
  let P := (F m).mul T w.g
  have lo := w.lo
  have ad := w.ad
  have db := w.db
  have bc := w.bc
  have cu := w.cu
  have r1 := fixes_below_signature F m R 1 (by omega)
  have rm : act F m R w.u < m :=
    Nat.lt_of_le_of_lt (act_mono F m R ux) (by omega)
  have dlt := act_strict_below_cap F m R w.δ w.b db
    (Nat.lt_of_le_of_lt (act_mono F m R (show w.b ≤ w.u by omega)) rm)
  have rb := act_strict_below_cap F m R w.b w.u (by omega) rm
  have rg : congruent m w.a G w.g :=
    congruent_lower (app_critical F m R w.g) (by omega)
  have g0 : act F m G 0 = 1 := by
    have h := act_application F m R w.g 0
    rwa [fixes_below_signature F m R 0 (by omega),w.g0,r1] at h
  have g1 : act F m G 1 = x := by
    have h := act_application F m R w.g 1
    rwa [r1,w.g1,rx] at h
  have gx : act F m G x = act F m R w.b := by
    have h := act_application F m R w.g w.a
    rwa [rx,w.ga'] at h
  have gax := act_strict_below_cap F m G w.a x (by omega) (by omega)
  have a1 : act F m A 1 = x := by
    have q := act_application F m G w.g 0
    rwa [g0,w.g0,g1] at q
  have ax : act F m A x = act F m G w.a := by
    have q := act_application F m G w.g 1
    rwa [g1,w.g1] at q
  have aa := act_strict_below_cap F m A w.a x (by omega) (by omega)
  have apx : act F m ((F m).mul A w.g) x = act F m A w.a := by
    have q := act_application F m A w.g 1
    rwa [a1,w.g1] at q
  have aplt := act_strict_below_cap F m ((F m).mul A w.g) 1 x (by omega) (by omega)
  have eq : (F m).mul R w.z = (F m).mul ((F m).mul G G) G := by
    rw [←w.hg,←w.gg,(F m).mul_distrib R _ w.g,(F m).mul_distrib R w.g w.g]
  have ct : congruent m (act F m A w.a) ((F m).mul R w.z) ((F m).mul A w.g) := by
    rw [eq]
    exact congruent_trans
      (congruent_lower (congruent_mul F m (congruent_transport F m rg G)
        (congruent_refl _ _ G)) (by omega)) (congruent_transport F m rg A)
  have read := congruent_read F m (congruent_symm ct) (x:=1) (by omega)
  have z1 := act_application F m R w.z 1
  rw [r1,w.z1] at z1
  have dg : act F m R w.δ < act F m G w.a := by omega
  have t1 : act F m T 1 = x := by
    have h := act_application F m R w.S 1
    rwa [r1,w.s1,rx] at h
  have tx : act F m T x = act F m R w.u := by
    have h := act_application F m R w.S w.a
    rwa [rx,w.sa] at h
  have ta := act_strict_below_cap F m T w.a x (by omega) (by omega)
  have px : act F m P x = act F m T w.a := by
    have h := act_application F m T w.g 1
    rwa [t1,w.g1] at h
  have pa := act_strict_below_cap F m P w.a x (by omega) (by omega)
  have p1 := act_strict_below_cap F m P 1 x (by omega) (by omega)
  have tk : congruent m (act F m T w.a) ((F m).mul R w.K) P := by
    rw [←w.Sg,(F m).mul_distrib]
    exact congruent_transport F m rg T
  have kp := congruent_read F m (congruent_symm tk) (x:=1) (by omega)
  have kr := act_application F m R w.K 1
  rw [r1,w.k1] at kr
  have rbt : act F m R w.b < act F m T w.a := by omega
  have ks : congruent m (act F m R w.u) ((F m).mul R w.K) ((F m).comp G G) := by
    have h := congruent_transport F m w.ksq R
    rwa [(F m).mul_comp] at h
  have gg := congruent_read F m (congruent_trans (congruent_symm tk)
    (congruent_lower ks (by omega))) (x:=w.a) (by omega)
  rw [act_composition] at gg
  have left := strictLeft F m R _ _ w.zdg
    (Nat.lt_trans (act_strict_below_cap F m R _ _ w.zd rm) rm)
  have eq' : act F m R (act F m w.g w.δ) = act F m G (act F m R w.δ) :=
    (act_application F m R w.g w.δ).symm
  rw [eq'] at left
  have gg' := act_mono F m G (Nat.le_of_lt dg)
  exact ⟨by change _ < act F m T w.a; omega, kp.trans kr,
    congruent_trans (congruent_lower (congruent_symm tk) (by omega))
      (congruent_transport F m w.kz R)⟩

/-- Combined result for the smaller endpoint, without computing iterLine. -/
theorem belowXi (F : BinaryFamily) (m : Nat) (hm : 9 ≤ m) (hs : xi F m < m) :
    rho F m < xi F m ∧ ∃ w : Bridge F m,
      ∃ n, Lined F m w.a n w.u (rho F m) ∧ 8+n = iterLine 256 8 := by
  obtain ⟨lt,⟨w⟩⟩ := makeBridge F m hm (.inr hs)
  exact ⟨lt,w,bridgeLine w⟩

#print axioms headroom
#print axioms belowXi
end LaverLowerBounds.FiniteTable.ProofSize
