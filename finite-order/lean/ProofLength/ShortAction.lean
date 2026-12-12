import ProofLength.Base

/-! The new point below xi. No unsaturated theta, unboundedness or I3 premise. -/
set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace LaverLowerBounds.FiniteTable.ProofSize
open LowProducts

variable (F : BinaryFamily) (m : Nat)

def xi := act F m ((F m).mul ((F m).mul 11 3) 7) 2

def rho :=
  let Q := (F m).mul 11 3
  let g := (F m).mul Q 1
  let e := (F m).mul ((F m).mul Q 7) 1
  let S := (F m).mul e ((F m).mul g 1)
  act F m S (act F m g 2)

/-- Output of the short-action calculation. -/
structure Bridge where
  a : Nat
  δ : Nat
  b : Nat
  c : Nat
  u : Nat
  g : Nat
  h : Nat
  z : Nat
  S : Nat
  H : Nat
  K : Nat
  ga : a = act F m 7 2
  lo : 9 ≤ a
  ad : a < δ
  db : δ < b
  bc : b < c
  cu : c < u
  ur : u < rho F m
  rm : rho F m < m
  gg : (F m).mul g g = h
  hg : (F m).mul h g = z
  Sg : (F m).mul S g = K
  g0 : act F m g 0 = 1
  g1 : act F m g 1 = a
  ga' : act F m g a = b
  hs : signature m h = 1
  h1 : act F m h 1 = a
  z0 : act F m z 0 = a
  z1 : act F m z 1 = δ
  za : act F m z a = b
  zd : act F m z δ < u
  zdg : act F m z δ < act F m g δ
  ss : signature m S = 1
  s1 : act F m S 1 = a
  sa : act F m S a = u
  h0' : act F m H 0 = a
  h1' : act F m H 1 = b
  ha' : act F m H a = c
  k0 : act F m K 0 = a
  k1 : act F m K 1 = b
  ka : act F m K a = u
  kc : act F m K c = rho F m
  kz : congruent m δ K z
  ksq : congruent m u K ((F m).comp g g)

theorem strictLeft (P x y : Nat) (h : x < y) (hx : act F m P x < m) :
    act F m P x < act F m P y := by
  by_cases hy : act F m P y < m
  · exact act_strict_below_cap F m P x y h hy
  · omega

theorem fixedPrefix (h9 : 9 ≤ m) :
    let Q := (F m).mul 11 3
    let B := (F m).mul Q 7
    signature m Q = 2 ∧ act F m Q 2 = act F m 7 2 ∧
    act F m Q (act F m 7 2) = act F m 11 4 ∧ act F m B (act F m 7 2) = act F m 11 4 := by
  let d := getBase F m h9
  have s := signature_from_nine m 3 0 h9 (by decide) (by decide)
  have j0 := act_from_low F m 3 0 4 2 h9 (v3_1 (F 9)) (by decide) (by decide)
  have j2 := act_from_low F m 3 2 464 4 h9 (v3_4 (F 9)) (by decide) (by decide)
  let Q := (F m).mul 11 3
  have q2 : act F m Q 2 = act F m 7 2 := by
    have a := act_application F m 11 3 0
    rw [d.k0,j0,d.k2] at a
    exact a
  have qa : act F m Q (act F m 7 2) = act F m 11 4 := by
    have a := act_application F m 11 3 2
    rw [d.k2,j2] at a
    exact a
  refine ⟨by rw [signature_mul,s,d.k0],q2,qa,?_⟩
  have b := act_application F m Q 7 2
  rw [q2,qa] at b
  exact b

theorem xi_below_theta (h9 : 9 ≤ m) (hθ : act F m 11 4 < m) :
    xi F m < act F m 11 4 := by
  have e := (fixedPrefix F m h9).2.2.2
  rw [←e] at hθ ⊢
  exact act_strict_below_cap F m _ _ _ (by have := (getBase F m h9).mu; omega) hθ

private theorem application (R P i : Nat) {x y : Nat}
    (h : act F m R i = x) (k : act F m P i = y) :
    act F m ((F m).mul R P) x = act F m R y := by
  rw [←h,←k,act_application]

/-- Inputs common to rho<m and xi<m, with no use of a total action. -/
theorem makeBridge (h9 : 9 ≤ m) (hyp : rho F m < m ∨ xi F m < m) :
    rho F m < xi F m ∧ Nonempty (Bridge F m) := by
  let d := getBase F m h9
  let Q := (F m).mul 11 3
  let B := (F m).mul Q 7
  let e := (F m).mul B 1
  let g := (F m).mul Q 1
  let h := (F m).mul Q 2
  let z := (F m).mul Q 3
  let L := (F m).mul g 1
  let S := (F m).mul e L
  let K := (F m).mul S g
  let H := (F m).mul S 1
  let a := act F m 7 2
  let δ := act F m Q 3
  let b := act F m Q 4
  let φ := act F m g 2
  let ψ := act F m h 2
  let c := act F m e ψ
  let u := act F m e φ
  have lo : 9 ≤ a := d.mu
  obtain ⟨qs,q2,qa,ba⟩ := fixedPrefix F m h9
  have q0 := fixes_below_signature F m Q 0 (by rw [qs]; decide)
  have q1 := fixes_below_signature F m Q 1 (by rw [qs]; decide)
  have b0 : act F m B 0 = δ :=
    application F m Q 7 0 q0 (act_from_low F m 7 0 8 3 h9 (v7_1 (F 9)) (by decide) (by decide))
  have b1 : act F m B 1 = b :=
    application F m Q 7 1 q1 (act_from_low F m 7 1 496 4 h9 (v7_2 (F 9)) (by decide) (by decide))
  have j0 := act_from_low F m 1 0 2 1 h9 (v1_1 (F 9)) (by decide) (by decide)
  have j1 := act_from_low F m 1 1 12 2 h9 (v1_2 (F 9)) (by decide) (by decide)
  have j2 := act_from_low F m 1 2 240 4 h9 (v1_4 (F 9)) (by decide) (by decide)
  have j3 := act_from_low F m 1 3 256 8 h9 (v1_8 (F 9)) (by decide) (by decide)
  have g0 : act F m g 0 = 1 := (application F m Q 1 0 q0 j0).trans q1
  have g1 : act F m g 1 = a := (application F m Q 1 1 q1 j1).trans q2
  have ga : act F m g a = b := application F m Q 1 2 q2 j2
  have gd : act F m g δ = act F m Q 8 := application F m Q 1 3 rfl j3
  have hs : signature m h = 1 := by
    dsimp [h]; rw [signature_mul,signature_from_nine m 2 1 h9 (by decide) (by decide),q1]
  have h1 : act F m h 1 = a :=
    (application F m Q 2 1 q1 (act_from_low F m 2 1 12 2 h9 (v2_2 (F 9)) (by decide) (by decide))).trans q2
  have n1 := mul_next_small F m 1 h9 (by decide)
  have n2 := mul_next_small F m 2 h9 (by decide)
  have gg : (F m).mul g g = h := by dsimp [g,h]; rw [←(F m).mul_distrib,n1]
  have hg : (F m).mul h g = z := by dsimp [h,g,z]; rw [←(F m).mul_distrib,n2]
  have z0 : act F m z 0 = a :=
    (application F m Q 3 0 q0 (act_from_low F m 3 0 4 2 h9 (v3_1 (F 9)) (by decide) (by decide))).trans q2
  have z1 : act F m z 1 = δ :=
    application F m Q 3 1 q1 (act_from_low F m 3 1 8 3 h9 (v3_2 (F 9)) (by decide) (by decide))
  have za : act F m z a = b :=
    application F m Q 3 2 q2 (act_from_low F m 3 2 464 4 h9 (v3_4 (F 9)) (by decide) (by decide))
  have zd : act F m z δ = act F m Q 5 := application F m Q 3 3 rfl (lowThree F m h9)
  have L1 : act F m L 1 = a := (application F m g 1 0 g0 j0).trans g1
  have La : act F m L a = φ := application F m g 1 1 g1 j1
  have Lφ : act F m L φ = act F m g 4 := application F m g 1 2 rfl j2
  have eb : act F m e b = xi F m := application F m B 1 1 b1 j1
  have ed : act F m e δ = b := (application F m B 1 0 b0 j0).trans b1
  have φm : φ < m := by
    rcases hyp with hr|hx
    · exact Nat.lt_of_le_of_lt (le_act F m S φ (act_le F m g 2)) hr
    · have bm : b < m := by rw [←b1];exact Nat.lt_of_le_of_lt (act_mono F m B (by decide : 1 ≤ 2)) hx
      have ga' : act F m g a < m := Nat.lt_of_le_of_lt (Nat.le_of_eq ga) bm
      exact Nat.lt_trans (act_strict_below_cap F m g 2 a (by omega) ga') ga'
  have ad : a < δ := by
    have am := Nat.lt_of_le_of_lt (act_mono F m g (by decide : 1 ≤ 2)) φm
    rw [g1] at am
    change act F m Q 2 = a at q2
    rw [←q2] at am ⊢
    exact strictLeft F m Q 2 3 (by decide) am
  have gj : congruent m 2 g 1 := by rw [←qs]; exact app_critical F m Q 1
  have hl : congruent m φ h L := by rw [←gg]; exact congruent_transport F m gj g
  have L2 : act F m L 2 = ψ := congruent_read F m (congruent_symm hl)
    (by rw [←La]; exact act_strict_below_cap F m L 2 a (by omega) (by rwa [La]))
  have ψφ : ψ < φ := by
    rw [←L2,←La]; exact act_strict_below_cap F m L 2 a (by omega) (by rwa [La])
  have zt : congruent m ψ z ((F m).mul L 1) := by
    rw [←hg]
    exact congruent_trans (congruent_lower (congruent_mul F m hl (congruent_refl m φ g)) (Nat.le_of_lt ψφ))
      (by rw [←L2]; exact congruent_transport F m gj L)
  have z2 : act F m z 2 < ψ := by
    have eq : act F m ((F m).mul L 1) a = ψ := (application F m L 1 1 L1 j1).trans L2
    have ht := act_strict_below_cap F m ((F m).mul L 1) 2 a (by omega) (by rw [eq];omega)
    rw [eq] at ht
    rw [←congruent_read F m (congruent_symm zt) ht]
    exact ht
  have dψ : δ < ψ := by
    have he := act_strict_below_cap F m z 1 2 (by decide) (by omega)
    omega
  have es : signature m e = δ := by
    dsimp [e]; rw [signature_mul,signature_from_nine m 1 0 h9 (by decide) (by decide),b0]
  have ea := fixes_below_signature F m e a (by rw [es];exact ad)
  have e1 := fixes_below_signature F m e 1 (by rw [es];omega)
  have s1 : act F m S 1 = a := (application F m e L 1 e1 L1).trans ea
  have sa : act F m S a = u := application F m e L a ea La
  have sc : act F m S 2 = c :=
    application F m e L 2 (fixes_below_signature F m e 2 (by rw [es];omega)) L2
  have su : act F m S u = act F m e (act F m g 4) := application F m e L φ rfl Lφ
  have aφ : a < φ := by omega
  have um : u < m := by
    rcases hyp with hr|hx
    · exact Nat.lt_of_le_of_lt (by rw [←sa];exact act_mono F m S (Nat.le_of_lt aφ)) hr
    · have φb : φ < b := by rw [←ga]; exact strictLeft F m g 2 a (by omega) φm
      rw [←eb] at hx
      exact Nat.lt_trans (act_strict_below_cap F m e φ b φb hx) hx
  have bc : b < c := by
    rw [←ed]; exact act_strict_below_cap F m e δ ψ dψ
      (Nat.lt_of_le_of_lt (act_mono F m e (Nat.le_of_lt ψφ)) um)
  have cu : c < u := act_strict_below_cap F m e ψ φ ψφ um
  have db : δ < b := by
    rw [←z1,←za]; exact act_strict_below_cap F m z 1 a (by omega) (by rw [za];omega)
  have ru : rho F m < xi F m := by
    by_cases hx : xi F m < m
    · have hφu := le_act F m e φ (Nat.le_of_lt φm)
      have g4b := act_strict_below_cap F m g 4 a (by omega) (by rw [ga];omega)
      rw [ga] at g4b
      rw [←eb] at hx ⊢
      exact Nat.lt_of_le_of_lt (Nat.le_trans (act_mono F m S hφu) (Nat.le_of_eq su))
        (act_strict_below_cap F m e _ _ g4b hx)
    · omega
  have rm := Nat.lt_of_lt_of_le ru (act_le F m B 2)
  have ur : u < rho F m := by
    rw [←sa]; exact act_strict_below_cap F m S a φ aφ rm
  have ux := Nat.le_of_lt (Nat.lt_trans ur ru)
  have xt : xi F m ≤ act F m Q a := by
    change act F m Q a = _ at qa
    rw [qa,←ba]; exact act_mono F m B (by omega : 2 ≤ a)
  have e8 : congruent m (xi F m) e ((F m).mul Q 8) := by
    have he := congruent_transport F m gj B
    dsimp [B,g] at he
    rw [←(F m).mul_distrib, mul_next_small F m 7 h9 (by decide)] at he
    exact congruent_symm he
  have eh : congruent m (xi F m) e ((F m).mul z h) := by
    have he := congruent_transport F m d.eight Q
    rw [(F m).mul_distrib] at he
    exact congruent_trans e8 (congruent_lower he xt)
  have st : congruent m u S ((F m).mul Q 10) := by
    have he := congruent_transport F m d.ten Q
    rw [(F m).mul_distrib] at he
    exact congruent_trans (congruent_transport F m (congruent_symm hl) e)
      (congruent_trans (congruent_mul F m (congruent_lower e8 ux) (congruent_refl _ _ h))
        (congruent_symm (congruent_lower he (Nat.le_trans ux xt))))
  have k11 : congruent m u K ((F m).mul Q 11) := by
    have he := congruent_mul F m st (congruent_refl m u g)
    unfold g at he
    rw [←(F m).mul_distrib, mul_next_small F m 10 h9 (by decide)] at he
    exact he
  have ksq : congruent m u K ((F m).comp g g) := by
    have he := congruent_transport F m d.eleven Q
    rw [(F m).mul_comp] at he
    exact congruent_trans k11 (congruent_lower he (Nat.le_trans ux xt))
  have kz : congruent m δ K z := by
    have he : congruent m 3 11 3 := by unfold congruent; rw [Nat.min_eq_left (by omega : 3 ≤ m)]
    exact congruent_trans (congruent_lower k11 (by omega)) (congruent_transport F m he Q)
  have k1 : act F m K 1 = b := by
    have he : act F m ((F m).comp g g) 1 = b := by rw [act_composition,g1,ga]
    exact (congruent_read F m (congruent_symm ksq) (Nat.lt_of_le_of_lt (Nat.le_of_eq he) (by omega))).symm.trans he
  have k0 : act F m K 0 = a := by
    have he : act F m ((F m).comp g g) 0 = a := by rw [act_composition,g0,g1]
    exact (congruent_read F m (congruent_symm ksq) (Nat.lt_of_le_of_lt (Nat.le_of_eq he) (by omega))).symm.trans he
  have ka : act F m K a = u := (application F m S g 1 s1 g1).trans sa
  have kc : act F m K c = rho F m := application F m S g 2 sc rfl
  have kh : congruent m c K H := by rw [←sc];exact congruent_transport F m gj S
  have hh0 : act F m H 0 = a := (congruent_read F m kh (Nat.lt_of_le_of_lt (Nat.le_of_eq k0) (by omega))).symm.trans k0
  have hh1 : act F m H 1 = b := (congruent_read F m kh (Nat.lt_of_le_of_lt (Nat.le_of_eq k1) bc)).symm.trans k1
  have ha : act F m H a = c := (application F m S 1 1 s1 j1).trans sc
  have sl : signature m L = 1 := by
    dsimp [L]; rw [signature_mul,signature_from_nine m 1 0 h9 (by decide) (by decide),g0]
  have ss : signature m S = 1 := by dsimp [S]; rw [signature_mul,sl,e1]
  have zdu : act F m z δ < u := by
    have he : act F m e (act F m z 2) < u :=
      act_strict_below_cap F m e _ φ (by omega) um
    have he' := congruent_read F m eh (Nat.lt_of_lt_of_le he ux)
    rw [act_application] at he'
    rw [he'] at he
    exact Nat.lt_trans (act_strict_below_cap F m z δ ψ dψ (Nat.lt_trans he um)) he
  have zdg : act F m z δ < act F m g δ := by
    rw [gd,zd]
    exact strictLeft F m Q 5 8 (by decide) (by rw [←zd];omega)
  exact ⟨ru,⟨⟨a,δ,b,c,u,g,h,z,S,H,K,rfl,lo,ad,db,bc,cu,ur,rm,gg,hg,rfl,g0,g1,ga,hs,h1,
    z0,z1,za,zdu,zdg,ss,s1,sa,hh0,hh1,ha,k0,k1,ka,kc,kz,ksq⟩⟩⟩

#print axioms makeBridge
end LaverLowerBounds.FiniteTable.ProofSize
