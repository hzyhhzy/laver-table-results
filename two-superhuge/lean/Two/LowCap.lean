import Two.LowBase

/- Algebraic check for the new entrance. The parameter N is J13(J13(2)).
   The A_17 projection J13(2)=16 is checked separately. -/
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option linter.unusedVariables false
namespace Q5Bounds.Q5.Lower.Two.Small
open Q5Bounds.FiniteTable Q5Bounds.FiniteTable.LowProducts
variable (F : BinaryFamily) (m : Nat)
local notation "f" => act F m
local notation "σ" => signature m
set_option quotPrecheck false
local infixl:70 " ⋆ " => (F m).mul
local infixl:65 " ⊚ " => (F m).comp

def inner := (F m).mul ((F m).mul 13 14) 12
def bound := act F m ((F m).mul (inner F m) 7) 6

private theorem application (R P i : Nat) {x y : Nat}
    (h : act F m R i = x) (k : act F m P i = y) :
    act F m ((F m).mul R P) x = act F m R y := by
  rw [←h,←k,act_application]


theorem entrance (h9 : 9 ≤ m) :
    σ (inner F m) = 2 ∧ f (inner F m) 2 = f 7 2 ∧
    f (inner F m) (f 7 2) = f 13 (f 13 2) ∧ f (inner F m ⋆ 7) (f 7 2) = f 13 (f 13 2) := by
  let d := getBase F m h9
  let X := 13 ⋆ 14
  let Q := inner F m
  have x4 : f X 4 = f 7 2 := (application F m 13 14 1 d.b1
    (act_from_low F m 14 1 240 4 h9 (v14_2 (F 9)) (by decide) (by decide))).trans d.b4
  have y : f 14 4 = f 13 2 := by
    have e := step F m 13 1 h9 (by decide)
    rw [d.b1, act_from_low F m 1 1 12 2 h9 (v1_2 (F 9)) (by decide) (by decide)] at e
    exact e
  have xa : f X (f 7 2) = f 13 (f 13 2) := application F m 13 14 4 d.b4 y
  have xs : σ X = 4 := by
    unfold X
    rw [signature_mul,signature_from_nine m 14 1 h9 (by decide) (by decide), d.b1]
  have x2 := fixes_below_signature F m X 2 (by omega)
  have q2 : f Q 2 = f 7 2 := (application F m X 12 2 x2 d.a2).trans x4
  have qa : f Q (f 7 2) = f 13 (f 13 2) := (application F m X 12 4 x4 d.a4).trans xa
  refine ⟨?_, q2, qa, ?_⟩
  · unfold inner
    rw [signature_mul,signature_from_nine m 12 2 h9 (by decide) (by decide)]
    exact x2
  · exact (application F m Q 7 2 q2 rfl).trans qa

theorem lower (h9 : 9 ≤ m) (live : f 13 (f 13 2) < m) : bound F m < f 13 (f 13 2) := by
  have h := (entrance F m h9).2.2.2
  rw [←h] at live ⊢
  exact act_strict_below_cap F m _ _ _ (by have := (getBase F m h9).mu; omega) live

structure Core (cut : Nat) where
  a : Nat
  δ : Nat
  b : Nat
  d : Nat
  ξ : Nat
  ν : Nat
  g : Nat
  h : Nat
  z : Nat
  e : Nat
  K : Nat
  X : Nat
  a2 : a = f 7 2
  sg : σ g = 0
  R : Nat
  lo : 9 ≤ a
  ad : a < δ
  db : δ < b
  bd : b < d
  dx : d < ξ
  xn : ξ < ν
  nc : ν < cut
  cm : cut < m
  g0 : f g 0 = 1
  g1 : f g 1 = a
  ga : f g a = b
  gg : g ⋆ g = h
  hg : h ⋆ g = z
  hs : σ h = 1
  z0 : f z 0 = a
  z1 : f z 1 = δ
  es : σ e = δ
  ed : f e δ = b
  eb : f e b = ξ
  eg2 : b < f e (f g 2)
  k0 : f K 0 = a
  k1 : f K 1 = b
  ka : f K a = ξ
  xx : f X ξ = ν
  sq : congruent m ν X (K ⊚ K)
  r0 : f R 0 = 1
  r1 : f R 1 = a
  r2 : ν < f R 2
  rn : f R ν < cut

/-- Retain the first live point of B at column 4, used to calibrate
the length of the proof independently of the chosen hierarchy. -/
theorem makeCoreAt (h9 : 9 ≤ m) (cut : bound F m < m) :
    ∃ p : Core F m (bound F m), p.ξ = f ((inner F m) ⋆ 7) 2 := by
  let d := getBase F m h9
  let Q := inner F m
  let B := Q ⋆ 7
  let ξ := f B 2
  change f B 6 < m at cut
  have b46 := act_strict_below_cap F m B 4 6 (by decide) cut
  have b4m : f B 4 < m := by omega
  have x4 : ξ < f B 4 := act_strict_below_cap F m B 2 4 (by decide) b4m
  have hx : ξ < m := by omega
  let e := (F m).mul B 1
  let g := (F m).mul Q 1
  let h := (F m).mul Q 2
  let z := (F m).mul Q 3
  let L := (F m).mul g 1
  let T := e ⋆ h
  let K := T ⋆ g
  let a := act F m 7 2
  let δ := act F m Q 3
  let b := act F m Q 4
  let φ := act F m g 2
  let ψ := act F m h 2
  let c := act F m e ψ
  let u := act F m e φ
  have lo : 9 ≤ a := d.mu
  obtain ⟨qs,q2,qa,ba⟩ := entrance F m h9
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
  have eb : act F m e b = ξ := application F m B 1 1 b1 j1
  have ed : act F m e δ = b := (application F m B 1 0 b0 j0).trans b1
  have bm : b < ξ := by rw [←b1]; exact act_strict_below_cap F m B 1 2 (by decide) hx
  have φb : φ < b := by rw [←ga]; exact act_strict_below_cap F m g 2 a (by omega) (by rw [ga];omega)
  have φm : φ < m := by omega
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
  have um : u < m := by
    have hu' := act_strict_below_cap F m e φ b φb (by rw [eb];omega)
    unfold u; omega
  have bc : b < c := by
    rw [←ed]; exact act_strict_below_cap F m e δ ψ dψ
      (Nat.lt_of_le_of_lt (act_mono F m e (Nat.le_of_lt ψφ)) um)
  have cu : c < u := act_strict_below_cap F m e ψ φ ψφ um
  have db : δ < b := by
    rw [←z1,←za]; exact act_strict_below_cap F m z 1 a (by omega) (by rw [za];omega)
  have ux : u ≤ ξ := by rw [←eb]; exact Nat.le_of_lt (act_strict_below_cap F m e φ b φb (by rw [eb];omega))
  have xt : ξ ≤ f Q a := by
    rw [qa,←ba]; exact act_mono F m B (by omega : 2 ≤ a)
  have e8 : congruent m (ξ) e ((F m).mul Q 8) := by
    have he := congruent_transport F m gj B
    dsimp [B,g] at he
    rw [←(F m).mul_distrib, mul_next_small F m 7 h9 (by decide)] at he
    exact congruent_symm he
  have eh : congruent m (ξ) e ((F m).mul z h) := by
    have he := congruent_transport F m d.eight Q
    rw [(F m).mul_distrib] at he
    exact congruent_trans e8 (congruent_lower he xt)
  have st : congruent m ξ T (Q ⋆ 10) := by
    have he := congruent_transport F m d.ten Q
    rw [(F m).mul_distrib] at he
    exact congruent_trans (congruent_mul F m e8 (congruent_refl _ _ h)) (congruent_symm (congruent_lower he xt))
  have k11 : congruent m ξ K ((F m).mul Q 11) := by
    have he := congruent_mul F m st (congruent_refl m ξ g)
    unfold g at he
    rw [←(F m).mul_distrib, mul_next_small F m 10 h9 (by decide)] at he
    exact he
  have ksq : congruent m ξ K ((F m).comp g g) := by
    have he := congruent_transport F m d.eleven Q
    rw [(F m).mul_comp] at he
    exact congruent_trans k11 (congruent_lower he xt)
  have k1 : act F m K 1 = b := by
    have he : act F m ((F m).comp g g) 1 = b := by rw [act_composition,g1,ga]
    exact (congruent_read F m (congruent_symm ksq) (Nat.lt_of_le_of_lt (Nat.le_of_eq he) (by omega))).symm.trans he
  have k0 : act F m K 0 = a := by
    have he : act F m ((F m).comp g g) 0 = a := by rw [act_composition,g0,g1]
    exact (congruent_read F m (congruent_symm ksq) (Nat.lt_of_le_of_lt (Nat.le_of_eq he) (by omega))).symm.trans he
  have zdu : act F m z δ < u := by
    have he : act F m e (act F m z 2) < u :=
      act_strict_below_cap F m e _ φ (by omega) um
    have he' := congruent_read F m eh (Nat.lt_of_lt_of_le he ux)
    rw [act_application] at he'
    rw [he'] at he
    exact Nat.lt_trans (act_strict_below_cap F m z δ ψ dψ (Nat.lt_trans he um)) he
  have ha : f h a = b := by
    rw [←gg,←g1,act_application,g1,ga]
  have ta : f T a = ξ := (application F m e h a ea ha).trans eb
  have t1 : f T 1 = a := (application F m e h 1 e1 h1).trans ea
  have t2 : f T 2 = c := application F m e h 2 (fixes_below_signature F m e 2 (by omega)) rfl
  have ka : f K a = ξ := (application F m T g 1 t1 g1).trans ta
  have k2 : f K 2 < ξ := by rw [←ka]; exact act_strict_below_cap F m K 2 a (by omega) (by rw [ka];omega)
  have φφ : f g φ = f K 2 := by
    have eq := congruent_read F m ksq k2
    rw [act_composition] at eq
    exact eq.symm
  have d8 : f g δ < ξ := by
    have hh := act_strict_below_cap F m g δ φ (by omega) (by rw [φφ];omega)
    omega
  have d58 : f z δ < f g δ := by
    rw [gd,zd]
    exact act_strict_below_cap F m Q 5 8 (by decide) (by rw [←gd]; omega)
  have bd : b < f z δ := by
    rw [←za]
    exact act_strict_below_cap F m z a δ ad (by omega)
  let X := T ⋆ (T ⋆ 1)
  let ν := f T c
  have xx : f X ξ = ν :=
    (application F m T (T ⋆ 1) a ta ((application F m T 1 1 t1 j1).trans t2))
  have hφ : f h φ = f K 2 := by rw [←gg]; exact (act_application F m g g 2).trans φφ
  have hψ := act_strict_below_cap F m h ψ φ ψφ (by rw [hφ];omega)
  have eξ : f e ξ = f B 4 := application F m B 1 2 rfl j2
  have n4 : ν < f B 4 := by
    change f (e ⋆ h) (f e ψ) < _
    rw [act_application,←eξ]
    exact act_strict_below_cap F m e _ _ (by omega) (by omega)
  have Xsq : congruent m ν X (K ⊚ K) := by
    have kk : congruent m c (T ⋆ 1) K := by rw [←t2]; exact congruent_transport F m (congruent_symm gj) T
    have k := congruent_transport F m (congruent_trans kk (congruent_lower ksq (by omega))) T
    rw [(F m).mul_comp] at k
    exact k
  have nav := act_strict_below_cap F m T a c (by omega) (by change ν < m;omega)
  have xn : ξ < ν := by rw [ta] at nav;exact nav

  have gs : σ g = 0 := by
    unfold g; rw [signature_mul,signature_from_nine m 1 0 h9 (by decide) (by decide),q0]
  let Y := B ⋆ 15
  let R := Y ⋆ g
  have sy : σ Y = δ := by
    unfold Y; rw [signature_mul,signature_from_nine m 15 0 h9 (by decide) (by decide),b0]
  have yd : f Y δ = f B 4 := application F m B 15 0 b0
    (act_from_low F m 15 0 16 4 h9 (v15_1 (F 9)) (by decide) (by decide))
  have yx : f Y ξ = f B 6 := application F m B 15 2 rfl
    (act_from_low F m 15 2 64 6 h9 (v15_4 (F 9)) (by decide) (by decide))
  have yf (i : Nat) (l : i < δ) := fixes_below_signature F m Y i (by omega)
  have r0 : f R 0 = 1 := (application F m Y g 0 (yf 0 (by omega)) g0).trans (yf 1 (by omega))
  have r1 : f R 1 = a := (application F m Y g 1 (yf 1 (by omega)) g1).trans (yf a ad)
  have r2 : f R 2 = f Y φ := application F m Y g 2 (yf 2 (by omega)) rfl
  have rd : f R (f B 4) = f Y (f g δ) := application F m Y g δ yd rfl
  have ry := strictLeft F m Y δ φ (by omega) (by omega)
  have r8 := act_strict_below_cap F m Y _ _ d8 (by omega)
  have rn := act_strict_below_cap F m R _ _ n4 (by omega)

  refine ⟨⟨a,δ,b,f z δ,ξ,ν,g,h,z,e,K,X,rfl,gs,R,lo,ad,db,bd,by omega,xn,?_,cut,
    g0,g1,ga,gg,hg,hs,z0,z1,es,ed,eb,?_,k0,k1,ka,xx,Xsq,
    r0,r1,by omega,?_⟩,rfl⟩
  · change ν < f B 6; omega
  · change b < u; omega
  · change f R ν < f B 6; omega

theorem makeCore (h9 : 9 ≤ m) (cut : bound F m < m) :
    Nonempty (Core F m (bound F m)) := by
  obtain ⟨p,_⟩ := makeCoreAt F m h9 cut
  exact ⟨p⟩

#print axioms makeCoreAt
#print axioms makeCore
end Q5Bounds.Q5.Lower.Two.Small
