import ThirdDiagram
/-! The budget row need only cross G²(r), at an arbitrary input k. -/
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

theorem headAt {k : Nat} (pos : 0 < k) (small : k ≤ m) : f (2^k-1) 0 = k := by
  exact (LaverWA0.MoveExactCutoffAction.exactHit F pos small).2

theorem lowLe {a b H i j : Nat} (one : f 1 0 = 1)
    (h0 : f H 0 = 0) (pos : 0 < i) (a0 : f a 0 = i) (b0 : f b 0 = j) (le : i ≤ j)
    (small : j+1 < m) (live : f H (j+1) < m)
    {x : Nat} (hx : x < f H 1) : f (H ⋆ a) x ≤ f (H ⋆ b) x := by
  rcases Nat.eq_or_lt_of_le le with eq|lt
  · exact le_of_eq (low small (a0.trans eq) b0 (boundary small.le one) live hx)
  have top := Nat.lt_of_le_of_lt (act_mono F m H (by omega : i+1 ≤ j+1)) live
  have hi : i+1 < m := by omega
  have loJ : f H j < m := Nat.lt_of_le_of_lt (act_mono F m H (by omega : j ≤ j+1)) live
  have head : f (H ⋆ b) (f H 0) = f H j := by rw [act_application,b0]
  rw [low hi a0 (headAt (by omega : 0 < i) (by omega)) (boundary hi.le one) top hx]
  have cap := act_application F m H (2^i-1) 1
  rw [boundary hi.le one] at cap
  have ub := (act_strict_below_cap F m (H ⋆ (2^i-1)) x _ hx (cap.trans_lt top)).trans_eq cap
  have left := act_mono F m H (by omega : i+1 ≤ j)
  have right : f H j ≤ f (H ⋆ b) x := by
    rw [←head]
    exact act_mono F m _ (by omega)
  omega

theorem splitFlexible {A B a b c d k ν : Nat}
    (gen : f 1 0 = 1) (_kp : 0 < k) (km : k+1 < m)
    (a0 : f A 0 = 0) (a1 : f A 1 = a) (a2 : f A (k+1) = b)
    (sm : b < m) (ab : a < b) (ac : f A ν < c) (bs : σ B = b) (bc : f B b = c)
    (bd : f B c = d) (dm : d < m) :
    let H := B ⊚ A
    f H 0 = 0 ∧ f H 1 = a ∧ f H (k+1) = c ∧ f H ν < d ∧
    ∀ x, x < a → f (H ⋆ (2^k-1)) x < b := by
  intro H
  have g := act_strict_below_cap F m B _ _ ac (by omega)
  have j : f (A ⋆ (2^k-1)) a = b := by
    rw [←a1,act_application,boundary km.le gen,a2]
  unfold H
  rw [act_composition, act_composition,act_composition,act_composition,a0,a1,a2,bc,(F m).comp_mul]
  refine ⟨fixes_below_signature F m B _ (by omega),fixes_below_signature F m B _ (by omega),
    rfl,by omega,?_⟩
  intro x hx
  have u := act_strict_below_cap F m (A ⋆ (2^k-1)) x _ hx (j.trans_lt sm)
  have h := act_application F m B (A ⋆ (2^k-1)) x
  rw [fixes_below_signature F m B x (by omega),
    fixes_below_signature F m B _ (by omega : f (A ⋆ (2^k-1)) x < σ B)] at h
  omega

theorem alignFlexible {J G H r D M k b : Nat}
    (gen : f 1 0 = 1) (hz : f H 0 = 0) (pos : 0 < k)
    (small : k+1 < m) (jp : f J r = D) (gp : f G r = D)
    (large : 0 < D) (m0 : f M 0 = D) (cross : f G D ≤ f M k)
    (paid : f M (k+1) < m) (room : f H (f M (k+1)) < m)
    (split : b < f H (k+1))
    (short : ∀ x, x < f H 1 → f (H ⋆ (2^k-1)) x < b) :
    let U := H ⋆ J
    let V := H ⋆ G
    let Z := H ⋆ M
    ∀ x, x < f H 1 →
      f (V ⋆ U) (f Z x) = f V (f Z x) ∧
      f (V ⋆ V) (f Z x) = f V (f Z x) ∧
      f V (f Z x) < f Z b := by
  intro U V Z x hx
  have lt := act_strict_below_cap F m M k _ (Nat.lt_succ_self k) paid
  have up : f M k + 1 ≤ f M (k+1) := lt
  have live := Nat.lt_of_le_of_lt (act_mono F m H up) room
  have cap : f H (f G D + 1) < m :=
    Nat.lt_of_le_of_lt (act_mono F m H (Nat.succ_le_succ cross)) live
  have pq : f G D + 1 < m := by omega
  have v0 : f (G ⊚ M) 0 = f G D := by rw [act_composition,m0]
  have same (X : Nat) (p : f X r = D) :
      f (V ⋆ (H ⋆ X)) (f Z x) = f V (f Z x) := by
    have v1 : f ((G ⋆ X) ⊚ M) 0 = f G D := by
      rw [act_composition,m0,←gp,act_application,p,gp]
    have eqn := low pq v1 v0 (boundary pq.le gen) cap hx
    rw [(F m).mul_comp,(F m).mul_comp,(F m).mul_distrib,
        act_composition,act_composition] at eqn
    exact eqn
  refine ⟨same J jp,same G gp,?_⟩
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


theorem gridFlexible {u : Nat → Nat} {s n R C k M r D Y₀ G₀ l : Nat}
    (gen : f 1 0 = 1) (lo : 2 ≤ s) (hi : s < n)
    (ysig : σ Y₀ = 0) (lp : 0 < l) (lb : l < f Y₀ 0)
    (defr : f Y₀ (f Y₀ (f Y₀ l)) = r)
    (gsig : σ G₀ = r) (jump : f G₀ r = D) (hit : f Y₀ r = D)
    (dp : 0 < D) (kp : 0 < k) (m0 : f M 0 = D)
    (cross : f G₀ D ≤ f M k)
    (r0 : f R 0 = 1) (r1 : f R 1 = k+1) (r2 : f M (k+1) < f R 2)
    (c0 : f C 0 = 1) (c1 : f C 1 = k+1) (gap : f C (k+1) < f R 2)
    (g : GridSeed F m (n+4) u) (rcap : f R (u (n+4)) < m) : Diagram3 F m n s := by
  let t := fun i => if i = 0 then 0 else f R (u (i-1))
  have gt : Grid F m (n+4+1) t := g.pushGrid R C r0 c0 (c1.trans r1.symm)
    (by rw [r1];exact gap) rcap
  have inc (i j : Nat) (ij : i < j) (jn : j ≤ n+4) : t i < t j :=
    gt.strict ij (by omega)
  have tm (i : Nat) (h : i ≤ n+4) : t i < m := gt.live (by omega)
  have t0 : t 0 = 0 := rfl
  have tr : ∀ i, i ≤ n+3 → t (i+1) = f R (u i) := by intro i _; simp [t]
  obtain ⟨I,i0,i1,i2⟩ := g.interp (j:=s-1) (k:=s) (by omega) (by omega)
  obtain ⟨e,es,e1,e2,_⟩ := g.four (i:=s) (j:=n+1) (k:=n+2) (l:=n+3) (by omega)
    (by omega) (by omega) (by omega)
  let A := R ⋆ I
  let B := R ⋆ e
  have a0 : f A 0 = 0 := by
    apply fixes_below_signature
    unfold A
    rw [signature_mul]
    have q := act_mono F m R (Nat.zero_le (σ I))
    omega
  have a1 : f A 1 = t s := by
    have w := act_application F m R I 0
    rw [r0,i0,←tr (s-1) (by omega),Nat.sub_add_cancel (by omega : 1 ≤ s)] at w
    exact w
  have a2 : f A (k+1) = t (s+1) := by
    have w := act_application F m R I 1
    rw [r1,i1,←tr s (by omega)] at w
    exact w
  have ac : f A (f M (k+1)) < t (n+2) := by
    have ucap := tm (s+2) (by omega)
    have l := inc (s+2) (n+2) (by omega) (by omega)
    rw [tr (s+1) (by omega)] at ucap l
    have sm := act_strict_below_cap F m R _ _ i2 ucap
    have sm' : f A (f R 2) = f R (f I 2) := act_application ..
    exact Nat.lt_trans (act_strict_below_cap F m A _ _ r2 (by omega)) (by omega)
  have bs : σ B = t (s+1) := by unfold B;rw [signature_mul,es,tr s (by omega)]
  have bc : f B (t (s+1)) = t (n+2) := by
    unfold B
    rw [tr s (by omega),tr (n+1) (by omega),act_application,e1]
  have bd : f B (t (n+2)) = t (n+3) := by
    unfold B
    rw [tr (n+1) (by omega),tr (n+2) (by omega),act_application,e2]
  let H := B ⊚ A
  have paid : f M (k+1) < m := r2.trans_le (act_le ..)
  have km : k+1 < m := by
    have sm := tm 1 (by omega)
    by_contra! hh
    have h1 : f R 1 ≤ m := act_le ..
    have bad := r2.trans_le (act_le ..)
    have e : k+1 = m := by omega
    rw [e] at bad
    exact (Nat.not_le_of_lt bad) (le_act F m M m le_rfl)
  obtain ⟨hz,h1,h2,hv,short⟩ := splitFlexible gen kp km a0 a1 a2 (tm _ (by omega))
    (inc _ _ (by omega) (by omega)) ac bs bc bd (tm _ (by omega))
  have room : f H (f M (k+1)) < m := Nat.lt_trans hv (tm _ (by omega))
  have htwo : f H (k+1) = t (n+2) := h2
  have hone : f H 1 = t s := h1
  let Y := H ⋆ Y₀
  let G := H ⋆ G₀
  let Z := H ⋆ M
  let r' := f Y (f Y (f Y (f H l)))
  have dr : r' = f H r := by unfold r' Y;rw [act_application,act_application,act_application,defr]
  have gs : σ G = r' := by unfold G; rw [signature_mul,gsig,dr]
  have z0 : f Z 0 = f H D := (application_at F m H M hz m0)
  have gr : f G r' = f Z 0 := by unfold G;rw [dr,act_application,jump,z0]
  have yr : f Y r' = f Z 0 := by unfold Y;rw [dr,act_application,hit,z0]
  let z (i : Nat) := f Z (t (skip s i))
  have below : t (s+1) < f H (k+1) := by rw [htwo]; exact inc _ _ (by omega) (by omega)
  have common := alignFlexible gen hz kp km hit jump dp m0 cross paid room below (by rw [hone];exact short)
  have top : f Z (f H (k+1)) < m := by unfold Z; rw [act_application]; exact room
  have lift (i : Nat) (l : i ≤ n+1) : f Z (t i) < m := by
    have v : t i < f H (k+1) := by rw [htwo];exact inc _ _ (by omega) (by omega)
    exact Nat.lt_trans (act_strict_below_cap F m Z _ _ v top) top
  have start : z 0 = f Z 0 := by unfold z skip;rw [if_pos (by omega : 0 < s),t0]
  have sel (i j : Nat) (lt : i < j) : skip s i < skip s j := by
    unfold skip;split <;> split <;> omega
  have last (i : Nat) (a : i ≤ n) : skip s i ≤ n+1 := by unfold skip;split <;> omega
  have zfour : Four F m n z := by
    intro i j k l ij jk kl ln
    obtain ⟨a,sa,x,y,w⟩ := gt.four (sel _ _ ij) (sel _ _ jk) (sel _ _ kl) ((last _ ln).trans (by omega))
    unfold z
    exact ⟨Z ⋆ a,by rw [signature_mul,sa],by rw [act_application,x],
      by rw [act_application,y],by rw [act_application,w]⟩
  have cy : f Y r' = f Z 0 := yr
  have full : f Y r' < m := by
    rw [cy,←start]
    exact lift _ (last 0 (Nat.zero_le _))
  have sy : σ Y = 0 := by unfold Y;rw [signature_mul,ysig,hz]
  have y0 : f Y 0 = f H (f Y₀ 0) := by
    have hh := act_application F m H Y₀ 0
    rw [hz] at hh
    exact hh
  have init : f Y 0 < m := Nat.lt_of_le_of_lt (act_mono F m Y (Nat.zero_le r')) full
  have lo' : f H l < f Y 0 := by
    rw [y0] at init ⊢; exact act_strict_below_cap F m H _ _ lb init
  have pos : 0 < f H l := hz ▸ act_strict_below_cap F m H _ _ lp (lo'.trans init)
  obtain ⟨a1,a2',a3,a4,a5,a6⟩ := interleave pos lo' full
  refine ⟨z,f H l,f Y 0,f Y (f H l),f Y (f Y 0),f Y (f Y (f H l)),
    f Y (f Y (f Y 0)),r',Y,G,⟨?_,lift _ (last _ (Nat.le_refl _)),fun {i j k t} => zfour i j k t⟩,pos,lo',a1,a2',a3,
    a4,a5,?_,sy,rfl,rfl,rfl,rfl,rfl,rfl,gs,?_,?_,?_⟩
  · intro i j ij jl
    exact act_strict_below_cap F m Z _ _ (inc _ _ (sel _ _ ij) (by have := last _ jl;omega))
      (lift _ (last _ jl))
  · rw [start,←cy]
    exact a6
  · rw [start];exact gr
  · rw [start];exact yr
  · intro i lowI
    obtain ⟨first,second,lt⟩ := common (t i)
      (by rw [hone]; exact inc _ _ lowI (by omega))
    unfold z skip
    rw [if_pos lowI,if_neg (Nat.lt_irrefl s)]
    exact ⟨first,second,lt⟩

#print axioms gridFlexible
end Q5Bounds.Q5.Lower.Third
