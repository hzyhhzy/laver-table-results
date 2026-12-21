import Two.SmallScale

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

variable (p : Core F m cut)

structure Relays (V L k : Nat) : Prop where
  bk : p.b < k
  kx : k < p.ξ
  s : σ V = 1
  v1 : f V 1 = p.b
  vb : f V p.b = k
  l0 : f L 0 = p.b
  l1 : f L 1 = k
  la : f L p.a = p.ξ

theorem Core.relays : ∃ V L k, Relays p V L k := by
  let U := p.K ⋆ p.g
  let W := U ⋆ p.g
  let V := W ⋆ p.g
  let k := f W p.a
  have su : σ U = p.a := by unfold U; rw [signature_mul,p.sg,p.k0]
  have ua : f U p.a = p.b := (application_at F m _ _ p.k0 p.g0).trans p.k1
  have ub : f U p.b = p.ξ := (application_at F m _ _ p.k1 p.g1).trans p.ka
  have lo := p.lo
  have ab := p.ad.trans p.db
  have uf := fun (i : Nat) (hi : i < p.a) =>
    fixes_below_signature F m U i (hi.trans_eq su.symm)
  have w0 : f W 0 = 1 := (application_at F m _ _ (uf 0 (by omega)) p.g0).trans (uf 1 (by omega))
  have w1 : f W 1 = p.b := (application_at F m _ _ (uf 1 (by omega)) p.g1).trans ua
  have wb : f W p.b = p.ξ := (application_at F m _ _ ua p.ga).trans ub
  have kx : k < p.ξ := (act_strict_below_cap F m W _ _ ab (wb.trans_lt (p.xn.trans p.live))).trans_eq wb
  have bk : p.b < k := w1.symm.trans_lt
    (act_strict_below_cap F m W _ _ (by omega) (kx.trans (p.xn.trans p.live)))
  have sv : σ V = 1 := by unfold V; rw [signature_mul,p.sg,w0]
  have v1 : f V 1 = p.b := (application_at F m _ _ w0 p.g0).trans w1
  have vb : f V p.b = k := application_at F m _ _ w1 p.g1
  have vk : f V k = p.ξ := (application_at F m W p.g rfl p.ga).trans wb
  refine ⟨V,V ⊚ W,k,bk,kx,sv,v1,vb,?_,?_,?_⟩
  · rw [act_composition,w0,v1]
  · rw [act_composition,w1,vb]
  · rw [act_composition]; exact vk

variable {V L k : Nat}

theorem dual (h : Relays p V L k) (H b : Nat)
    (zero : f H 0 = 0) (room : f H p.ν < m) (gap : b < f H p.a)
    (compress : ∀ x, x < f H 1 → f (H ⋆ p.g) x < b) :
    let P := H ⋆ p.g
    let Y := H ⋆ p.K
    let U := H ⋆ V
    let G := Y ⋆ (Y ⋆ U)
    let Z := (H ⋆ p.X) ⊚ (H ⋆ L)
    let r := f Y (f Y (f H 1))
    σ G = r ∧ f G r = f Z 0 ∧ f Y r = f Z 0 ∧ f Z (f H p.a) = f H p.ν ∧
    ∀ x, x < f H 1 →
      f (G ⋆ Y) (f Z x) = f G (f Z x) ∧
      f (G ⋆ G) (f Z x) = f G (f Z x) ∧
      f G (f Z x) = f Z (f P x) ∧ f G (f Z x) < f Z b ∧
      (∃ a, f G a = f Z x ∧ f Y a = f Z x) := by
  intro P Y U G Z r
  let M := H ⋆ L
  have l0 := h.l0
  have l1 := h.l1
  have l2 := h.la
  have bk := h.bk
  have kx := h.kx
  have xν := p.xn
  have lo := p.lo
  have ax := p.big
  have j0 := act_from_low F m 1 0 2 1 p.m9 (LowProducts.v1_1 (F 9)) (by decide) (by decide)
  have below := p.live
  have e4 := boundary (i:=p.b) (by omega) j0
  have e16 := boundary (i:=k) (by omega) j0
  have cap (i : Nat) (hi : i ≤ p.ν) := Nat.lt_of_le_of_lt (act_mono F m H hi) room
  have pos := act_strict_below_cap F m H 1 p.a (by omega) (cap p.a (by omega))
  have z2 : f Z (f H p.a) = f H p.ν := by
    unfold Z
    rw [act_composition,act_application,l2,act_application,p.xx]
  have live : f Z (f H p.a) < m := by omega
  have zz (x : Nat) (hx : x < f H p.a) : f Z x = f Y (f Y (f M x)) := by
    have hlt := act_strict_below_cap F m Z x _ hx live
    rw [z2] at hlt
    have same := congruent_transport F m p.sq H
    rw [(F m).mul_comp] at same
    unfold Z at hlt ⊢
    rw [act_composition] at hlt ⊢
    rw [congruent_read F m same hlt,act_composition]
  have gr (x : Nat) : f G (f Y (f Y x)) = f Y (f Y (f U x)) := by
    unfold G
    rw [act_application,act_application]
  have m0 : f M 0 = f H p.b := by
    have a := act_application F m H L 0
    rw [zero,l0] at a
    exact a
  have z0 := zz 0 (by omega)
  rw [m0] at z0
  have yt : f Y (f H 1) = f H p.b := by unfold Y; rw [act_application,p.k1]
  have ut : f U (f H 1) = f H p.b := by unfold U; rw [act_application,h.v1]
  refine ⟨?_,?_,?_,z2,?_⟩
  · unfold G U r
    rw [signature_mul,signature_mul,signature_mul,h.s]
  · unfold r
    rw [gr,ut,z0]
  · unfold r
    rw [yt,z0]
  intro x hx
  have a : f M x = f U (f P x) := by
    have j := low (a:=L) (b:=V ⊚ p.g) (by omega) l0
      (by rw [act_composition,p.g0,h.v1]) e4 (cap (p.b+1) (by omega)) hx
    rw [(F m).mul_comp,act_composition] at j
    exact j
  have b' : f M x = f Y (f P x) := by
    have j := low (a:=L) (b:=p.K ⊚ p.g) (by omega) l0
      (by rw [act_composition,p.g0,p.k1]) e4 (cap (p.b+1) (by omega)) hx
    rw [(F m).mul_comp,act_composition] at j
    exact j
  have c : f U (f M x) = f M (f P x) := by
    have j := low (i:=k) (a:=V ⊚ L) (b:=L ⊚ p.g) (by omega)
      (by rw [act_composition,l0,h.vb]) (by rw [act_composition,p.g0,l1])
      e16 (cap (k+1) (by omega)) hx
    rw [(F m).mul_comp,(F m).mul_comp,act_composition,act_composition] at j
    exact j
  let d := f Y (f Y (f P x))
  have gd : f G d = f Z x := by
    unfold d
    rw [gr,←a,zz x (by omega)]
  have yd : f Y d = f Z x := by
    unfold d
    rw [←b',zz x (by omega)]
  have lt : f P x < b := compress x hx
  have gz : f G (f Z x) = f Z (f P x) := by
    rw [zz x (by omega),gr,c,zz _ (by omega)]
  refine ⟨?_,?_,gz,?_,d,gd,yd⟩
  · have t := act_application F m G Y d
    rwa [gd,yd] at t
  · have t := act_application F m G G d
    rwa [gd] at t
  · rw [gz]
    exact act_strict_below_cap F m Z _ _ lt
      (Nat.lt_trans (act_strict_below_cap F m Z _ _ gap live) live)


end Q5Bounds.Q5.Lower.Two.Small
