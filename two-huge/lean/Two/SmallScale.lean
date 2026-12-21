import Two.SmallLine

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
def mid := f p.K p.b
def upper := f p.K p.ξ
def last := f p.K (mid p)

include p

theorem Core.ks : σ p.K = 0 := by
  by_contra nh
  have := fixes_below_signature F m p.K 0 (by omega)
  have := p.k0
  have := p.lo
  omega

theorem Core.closure (i : Nat) (hi : i < p.ξ) : f p.K (f p.K i) < p.ν := by
  have lt := act_strict_below_cap F m p.X _ _ hi (by rw [p.xx]; exact p.live)
  rw [p.xx] at lt
  rwa [congruent_read F m p.sq lt,act_composition] at lt

theorem Core.lastν : last p < p.ν := p.closure _ p.bx

theorem Core.bounds : p.ξ < mid p ∧ mid p < upper p ∧ upper p < last p := by
  have lo := p.ad.trans p.db
  have u := p.closure _ p.big
  rw [p.ka] at u
  have mU := u.trans p.live
  have t := act_strict_below_cap F m p.K p.b p.ξ p.bx mU
  have q := act_strict_below_cap F m p.K p.a p.b lo (t.trans mU)
  rw [p.ka] at q
  exact ⟨q,t,act_strict_below_cap F m p.K _ _ q (p.lastν.trans p.live)⟩

theorem Core.midM : mid p < m :=
    p.bounds.2.1.trans (p.bounds.2.2.trans (p.lastν.trans p.live))

theorem Core.shiftPair : Pair F m p.b (mid p) := by
  let U := p.K ⋆ p.g
  have su : σ U = p.a := by unfold U; rw [signature_mul,p.sg,p.k0]
  have ua : f U p.a = p.b := (application_at F m _ _ p.k0 p.g0).trans p.k1
  have ux : f U p.ξ = mid p := application_at F m _ _ p.ka p.ga
  have lo := p.lo
  have next := p.pair.map U (fun _ _ => fixes_below_signature _ _ _ _ (by omega)) (by omega)
    (ux.trans_lt p.midM)
  rw [ua,ux] at next
  exact next

/- A line for the first seed and a transport for the second seed.
The transported line has root b, because (V * K)(0) = V(a) = b. -/
set_option exponentiation.threshold 2048 in
theorem Core.scales :
    (∃ y, Lined F m p.a (1 * 2^2048 - 1) (mid p) y ∧ y < upper p) ∧
    (∃ H, f H 0 = p.b ∧ f H 1 = upper p ∧ f H (upper p) < last p) := by
  let M := p.K ⋆ p.K
  let U := p.K ⋆ p.g
  let P := M ⋆ U
  let D := P ⋆ p.K
  let E := D ⋆ p.g
  let B := E ⋆ p.K
  let V := P ⋆ E
  let H := V ⋆ p.K
  have ma : f M p.a = p.ξ := (application_at F m _ _ p.k0 p.k0).trans p.ka
  have mb : f M p.b = mid p := application_at F m _ _ p.k1 p.k1
  have mx : f M p.ξ = upper p := application_at F m _ _ p.ka p.ka
  have mt : f M (mid p) = last p := act_application F m p.K p.K p.b
  have su : σ U = p.a := by unfold U; rw [signature_mul,p.sg,p.k0]
  have ua : f U p.a = p.b := (application_at F m _ _ p.k0 p.g0).trans p.k1
  have ub : f U p.b = p.ξ := (application_at F m _ _ p.k1 p.g1).trans p.ka
  have ux : f U p.ξ = mid p := application_at F m _ _ p.ka p.ga
  have sp : σ P = p.ξ := by unfold P;rw [signature_mul,su,ma]
  have px : f P p.ξ = mid p := (application_at F m _ _ ma ua).trans mb
  have pt : f P (mid p) = upper p := (application_at F m _ _ mb ub).trans mx
  have pu : f P (upper p) = last p := (application_at F m _ _ mx ux).trans mt
  obtain ⟨xt,tu,uv⟩ := p.bounds
  have lo := p.lo
  have ab := p.ad.trans p.db
  have bx := p.bx
  have pf (i : Nat) (hi : i ≤ p.b) := fixes_below_signature F m P i (by omega)
  have d0 : f D 0 = p.a := (application_at F m _ _ (pf 0 (by omega)) p.k0).trans (pf _ ab.le)
  have d1 : f D 1 = p.b := (application_at F m _ _ (pf 1 (by omega)) p.k1).trans (pf _ le_rfl)
  have da : f D p.a = mid p := (application_at F m _ _ (pf _ ab.le) p.ka).trans px
  have db : f D p.b = upper p := (application_at F m _ _ (pf _ le_rfl) rfl).trans pt
  have es : σ E = p.a := by unfold E;rw [signature_mul,p.sg,d0]
  have ea : f E p.a = p.b := (application_at F m _ _ d0 p.g0).trans d1
  have eb : f E p.b = mid p := (application_at F m _ _ d1 p.g1).trans da
  have et : f E (mid p) = upper p := (application_at F m _ _ da p.ga).trans db
  have ef (i : Nat) (hi : i < p.a) := fixes_below_signature F m E i (by omega)
  have b0 : f B 0 = p.b := (application_at F m _ _ (ef _ (by omega)) p.k0).trans ea
  have b1 : f B 1 = mid p := (application_at F m _ _ (ef _ (by omega)) p.k1).trans eb
  have bt : f B (mid p) = upper p := (application_at F m _ _ eb rfl).trans et
  have vs : σ V = p.a := by unfold V;rw [signature_mul,es,pf _ ab.le]
  have va : f V p.a = p.b := (application_at F m _ _ (pf _ ab.le) ea).trans (pf _ le_rfl)
  have vb : f V p.b = upper p := (application_at F m _ _ (pf _ le_rfl) eb).trans pt
  have vu : f V (upper p) = last p := (application_at F m _ _ pt et).trans pu
  have vf (i : Nat) (hi : i < p.a) := fixes_below_signature F m V i (by omega)
  have h0 : f H 0 = p.b := (application_at F m _ _ (vf _ (by omega)) p.k0).trans va
  have h1 : f H 1 = upper p := (application_at F m _ _ (vf _ (by omega)) p.k1).trans vb
  have ht : f H (upper p) = f V (mid p) := application_at F m _ _ vb rfl
  have vm := p.lastν.trans p.live
  have top : f V (upper p) < m := vu.trans_lt vm
  have bl : f B p.b < upper p := (act_strict_below_cap F m B _ _
    (bx.trans xt) (bt.trans_lt (uv.trans vm))).trans_eq bt
  have first : Lined F m p.a 1 p.b (mid p) :=
    .cons E es ea eb (bx.trans xt) (.nil p.midM)
  have high := p.initial.map B (bl.trans (uv.trans vm))
  rw [b0,b1] at high
  exact ⟨⟨_,Lined.multiply_tail (t:=0) first (.nil p.midM) high ab,bl⟩,
    H,h0,h1,ht.trans_lt ((act_strict_below_cap F m V _ _ tu top).trans_eq vu)⟩

end Q5Bounds.Q5.Lower.Two.Small
