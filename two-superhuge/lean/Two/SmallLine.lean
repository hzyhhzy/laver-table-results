import Two.LowCap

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

open private Q5Bounds.Q5.Lower.Prepared Q5Bounds.Q5.Lower.Prepared.push
  Q5Bounds.Q5.Lower.Prepared.toGridSeed Q5Bounds.Q5.Lower.start from Q5Bounds.Q5.Lower.Grid

variable (p : Core F m cut)
include p

theorem Core.m9 : 9 ≤ m := by
  have := p.lo; have := p.ad; have := p.db; have := p.bd
  have := p.dx; have := p.xn; have := p.nc; have := p.cm
  omega

theorem Core.live : p.ν < m := p.nc.trans p.cm

theorem Core.big : p.a < p.ξ := p.ad.trans (p.db.trans (p.bd.trans p.dx))
theorem Core.bx : p.b < p.ξ := p.bd.trans p.dx

theorem Core.initial : Lined F m 0 2048 1 p.b := by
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
  exact t.multiply h (by decide)

/-- Two source rows for turning a line into a grid. The low row D and
the high row R have the same first two images. -/
structure Pair (F : BinaryFamily) (m a x : Nat) : Prop where
  rows : ∃ R D, act F m R 0 = 1 ∧ act F m D 0 = 1 ∧ act F m R 1 = a ∧
    act F m D 1 = a ∧ act F m D a < act F m R 2 ∧ act F m R a = x

theorem Core.pair : Pair F m p.a p.ξ := by
  have lo := p.lo
  have ad := p.ad
  have ef := fun (i : Nat) (hi : i < p.δ) =>
    fixes_below_signature F m p.e i (hi.trans_eq p.es.symm)
  have e0 : f (p.e ⋆ p.g) 0 = 1 := (application_at F m _ _ (ef 0 (by omega)) p.g0).trans (ef 1 (by omega))
  have e1 : f (p.e ⋆ p.g) 1 = p.a := (application_at F m _ _ (ef 1 (by omega)) p.g1).trans (ef _ ad)
  have ea : f (p.e ⋆ p.g) p.a = p.ξ := (application_at F m _ _ (ef _ ad) p.ga).trans p.eb
  refine ⟨_,_,e0,p.g0,e1,p.g1,?_,ea⟩
  rw [p.ga,application_at F m _ _ (ef 2 (by omega)) rfl]
  exact p.eg2

omit p
variable {a u : Nat} (pair : Pair F m a u)
include pair

theorem Pair.map (P : Nat) (fixP : ∀ i, i ≤ 2 → f P i = i)
    (big : 2 < a) (live : f P u < m) : Pair F m (f P a) (f P u) := by
  obtain ⟨R,D,r0,d0,r1,d1,lt,ra⟩ := pair.rows
  refine ⟨P ⋆ R,P ⋆ D,?_,?_,?_,?_,?_,?_⟩
  · exact (application_at F m _ _ (fixP _ (by decide)) r0).trans (fixP _ (by decide))
  · exact (application_at F m _ _ (fixP _ (by decide)) d0).trans (fixP _ (by decide))
  · exact application_at F m _ _ (fixP _ (by decide)) r1
  · exact application_at F m _ _ (fixP _ (by decide)) d1
  · have le := act_mono F m R big.le
    rw [ra] at le
    rw [act_application,application_at F m P R (fixP 2 (by decide)) rfl]
    exact act_strict_below_cap F m P _ _ lt ((act_mono F m P le).trans_lt live)
  · rw [act_application,ra]

variable (big : 2 < a) (au : a < u)
include big au

private theorem extendLine {x : Nat → Nat} {i j : Nat} (h : Q5Bounds.Q5.Lower.Prepared F m n x)
    (P : Nat) (ps : σ P = a) (pa : f P a = i) (pi : f P i = j)
    (wide : u < i) (jm : j < m) (before : x n < i) :
    ∃ y, Q5Bounds.Q5.Lower.Prepared F m (n+1) y ∧ y (n+1) < j ∧ (2 ≤ n+1 → u < y 2) := by
  have im : f P i < m := pi.symm ▸ jm
  have pf := fun (i : Nat) (hi : i ≤ 2) =>
    fixes_below_signature F m P i (by omega)
  have pi' := act_strict_below_cap F m P _ _ wide im
  obtain ⟨R,D,r0,d0,r1,d1,gt,ri⟩ := (pair.map P pf big (pi'.trans im)).rows
  rw [pa] at r1 d1 gt ri
  have rl : f R i < j := ri.trans_lt (pi'.trans_eq pi)
  have endlt := (act_strict_below_cap F m R _ _ before (rl.trans jm)).trans rl
  rw [←r1] at gt
  refine ⟨_,Q5Bounds.Q5.Lower.Prepared.push h R D r0 d0 (d1.trans r1.symm) (by omega) gt
     (endlt.trans jm),endlt,?_⟩
  intro hn
  change u < f R (x 1)
  rw [(Q5Bounds.Q5.Lower.Prepared.toGridSeed h).one (by omega),r1]
  exact wide

private theorem buildLine {k i j : Nat} {x : Nat → Nat} (t : Lined F m a k i j)
    (large : u < i) (h : Q5Bounds.Q5.Lower.Prepared F m n x) (before : x n < i)
    (anchor : 2 ≤ n → u < x 2) :
    ∃ y, Q5Bounds.Q5.Lower.Prepared F m (n+k) y ∧ y (n+k) < j ∧
      (2 ≤ n+k → u < y 2) := by
  induction t generalizing n x with
  | nil _ => exact ⟨x,h,before,anchor⟩
  | @cons k i j l P ps pa pi ij rest ih =>
    have jm := Nat.lt_of_le_of_lt rest.endpoints.1 rest.endpoints.2
    obtain ⟨y,hy,ye,pin⟩ := extendLine pair big au h P ps pa pi large jm before
    rw [show n + (k+1) = n+1+k by omega]
    exact ih (large.trans ij) hy ye pin

/-- The second positive coordinate lies above the smaller table crossing. -/
theorem Pair.ofLineAt {i j : Nat} (t : Lined F m a n i j) (large : u < i) :
    ∃ y, GridSeed F m n y ∧ y n < j ∧ (2 ≤ n → u < y 2) := by
  obtain ⟨e,l⟩ := t.endpoints
  obtain ⟨x,g,xe,pin⟩ := buildLine pair big au t large (Q5Bounds.Q5.Lower.start F (m:=m) (by omega)) (by omega)
    (by omega)
  rw [Nat.zero_add] at g xe pin
  exact ⟨x,Q5Bounds.Q5.Lower.Prepared.toGridSeed g,xe,pin⟩

theorem Pair.ofLine {i j : Nat} (t : Lined F m a n i j) (large : u < i) :
    ∃ y, GridSeed F m n y ∧ y n < j := by
  obtain ⟨x,g,xe,_⟩ := pair.ofLineAt big au t large
  exact ⟨x,g,xe⟩

end Q5Bounds.Q5.Lower.Two.Small
