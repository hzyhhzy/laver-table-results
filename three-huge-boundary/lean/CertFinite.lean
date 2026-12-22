import Two.SmallLiteral
import Mathlib.Logic.Godel.GodelBetaFunction

/-!
# Finite certificates for the ordinary tables

The size test uses divisors only. A positive integer is a power of two
if and only if every divisor greater than one is even. Every row of the
table is read from a single finite sequence coded by two natural numbers.
-/
set_option autoImplicit false
namespace Q5Bounds.Cert
open Q5 FiniteTable

def Binary (m : Nat) : Prop :=
  0 < m ∧ ∀ x < m+1, 1 < x → ∀ y < m+1, x*y = m → ∃ z < x, x = 2*z

private theorem divisor {n x y : Nat} (h : x*y = 2^n) (h₁ : 1 < x) : 2 ∣ x := by
  induction n generalizing y with
  | zero =>
    have : x ≤ 1 := Nat.le_of_dvd Nat.one_pos ⟨y, h.symm⟩
    omega
  | succ n ih =>
    rw [Nat.pow_succ', Nat.mul_comm 2 (2^n)] at h
    have p : 2 ∣ x*y := ⟨2^n, h.trans (Nat.mul_comm _ _)⟩
    rcases Nat.prime_two.dvd_mul.mp p with e|e
    · exact e
    obtain ⟨z,rfl⟩ := e
    rw [Nat.mul_comm 2 z, ← Nat.mul_assoc] at h
    exact ih (Nat.eq_of_mul_eq_mul_right (by decide : 0 < 2) h)

theorem binary_pow (n : Nat) : Binary (2^n) := by
  refine ⟨Nat.pow_pos (by decide),?_⟩
  intro x _ hx y _ he
  obtain ⟨z,e⟩ := divisor he hx
  exact ⟨z,by omega,e⟩

private theorem power {m : Nat} (hp : 0 < m) (e : ∀ d, 1 < d → d ∣ m → 2 ∣ d) :
    ∃ n, m = 2^n := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    by_cases h : m = 1
    · exact ⟨0,h⟩
    obtain ⟨a,ha⟩ := e m (by omega) (dvd_refl m)
    have ha₀ : a ∣ m := ⟨2,ha.trans (Nat.mul_comm _ _)⟩
    obtain ⟨n,hn⟩ := ih a (by omega) (by omega)
      (fun d hd d₀ => e d hd (dvd_trans d₀ ha₀))
    exact ⟨n+1,by rw [ha,hn,Nat.pow_succ']⟩

theorem Binary.power_of_two {m : Nat} (h : Binary m) : ∃ n, m = 2^n := by
  apply power h.1
  intro d hd hm
  have le := Nat.le_of_dvd h.1 hm
  obtain ⟨a,r⟩ := hm
  have ha : a ≤ m := Nat.le_of_dvd h.1 ⟨d,r.trans (Nat.mul_comm _ _)⟩
  obtain ⟨z,_,hz⟩ := h.2 d (by omega) hd a (by omega) r.symm
  exact ⟨z,hz⟩

def cell (m b t x y : Nat) := b % ((m*x+y+1)*t+1)

theorem encode (m : Nat) (hm : 0 < m) (g : Nat → Nat → Nat) :
    ∃ b t, ∀ x < m, ∀ y < m, cell m b t x y = g x y := by
  let l := List.ofFn (fun i : Fin (m*m) => g (i.val/m) (i.val%m))
  let z := Nat.unbeta l
  refine ⟨z.unpair.1,z.unpair.2,?_⟩
  intro x hx y hy
  have step : m*x+y < m*m := calc
    _ < m*x+m := Nat.add_lt_add_left hy _
    _ = m*(x+1) := (Nat.mul_succ m x).symm
    _ ≤ _ := Nat.mul_le_mul_left m hx
  have len : l.length = m*m := List.length_ofFn
  let i : Fin l.length := ⟨m*x+y,len.symm ▸ step⟩
  have a : cell m z.unpair.1 z.unpair.2 x y = l[i] := Nat.beta_unbeta_coe l i
  rw [a]
  change l[m*x+y]'(by rw [len]; exact step) = g x y
  simp only [l,List.getElem_ofFn,Nat.mul_add_div hm,Nat.div_eq_of_lt hy,
    Nat.add_zero,Nat.mul_add_mod,Nat.mod_eq_of_lt hy]

def RightOne (m x a : Nat) : Prop :=
  (x+1 = m ∧ a = 0) ∨ (x+1 < m ∧ a = x+1)

theorem right_iff {m x a : Nat} (h : x < m) : RightOne m x a ↔ a = (x+1)%m := by
  unfold RightOne
  rcases Nat.eq_or_lt_of_le h with he|hl
  · change x+1 = m at he
    rw [he,Nat.mod_self]
    simp
  · change x+1 < m at hl
    rw [Nat.mod_eq_of_lt hl]
    simp [hl,ne_of_lt hl]

def Good (m : Nat) (f : Nat → Nat → Nat) : Prop :=
  1 < m ∧
  (∀ x < m, ∀ y < m, f x y < m) ∧
  (∀ x < m, RightOne m x (f x 1)) ∧
  (∀ x < m, ∀ y < m, ∀ z < m, f x (f y z) = f (f x y) (f x z))

theorem good_of_agree {d : Nat} {f : Nat → Nat → Nat} (h : 1 < 2^d)
    (e : ∀ x < 2^d, ∀ y < 2^d, f x y = (tables d).mul x y) : Good (2^d) f := by
  have room (x) (hx : x < 2^d) (y) (hy : y < 2^d) : f x y < 2^d :=
    (e x hx y hy).trans_lt ((tables d).mul_lt x y)
  refine ⟨h,room,?_,?_⟩
  · intro x hx
    rw [right_iff hx,e x hx 1 h]
    exact (tables d).mul_one x
  · intro x hx y hy z hz
    rw [e x hx _ (room y hy z hz),e _ (room x hx y hy) _ (room x hx z hz),
      e y hy z hz,e x hx y hy,e x hx z hz]
    exact (tables d).mul_distrib x y z

def Good.table {m : Nat} {f : Nat → Nat → Nat} (g : Good m f) : FiniteTable m where
  positive := Nat.zero_lt_of_lt g.1
  op x y := ⟨f x.val y.val,g.2.1 _ x.isLt _ y.isLt⟩
  left_distrib a b c := Fin.ext (g.2.2.2 _ a.isLt _ b.isLt _ c.isLt)
  right_one a := by
    apply Fin.ext
    change f a.val (1%m) = (a.val+1)%m
    rw [Nat.mod_eq_of_lt g.1]
    exact (right_iff a.isLt).mp (g.2.2.1 _ a.isLt)

theorem Good.read {d : Nat} {f : Nat → Nat → Nat} (g : Good (2^d) f)
    (x : Nat) (hx : x < 2^d) (y : Nat) (hy : y < 2^d) : f x y = (tables d).mul x y := by
  rw [← g.table.mul_unique (tables d)]
  change f x y = f (x % 2^d) (y % 2^d)
  rw [Nat.mod_eq_of_lt hx,Nat.mod_eq_of_lt hy]

theorem available {d : Nat} (h : 1 < 2^d) : ∃ b t, Good (2^d) (cell (2^d) b t) := by
  obtain ⟨b,t,e⟩ := encode _ (Nat.zero_lt_of_lt h) (tables d).mul
  exact ⟨b,t,good_of_agree h e⟩

#print axioms Good.read
#print axioms available
end Q5Bounds.Cert
