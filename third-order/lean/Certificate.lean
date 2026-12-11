import FiniteSystem
set_option autoImplicit false
namespace PeriodTest
open StableRows LaverLowerBounds

/-! A single order-m table fits into d² base-d digits, d = 2^m. The
    arithmetical test has bounded quantifiers only. -/
def cell (d t a b : Nat) := t / d ^ ((a%d)*d + (b%d)) % d

def Check (d t x : Nat) : Prop :=
  (∀ a < d, cell d t a 1 = (a+1)%d) ∧
  (∀ a < d, ∀ b < d, ∀ c < d,
    cell d t a (cell d t b c) = cell d t (cell d t a b) (cell d t a c)) ∧
  (∀ b < x, cell d t 1 (b+1) ≠ 0)

def Big (x m : Nat) : Prop :=
  let d := 2^m
  ∃ t < d^(d*d), Check d t x

def pack (d : Nat) : Nat → (Nat → Nat) → Nat
  | 0,_ => 0
  | n+1,f => f 0 + d * pack d n (fun i => f (i+1))

theorem pack_lt {d : Nat} (n : Nat) (f : Nat → Nat) (l : ∀ i, f i < d) :
    pack d n f < d^n := by
  induction n generalizing f with
  | zero => exact Nat.zero_lt_one
  | succ n ih =>
    have h := ih (fun i => f (i+1)) (fun i => l _)
    rw [pack,Nat.pow_succ',Nat.add_comm]
    apply Nat.lt_of_lt_of_le _ (Nat.mul_le_mul_left d h)
    rw [Nat.mul_succ]
    exact Nat.add_lt_add_left (l _) _

theorem digit {d n i : Nat} (f : Nat → Nat) (l : ∀ k, f k < d) (hi : i < n) :
    pack d n f / d^i % d = f i := by
  induction n generalizing i f with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero =>
      rw [pack,Nat.pow_zero,Nat.div_one,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (l _)]
    | succ i =>
      have hd : 0 < d := Nat.lt_of_le_of_lt (Nat.zero_le _) (l 0)
      rw [pack,Nat.pow_succ',←Nat.div_div_eq_div_mul,Nat.add_mul_div_left _ _ hd,
        Nat.div_eq_of_lt (l 0),Nat.zero_add]
      exact ih (fun k => f (k+1)) (fun k => l _) (by omega)

theorem encode {d : Nat} (T : FiniteTable d) :
    ∃ t < d^(d*d), ∀ a b, cell d t a b = T.mul a b := by
  let f := fun i => T.mul (i/d) (i%d)
  have l (i) : f i < d := T.mul_lt ..
  refine ⟨_,pack_lt (d*d) f l,?_⟩
  intro a b
  have ha := Nat.mod_lt a T.positive
  have hb := Nat.mod_lt b T.positive
  have h : (a%d)*d+(b%d) < d*d := by
    apply Nat.lt_of_lt_of_le _ (Nat.mul_le_mul_right d ha)
    rw [Nat.succ_mul]
    exact Nat.add_lt_add_left hb _
  rw [cell,digit f l h]
  unfold f
  rw [Nat.add_comm,Nat.add_mul_div_right _ _ T.positive,Nat.div_eq_of_lt hb,Nat.zero_add,
     Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt hb,T.mul_mod_left,T.mul_mod_right]

theorem cell_mod (d t a b) : cell d t (a%d) (b%d) = cell d t a b := by
  simp only [cell,Nat.mod_mod]

def decode {d t x : Nat} (hd : 0 < d) (h : Check d t x) : FiniteTable d where
  positive := hd
  op a b := ⟨cell d t a.val b.val,Nat.mod_lt _ hd⟩
  right_one a := by
    apply Fin.ext
    change cell d t a.val (1%d) = _
    have eq := cell_mod d t a.val 1
    rw [Nat.mod_eq_of_lt a.isLt] at eq
    exact eq.trans (h.1 _ a.isLt)
  left_distrib a b c := Fin.ext (h.2.1 _ a.isLt _ b.isLt _ c.isLt)

theorem correct (x m : Nat) : Big x m ↔ Above x m := by
  rw [firstZero_iff]
  constructor
  · rintro ⟨t,_,h⟩
    let T := decode (Nat.two_pow_pos m) h
    obtain ⟨p,hp⟩ := T.exists_firstZero 1
    refine ⟨T,p,hp,?_⟩
    have z : cell (2^m) t 1 p = 0 := (cell_mod _ _ _ _).symm.trans hp.2.1
    have pos := hp.1
    apply Classical.byContradiction
    intro bad
    apply h.2.2 (p-1) (by omega)
    rwa [show p-1+1=p by omega]
  rintro ⟨T,p,hp,g⟩
  obtain ⟨t,b,eq⟩ := encode T
  refine ⟨t,b,?_,?_,?_⟩
  · intro a _
    rw [eq,T.mul_one]
  · intro a _ b _ c _
    simp only [eq]
    exact T.mul_distrib ..
  · intro a l
    rw [eq]
    exact hp.2.2 _ (by omega) (by omega)

end PeriodTest
