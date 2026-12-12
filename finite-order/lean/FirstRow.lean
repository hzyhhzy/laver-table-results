import Bounded
import Certificate
/-! The target is a formula, with the bounded quantifiers visible in the
    syntax. Its numerical leaves are arithmetic comparisons. -/
set_option autoImplicit false
namespace FiniteTypes
open Lev
abbrev Term (g : Ctx) := (VN g → Nat) → Nat
variable {g : Ctx}
def someLt (d : Term g) (a : Form (n::g)) : Form g :=
  .ex n (.conj (.ar fun e => e .z < d (tail e)) a)
def allLt (d : Term g) (a : Form (n::g)) : Form g :=
  .neg (someLt d a.neg)
theorem Reduces.someLt {d : Term g} {a : Form (n::g)} {p : Numeric (n::g)}
    (u : Reduces a p) (c : Cap g) (l : ∀ e, d e ≤ c.val e) :
    Reduces (someLt d a) (fun e => ∃ i < d e, p (assign e i)) :=
  ((atom (fun e : VN (n::g) → Nat => e .z < d (tail e))).and u).exists c
    (fun _ h => Nat.le_trans (Nat.le_of_lt h.1) (l _))

theorem Reduces.allLt {d : Term g} {a : Form (n::g)} {p : Numeric (n::g)}
    (u : Reduces a p) (c : Cap g) (l : ∀ e, d e ≤ c.val e) :
    Reduces (allLt d a) (fun e => ∀ i < d e, p (assign e i)) := by
  apply (u.not.someLt c l).not.eq
  intro e
  constructor
  · exact fun h i t => Classical.byContradiction fun k => h ⟨i,t,k⟩
  · rintro h ⟨i,t,k⟩; exact k (h i t)

namespace FirstRow
open PeriodTest

/-- In the scope of the table code the three variables are t, m, x.
    In the left-distributivity equation the order is c, b, a, t, m, x. -/
def size (m : VN g) : Term g := fun e => 2^e m
def boundCode : Term [n,n] := fun e =>
  let d := 2^(e .z)
  d^(d*d)
def successor : Form [n,n,n] :=
  allLt (size (.s .z)) (.ar fun e =>
    let d := 2^e (.s (.s .z))
    cell d (e (.s .z)) (e .z) 1 = (e .z+1)%d)
def distributive : Form [n,n,n] :=
  allLt (size (.s .z)) (allLt (size (.s (.s .z))) (allLt (size (.s (.s (.s .z))))
    (.ar fun e =>
      let op := cell (2^e (.s (.s (.s (.s .z))))) (e (.s (.s (.s .z))))
      let a := e (.s (.s .z))
      let b := e (.s .z)
      let c := e .z
      op a (op b c) = op (op a b) (op a c))))
def long : Form [n,n,n] :=
  allLt (fun e => e (.s (.s .z))) (.ar fun e =>
    cell (2^e (.s (.s .z))) (e (.s .z)) 1 (e .z + 1) ≠ 0)

def matrix : Form [n,n] :=
  someLt boundCode (.conj successor (.conj distributive long))

def unbounded : Form [] := .all n (.ex n matrix)

theorem room (e : VN [n,n] → Nat) :
    boundCode e ≤ (Cap.exp (.exp (.exp (.more (.more (.var (.z : VN [n,n]))))))).val e := by
  let m := e .z
  have hm : m < 2^m := Nat.lt_two_pow_self
  have lo : m+(m+m) ≤ 2^(m+1+1) := by rw [Nat.pow_succ,Nat.pow_succ];omega
  change (2^m)^(2^m*2^m) ≤ 2^(2^(2^(m+1+1)))
  rw [←Nat.pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  apply Nat.le_trans (Nat.mul_le_mul_right _ (Nat.le_of_lt hm))
  rw [←Nat.pow_add,←Nat.pow_add]
  exact Nat.pow_le_pow_right (by decide) lo

theorem certified : Reduces matrix (fun e => Big (e (.s .z)) (e .z)) := by
  have a : Reduces successor (fun e => ∀ i < 2^e (.s .z),
      cell (2^e (.s .z)) (e .z) i 1 = (i+1)%(2^e (.s .z))) := by
    unfold successor
    exact (atom _).allLt (d:=size (.s .z)) (.exp (.var (.s .z))) (fun _ => Nat.le_refl _)
  have b : Reduces distributive (fun e =>
      let d := 2^e (.s .z)
      let op := cell d (e .z)
      ∀ i < d, ∀ j < d, ∀ k < d, op i (op j k) = op (op i j) (op i k)) := by
    unfold distributive
    exact (((atom _).allLt (d:=size (.s (.s (.s .z)))) (.exp (.var (.s (.s (.s .z)))))
      (fun _ => Nat.le_refl _)).allLt (d:=size (.s (.s .z))) (.exp (.var (.s (.s .z))))
      (fun _ => Nat.le_refl _)).allLt (d:=size (.s .z)) (.exp (.var (.s .z)))
      (fun _ => Nat.le_refl _)
  have c : Reduces long (fun e => ∀ i < e (.s (.s .z)),
      cell (2^e (.s .z)) (e .z) 1 (i+1) ≠ 0) := by
    unfold long
    exact (atom _).allLt (d:=fun e => e (.s (.s .z))) (.var (.s (.s .z))) (fun _ => Nat.le_refl _)
  exact (a.and (b.and c)).someLt (d:=boundCode) _ room

theorem identified : Reduces matrix
    (fun e => StableRows.Above (e (.s .z)) (e .z)) :=
  certified.eq fun _ => correct _ _

theorem not_derivable : ¬ Derivable unbounded := by
  intro d
  have t : Close [unbounded.neg] := erase d
  exact StableRows.noProof (reduceBound (R:=StableRows.Above) identified t)

#print axioms not_derivable
end FirstRow
end FiniteTypes
