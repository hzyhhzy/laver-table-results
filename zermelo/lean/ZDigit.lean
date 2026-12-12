import Language
/-! Binary label predicates for the graphs of arithmetic operations.
    The same elementary code enumerates the Henkin jobs. -/
set_option autoImplicit false
namespace Zerm

def pairCode (i j : Nat) := (i+j)*(i+j)+i

theorem codeLt {i j k l : Nat} (h : i+j < k+l) :
    pairCode i j < pairCode k l := by
  have b := Nat.mul_le_mul h h
  rw [Nat.succ_mul,Nat.mul_succ] at b
  unfold pairCode;omega

theorem codeUnique {i j k l : Nat} (h : pairCode i j = pairCode k l) :
    i = k ∧ j = l := by
  have e : i+j = k+l := by
    have u : ¬i+j < k+l := fun a => Nat.ne_of_lt (codeLt a) h
    have v : ¬k+l < i+j := fun a => Nat.ne_of_lt (codeLt a) h.symm
    omega
  unfold pairCode at h
  rw [e] at h
  omega

inductive Field where
  | left | right | out (o : ZOmega.Op)

def Field.apply : Field → Nat → Nat → Nat
  | .left => fun a _ => a
  | .right => fun _ b => b
  | .out o => o.run

def Field.has (f : Field) (p z : Nat) :=
  ∃ i j, pairCode i j = p ∧ f.apply i j = z

theorem has_eval (o : ZOmega.Op) (p x y z : Nat)
    (u : Field.has .left p x) (v : Field.has .right p y)
    (w : Field.has (.out o) p z) : o.run x y = z := by
  obtain ⟨i,j,rfl,rfl⟩ := u
  obtain ⟨_,_,h,rfl⟩ := v
  obtain ⟨_,_,k,rfl⟩ := w
  obtain ⟨rfl,rfl⟩ := codeUnique h
  obtain ⟨rfl,rfl⟩ := codeUnique k
  rfl
end Zerm
