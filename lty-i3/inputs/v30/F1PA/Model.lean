import F1PA.Statement
import LTF.A.Henkin
import LTF.A.ArithmeticNum
import LTF.A.TapeDigits

/-! Shared semantics for the PA reductions. The carrier can be nonstandard. -/
namespace F1PA.Internal
open Laver.Arith (Term Form Sub Proof PA)
open LTF.A.Model
noncomputable section
abbrev Env (M : Type) (n : Nat) := Fin n → M
variable {M : Type} {n : Nat}

abbrev empty : Env M 0 := Fin.elim0
abbrev push (ρ : Env M n) (a : M) := ext a ρ
def pop (ρ : Env M (n+1)) : Env M n := fun i => ρ i.succ
def values (a b : M) := push (push empty a) b
def tag [Ops M] (k : Nat) (xs : List M) := pair (num k) (xs.foldr pair (num 0))

variable [Ops M]

theorem val_push (t : Term n) (ρ : Env M n) (x : M) :
    val (push ρ x) t.lift = val ρ t := val_lift _ _ _

theorem sat_or (ρ : Env M n) (p q : LaverReflection.F) :
    sat ρ (LaverReflection.eitherF p q n) ↔ sat ρ (p n) ∨ sat ρ (q n) :=
  Classical.or_iff_not_imp_left.symm

theorem every_iff (t : Term n) (p : Form (n+1)) (ρ : Env M n) :
    sat ρ (.all (.imp (.lt (.var 0) t.lift) p)) ↔
      ∀ i, lt i (val ρ t) → sat (push ρ i) p := by
  simp only [sat,val,val_lift,ext_zero]

theorem complete₁ {p : Form 1}
    (h : ∀ (A : Type) [Ops A] [IsPA A] (x : A), sat (push empty x) p) :
    Proof [] p := by
  have g : PA (.all p) := completeness (fun A _ _ => h A)
  exact Proof.fresh g

variable [IsPA M]

theorem pair_eq {a b c d : M} : pair a b = pair c d ↔ a = c ∧ b = d := by
  refine ⟨pair_inj,?_⟩
  rintro ⟨rfl,rfl⟩; rfl

@[simp] theorem node_eq {i j : Nat} {x y u v : M} :
    node i x y = node j u v ↔ i = j ∧ x = u ∧ y = v := by
  simp only [node,pair_eq,num_inj]

theorem zero_ne_one : (num 0 : M) ≠ num 1 := fun e => Nat.zero_ne_one (num_inj.mp e)

end
end F1PA.Internal
