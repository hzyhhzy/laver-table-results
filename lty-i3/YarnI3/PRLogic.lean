import YarnI3.PRMatrix

/-! Classical negation and abbreviations for the bounded formulas used in the search and tree presentations. -/
namespace YarnI3
open F1PA.Sets
open LTF.HUGE.Standard (PureZF)
open LTF.HUGE.Standard.Template
open LTF.B LTF.B.Fm
open LaverReflection (N T Z)
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 9800
variable {X Y U : Type} {r : X → X → Prop} {s : Y → Y → Prop} {t : U → U → Prop}

namespace Bounded
open LTF.A.Model (Ops IsPA num S le lt zero_le lt_succ_self le_refl lt_of_le_of_lt
  lt_of_lt_of_le lt_trans le_trans le_of_lt lt_irrefl add mul pow DP DT Definable Definable₂
  dt_var dt_const dt_add dt_mul dt_pow dp_eq dp_lt dp_and dp_or dp_imp dp_all dp_ex dp_not)
open scoped F1PA.Sets.World LTF.HUGE.Finite
attribute [local instance] World.pa
variable {M : Type} [Ops M] [IsPA M] {n k : Nat}

open LTF.A.Model (numeral add_zero add_succ mul_zero mul_succ pow_zero pow_succ zero_or_succ
  succ_ne_zero succ_inj not_lt_zero lt_succ)
variable {E : Engine M} {x : Fin n → M} {a b c i j : M} {p q g : PR n}

open F1PA (Matrix)
open LTF.A.Model (sat val sat_ex sat_and val_lift)
open LTF.A.Model.Cutoff (dp_sat)
open Laver.Arith (Term Form)
open F1PA.Internal (every_iff either_iff)

open LTF.A.Model (lt_asymm lt_trichotomy)

def negate : {n : Nat} → Matrix n → Matrix n
  | _,.eq a b => .either (.lt a b) (.lt b a)
  | _,.lt a b => .either (.lt b a) (.eq a b)
  | _,.both a b => .either (negate a) (negate b)
  | _,.either a b => .both (negate a) (negate b)
  | _,.some t a => .every t (negate a)
  | _,.every t a => .some t (negate a)

def implies (p q : Matrix n) := Matrix.either (negate p) q
def ok (x : Fin n → M) (p : Matrix n) := sat x p.form

omit [IsPA M] in
theorem ok_eq (x : Fin n → M) (a b : Term n) : ok x (.eq a b) ↔ val x a = val x b := Iff.rfl
omit [IsPA M] in
theorem ok_lt (x : Fin n → M) (a b : Term n) : ok x (.lt a b) ↔ lt (val x a) (val x b) := Iff.rfl
omit [IsPA M] in
theorem ok_both (x : Fin n → M) (a b : Matrix n) : ok x (.both a b) ↔ ok x a ∧ ok x b :=
  sat_and ..
omit [IsPA M] in
theorem ok_either (x : Fin n → M) (a b : Matrix n) : ok x (.either a b) ↔ ok x a ∨ ok x b :=
  either_iff ..
omit [IsPA M] in
theorem ok_some (x : Fin n → M) (a : Term n) (b : Matrix (n+1)) :
    ok x (.some a b) ↔ ∃ i, lt i (val x a) ∧ ok (cons i x) b := sat_some ..
omit [IsPA M] in
theorem ok_every (x : Fin n → M) (a : Term n) (b : Matrix (n+1)) :
    ok x (.every a b) ↔ ∀ i, lt i (val x a) → ok (cons i x) b := sat_every ..
omit [IsPA M] in
theorem old (x : Fin n → M) (i : M) (a : Term n) : val (cons i x) a.lift = val x a :=
  val_lift ..

theorem ok_negate (x : Fin n → M) (p : Matrix n) : ok x (negate p) ↔ ¬ok x p := by
  induction p with
  | eq a b =>
    rw [negate,ok_either,ok_lt,ok_lt,ok_eq]
    constructor
    · intro h e; rw [e] at h
      exact h.elim (lt_irrefl _) (lt_irrefl _)
    intro h
    exact (lt_trichotomy _ _).imp id (fun t => t.resolve_left h)
  | lt a b =>
    rw [negate,ok_either,ok_lt,ok_eq,ok_lt]
    exact ⟨fun h => LTF.A.Model.not_lt_of_le (h.imp id Eq.symm),
      fun h => (LTF.A.Model.le_of_not_lt h).imp id Eq.symm⟩
  | both a b h k =>
    rw [negate,ok_either,h,k,ok_both]
    exact Classical.not_and_iff_not_or_not.symm
  | either a b h k =>
    rw [negate,ok_both,h,k,ok_either]
    exact not_or.symm
  | some t p h =>
    simp only [negate,ok_every,h,ok_some,not_exists,not_and]
  | every t p h =>
    simp only [negate,ok_some,h,ok_every,Classical.not_forall,exists_prop]

theorem ok_implies (x : Fin n → M) (a b : Matrix n) :
    ok x (implies a b) ↔ (ok x a → ok x b) := by
  rw [implies,ok_either,ok_negate]
  by_cases h : ok x a <;> simp [h]

end Bounded

end
end YarnI3
