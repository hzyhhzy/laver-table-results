import YarnI3.KBNumbers

/-! Order finite words lexicographically with the end marker above every proper letter. Distinct codes for the same word are ordered by their natural numbers. -/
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

open LTF.A.Model (pair pair_inj pow_lt_pow_two)
open LTF.A.Model.Cutoff (Large)
open LTF.A.Model.Sequence (tag Read)
open F1PA.Machine (First size skipped)
local infixr:38 " ⋏ " => Matrix.both
local infixr:36 " ⋎ " => Matrix.either
local infixr:34 " ⟹ " => implies
local infix:50 " ≐ " => Matrix.eq
local infix:50 " ≺ₙ " => Matrix.lt
local postfix:max " ↑ₜ" => Laver.Arith.Term.lift

namespace KB
open LTF.A.Model (lt_trichotomy le_of_not_lt not_lt_of_le le_add_left le_add_right
  fst_lt_pair snd_lt_pair pair_pos lt_asymm zero_lt_succ)
variable {u v w t z l B h e d : M}

variable {m : M}

def Ahead (a b : M) := a ≠ num 0 ∧ (b = num 0 ∨ lt a b)
def Equal (u v i : M) := ∃ a, lt a u ∧ Digit u i a ∧ Digit v i a
def Prefix (u v n : M) := ∀ i, lt i n → Equal u v i
def Different (u v i : M) := ∃ a, lt a u ∧ ∃ b, lt b v ∧
    Digit u i a ∧ Digit v i b ∧ Ahead a b
def Lex (u v : M) := ∃ i, lt i u ∧ Prefix u v i ∧ Different u v i
def Same (u v : M) := ∀ i, Equal u v i
def Less (u v : M) := Lex u v ∨ (Prefix u v (add u v) ∧ lt u v)

def aheadZ (a b : Term n) : Matrix n :=
  negate (a ≐ .num 0) ⋏ (b ≐ .num 0 ⋎ a ≺ₙ b)
def equalZ (u v i : Term n) : Matrix n :=
  .some u (digitZ u↑ₜ i↑ₜ (.var 0) ⋏ digitZ v↑ₜ i↑ₜ (.var 0))
def prefixZ (u v k : Term n) : Matrix n :=
  .every k (equalZ u↑ₜ v↑ₜ (.var 0))
def differentZ (u v i : Term n) : Matrix n :=
  .some u (.some v↑ₜ (digitZ u↑ₜ↑ₜ i↑ₜ↑ₜ (.var 1) ⋏
    digitZ v↑ₜ↑ₜ i↑ₜ↑ₜ (.var 0) ⋏ aheadZ (.var 1) (.var 0)))
def lexZ (u v : Term n) : Matrix n :=
  .some u (prefixZ u↑ₜ v↑ₜ (.var 0) ⋏ differentZ u↑ₜ v↑ₜ (.var 0))
def lessZ (u v : Term n) : Matrix n :=
  lexZ u v ⋎ (prefixZ u v (.add u v) ⋏ u ≺ₙ v)

theorem ok_ahead (x : Fin n → M) (a b : Term n) :
    ok x (aheadZ a b) ↔ Ahead (val x a) (val x b) := by
  simp only [aheadZ,ok_negate,ok_both,ok_either,ok_eq,ok_lt]
  exact Iff.rfl
theorem ok_equal (x : Fin n → M) (u v i : Term n) :
    ok x (equalZ u v i) ↔ Equal (val x u) (val x v) (val x i) := by
  simp only [equalZ,ok_some,ok_both,ok_digit,old]
  exact Iff.rfl
theorem ok_prefix (x : Fin n → M) (u v k : Term n) :
    ok x (prefixZ u v k) ↔ Prefix (val x u) (val x v) (val x k) := by
  simp only [prefixZ,ok_every,ok_equal,old]
  exact Iff.rfl
theorem ok_different (x : Fin n → M) (u v i : Term n) :
    ok x (differentZ u v i) ↔ Different (val x u) (val x v) (val x i) := by
  simp only [differentZ,ok_some,ok_both,ok_digit,ok_ahead,old]
  exact Iff.rfl
theorem ok_lex (x : Fin n → M) (u v : Term n) :
    ok x (lexZ u v) ↔ Lex (val x u) (val x v) := by
  simp only [lexZ,ok_some,ok_both,ok_prefix,ok_different,old]
  exact Iff.rfl
theorem ok_less (x : Fin n → M) (u v : Term n) :
    ok x (lessZ u v) ↔ Less (val x u) (val x v) := by
  simp only [lessZ,ok_either,ok_lex,ok_both,ok_prefix,ok_lt]
  exact Iff.rfl

def wordOrder (m : Nat) : YarnI3.Presentation :=
  present (nodeZ (.num m) (.var 0)) (lessZ (.var 0) (.var 1))

theorem word_domain {m u : Nat} : (wordOrder m).member u ↔ Node m u :=
  (member ..).trans (ok_node _ _ _)
theorem word_less {m u v : Nat} : (wordOrder m).before u v ↔ Less u v :=
  (before ..).trans (ok_less _ _ _)

end KB

end Bounded

end
end YarnI3
