import YarnI3.SumExternal

/-! A single primitive recursive linear order combining all record tests and all termination searches. Its syntax does not call the limit action or assume that the periods are unbounded. -/
namespace YarnI3
open F1PA.Sets hiding pair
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

namespace Series

def pending (i x : Term n) : Matrix n :=
  negate (.some x (firstZ x↑ₜ (.num 0) i↑ₜ (.var 0)))

theorem ok_pending (e : Fin n → M) (i x : Term n) :
    ok e (pending i x) ↔ Searching (val e i) (val e x) := by
  simp only [pending,ok_negate,ok_some,ok_first,old]
  exact Iff.rfl

def combined : Family where
  base i x := (i ≐ .num 0 ⋏ records.memberZ x) ⋎
    .some i (i↑ₜ ≐ succT (.var 0) ⋏ pending (.var 0) x↑ₜ)
  cmp i x y := (i ≐ .num 0 ⋏ records.beforeZ x y) ⋎ (negate (i ≐ .num 0) ⋏ y ≺ₙ x)
  P i x := (i = num 0 ∧ records.Member x) ∨ (∃ b, lt b i ∧ i = S b ∧ Searching b x)
  R i x y := (i = num 0 ∧ records.Before x y) ∨ (i ≠ num 0 ∧ lt y x)
  ok_base e i x := by
    simp only [ok_either,ok_eq,ok_both,ok_some,records.member_iff,ok_pending,old,succT,val]
    exact Iff.rfl
  ok_cmp e i x y := by
    simp only [ok_both,ok_either,ok_eq,ok_negate,ok_lt,records.before_iff]
    exact Iff.rfl

abbrev test : YarnI3.Presentation := combined.whole

theorem dom_zero (x : M) : combined.P (num 0) x ↔ records.Member x := by
  constructor
  · rintro (⟨_,a⟩|⟨b,z,_⟩)
    · exact a
    exact (not_lt_zero _ z).elim
  exact fun h => .inl ⟨rfl,h⟩

theorem dom_next (i x : M) : combined.P (S i) x ↔ Searching i x := by
  constructor
  · rintro (⟨a,_⟩|⟨b,_,g,h⟩)
    · exact (succ_ne_zero _ a).elim
    exact (succ_inj g).symm ▸ h
  exact fun h => .inr ⟨_,lt_succ_self _,rfl,h⟩

omit [IsPA M] in
theorem cmp_zero (x y : M) : combined.R (num 0) x y ↔ records.Before x y :=
  ⟨fun e => (e.resolve_right (fun h => h.1 rfl)).2,fun q => .inl ⟨rfl,q⟩⟩

theorem cmp_next (i x y : M) : combined.R (S i) x y ↔ lt y x :=
  ⟨fun e => (e.resolve_left (fun h => succ_ne_zero _ h.1)).2,fun q => .inr ⟨succ_ne_zero _,q⟩⟩

def series : Nat → YarnI3.Presentation
  | 0 => whole
  | i+1 => searchOrder i

theorem combined_rep : Represents combined series := by
  constructor
  · rintro (_|i) x
    · exact records.member.trans (dom_zero _).symm
    exact ((Bounded.member ..).trans (ok_search i x)).trans (dom_next i x).symm
  rintro (_|i) x y
  · exact records.before.trans (cmp_zero ..).symm
  exact (Bounded.before ..).trans (cmp_next i x y).symm

end Series

end KB

end Bounded

end
end YarnI3
