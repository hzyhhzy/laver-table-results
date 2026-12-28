import YarnI3.PRLogic
import F1PA.Heights

/-! One bounded matrix for arbitrary rows of the F1 tape, with no evaluation of a syntactic Gödel number by normalization. -/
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

open LaverReflection (slot someF tape)
open LTF.A.Model.Sequence (Prov stable_slot)
open LTF.A.Model.Cutoff (Large)
open F1PA (Positive f1Rule)

def machineForm : Form 1 := (someF fun d => tape f1Rule d (slot 0)) 1
def machinePositive := Positive.parse machineForm

set_option maxHeartbeats 6000000 in
theorem parsed : machinePositive.formula = machineForm := by rfl

omit [IsPA M] in
theorem program_sat (a : M) :
    sat (fun _ : Fin 1 => a) machinePositive.formula ↔ Prov F1PA.Machine.step a := by
  rw [parsed]
  exact F1PA.Machine.eq_prov _ (stable_slot (by decide : 0 < 1))

def fact (B a : M) := F1PA.Internal.bounded machinePositive (fun _ => a) B

def factZ (B a : Term n) : Matrix n := machinePositive.bound (fun _ => a) B

omit [IsPA M] in
theorem ok_fact (x : Fin n → M) (B a : Term n) : ok x (factZ B a) ↔ fact (val x B) (val x a) :=
  F1PA.Internal.bounded_iff machinePositive (fun _ => a) x B

theorem fact_sound (h : fact b a) : Prov F1PA.Machine.step a := by
  let s : Laver.Arith.Sub 1 2 := fun _ => .var 1
  let ρ := cons b (cons a Fin.elim0)
  have q := (F1PA.Internal.bounded_iff machinePositive s ρ (.var 0)).mpr h
  have k : sat ρ (machinePositive.formula.sub s) :=
    LTF.A.Model.sound (machinePositive.weaken s (.var 0)) ρ q
  rw [LTF.A.Model.sat_sub] at k
  exact (program_sat a).mp k

theorem fact_complete (h : Prov F1PA.Machine.step a) : Large (fun B => fact B a) :=
  F1PA.Internal.enough _ _ ((program_sat a).mpr h)

end Bounded

end
end YarnI3
