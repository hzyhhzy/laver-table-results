import YarnI3.PRFact
import YarnI3.UpperSerial

/-! Bounded certificates for a row action. Two successful tape verifications are enough, one for the skipped columns and one for the first unsaturated value. -/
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

def pairT (a b : Term n) : Term n := .mul (.pow (.num 2) a) (.add (.mul (.num 2) b) (.num 1))
def succT (a : Term n) : Term n := .add a (.num 1)
def sizeT (a : Term n) : Term n := .pow (.num 2) a

def firstCheck (B i b t : M) :=
  fact B (tag 3 [i,b,S t]) ∧ fact B (tag 2 [i,b,S t,size t])

def firstZ (B i b t : Term n) : Matrix n :=
  factZ B (pairT (.num 3) (pairT i (pairT b (pairT (succT t) (.num 0))))) ⋏
  factZ B (pairT (.num 2) (pairT i (pairT b (pairT (succT t) (pairT (sizeT t) (.num 0))))))

omit [IsPA M] in
theorem ok_first (x : Fin n → M) (B i b t : Term n) :
    ok x (firstZ B i b t) ↔ firstCheck (val x B) (val x i) (val x b) (val x t) := by
  rw [firstZ,ok_both,ok_fact,ok_fact]
  exact Iff.rfl

theorem first_sound {B t : M} (h : firstCheck B i b t) : First i b (S t) :=
  ⟨(skipped ..).mp (fact_sound h.1),size t,fact_sound h.2,pow_lt_pow_two (lt_succ_self t)⟩

theorem first_complete {t : M} (h : First i b (S t)) : Large (fun B => firstCheck B i b t) :=
  (fact_complete ((skipped ..).mpr h.1)).both (fact_complete h.value)

def stepCheck (B i b e c d : M) :=
  ∃ t, lt t B ∧ firstCheck B i b t ∧ (lt c t ∨ (c = t ∧ lt d e))

def stepZ (B i b e c d : Term n) : Matrix n :=
  .some B (firstZ B↑ₜ i↑ₜ b↑ₜ (.var 0) ⋏ (c↑ₜ ≺ₙ .var 0 ⋎ (c↑ₜ ≐ .var 0 ⋏ d↑ₜ ≺ₙ e↑ₜ)))

omit [IsPA M] in
theorem ok_step (x : Fin n → M) (B i b e c d : Term n) :
    ok x (stepZ B i b e c d) ↔ stepCheck (val x B) (val x i) (val x b) (val x e)
      (val x c) (val x d) := by
  simp only [stepZ,ok_some,ok_both,ok_either,ok_first,ok_eq,ok_lt,old]
  exact Iff.rfl

theorem step_sound {B e d : M} (h : stepCheck B i b e c d) : Upper.TailStep i b e c d := by
  obtain ⟨t,_,p,g⟩ := h
  exact ⟨t,first_sound p,g⟩

theorem step_complete {e d : M} (h : Upper.TailStep i b e c d) :
    Large (fun B => stepCheck B i b e c d) := by
  obtain ⟨t,q,u⟩ := h
  exact ((Large.bound t).both (first_complete q)).map fun _ k => ⟨t,k.1,k.2,u⟩

end Bounded

end
end YarnI3
