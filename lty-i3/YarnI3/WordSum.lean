import YarnI3.AllWidths

/-! Compile the ordinal sum of any uniformly presented family and adjoin a last point. Positive codes carry summand and element, and zero is the last point. -/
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

structure Family where
  base : ∀ {n : Nat}, Term n → Term n → Matrix n
  cmp : ∀ {n : Nat}, Term n → Term n → Term n → Matrix n
  P : ∀ {M : Type} [Ops M], M → M → Prop
  R : ∀ {M : Type} [Ops M], M → M → M → Prop
  ok_base : ∀ {M : Type} [Ops M] [IsPA M] {n : Nat} (e : Fin n → M) (i x : Term n),
    ok e (base i x) ↔ P (val e i) (val e x)
  ok_cmp : ∀ {M : Type} [Ops M] [IsPA M] {n : Nat} (e : Fin n → M) (i x y : Term n),
    ok e (cmp i x y) ↔ R (val e i) (val e x) (val e y)

def records : Family where
  base i u := nodeZ (succT i) u
  cmp _ u v := lessZ u v
  P i u := Node (S i) u
  R _ u v := Less u v
  ok_base e i x := by
    rw [ok_node]
    exact Iff.rfl
  ok_cmp e _ x y := ok_less e x y

namespace Family
variable (F : Family)

def Body (x : M) := ∃ i u, x = pair i u ∧ F.P i u
def Earlier (i u j v : M) := lt i j ∨ (i = j ∧ F.R i u v)
def Prior (x y : M) := ∃ i u j v, x = pair i u ∧ y = pair j v ∧ F.Earlier i u j v
def Member (x : M) := x = num 0 ∨ F.Body x
def Before (x y : M) := (x ≠ num 0 ∧ y = num 0) ∨ F.Prior x y

def bodyZ (x : Term n) : Matrix n :=
  .some x (.some x↑ₜ (x↑ₜ↑ₜ ≐ pairT (.var 1) (.var 0) ⋏ F.base (.var 1) (.var 0)))

def priorZ (x y : Term n) : Matrix n :=
  .some x (.some x↑ₜ (.some y↑ₜ↑ₜ (.some y↑ₜ↑ₜ↑ₜ
    (x↑ₜ↑ₜ↑ₜ↑ₜ ≐ pairT (.var 3) (.var 2) ⋏ y↑ₜ↑ₜ↑ₜ↑ₜ ≐ pairT (.var 1) (.var 0) ⋏
    (.var 3 ≺ₙ .var 1 ⋎ (.var 3 ≐ .var 1 ⋏ F.cmp (.var 3) (.var 2) (.var 0)))))))

def memberZ (x : Term n) : Matrix n := x ≐ .num 0 ⋎ F.bodyZ x
def beforeZ (x y : Term n) : Matrix n :=
  (negate (x ≐ .num 0) ⋏ y ≐ .num 0) ⋎ F.priorZ x y

theorem body_iff (e : Fin n → M) (x : Term n) :
    ok e (F.bodyZ x) ↔ F.Body (val e x) := by
  simp only [bodyZ,ok_some,ok_both,ok_eq,F.ok_base,pairT,old,val]
  change (∃ i, lt i (val e x) ∧ ∃ u, lt u (val e x) ∧
    val e x = pair i u ∧ F.P i u) ↔ _
  constructor
  · exact fun ⟨i,_,u,_,p⟩ => ⟨i,u,p⟩
  rintro ⟨i,u,p,q⟩
  rw [p]
  exact ⟨_,fst_lt_pair i u,_,snd_lt_pair i u,rfl,q⟩

theorem prior_iff (e : Fin n → M) (x y : Term n) :
    ok e (F.priorZ x y) ↔ F.Prior (val e x) (val e y) := by
  simp only [priorZ,ok_some,ok_both,ok_either,ok_lt,ok_eq,F.ok_cmp,pairT,old,val]
  change (∃ i, lt i (val e x) ∧ ∃ u, lt u (val e x) ∧ ∃ j, lt j (val e y) ∧
    ∃ v, lt v (val e y) ∧ val e x = pair i u ∧ val e y = pair j v ∧ F.Earlier i u j v) ↔ _
  constructor
  · exact fun ⟨i,_,u,_,j,_,v,_,p⟩ => ⟨i,u,j,v,p⟩
  rintro ⟨i,u,j,v,p,q,h⟩
  rw [p,q]
  exact ⟨_,fst_lt_pair i u,_,snd_lt_pair i u,_,fst_lt_pair j v,_,snd_lt_pair j v,rfl,rfl,h⟩

theorem member_iff (e : Fin n → M) (x : Term n) :
    ok e (F.memberZ x) ↔ F.Member (val e x) := by
  simp only [memberZ,ok_either,ok_eq,F.body_iff]
  exact Iff.rfl

theorem before_iff (e : Fin n → M) (x y : Term n) :
    ok e (F.beforeZ x y) ↔ F.Before (val e x) (val e y) := by
  simp only [beforeZ,ok_either,ok_both,ok_negate,ok_eq,F.prior_iff]
  exact Iff.rfl

def whole : YarnI3.Presentation := present (F.memberZ (.var 0)) (F.beforeZ (.var 0) (.var 1))

theorem member {x : Nat} : F.whole.member x ↔ F.Member x :=
  (Bounded.member ..).trans (F.member_iff _ _)
theorem before {x y : Nat} : F.whole.before x y ↔ F.Before x y :=
  (Bounded.before ..).trans (F.before_iff _ _ _)

end Family

abbrev whole := records.whole

end Series

end KB

end Bounded

end
end YarnI3
