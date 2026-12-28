import YarnI3.KBDigits

/-! Admissibility of words is checked at each internal index. A position carries its own remaining delay. The filtering test requires only bounded computation witnesses. -/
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

def Next (u i b e : M) :=
  Digit u (S i) (num 0) ∨ ∃ c, lt c u ∧ ∃ d, lt d u ∧
    Digit u (S i) (pair c d) ∧ stepCheck u i b e c d

def Row (m u i : M) :=
  ∃ b, lt b u ∧ ∃ e, lt e u ∧ Digit u i (pair b e) ∧
    (i = num 0 → lt b m) ∧ Next u i b e

def Node (m u : M) :=
  ∃ l, lt l u ∧ (∃ B, lt B u ∧ ∃ c, lt c u ∧ u = pack l B c) ∧
    ∀ i, lt i l → Row m u i

def nextZ (u i b e : Term n) : Matrix n :=
  digitZ u (succT i) (.num 0) ⋎ .some u (.some u↑ₜ
    (digitZ u↑ₜ↑ₜ (succT i↑ₜ↑ₜ) (pairT (.var 1) (.var 0)) ⋏
      stepZ u↑ₜ↑ₜ i↑ₜ↑ₜ b↑ₜ↑ₜ e↑ₜ↑ₜ (.var 1) (.var 0)))

def rowZ (m u i : Term n) : Matrix n :=
  .some u (.some u↑ₜ (digitZ u↑ₜ↑ₜ i↑ₜ↑ₜ (pairT (.var 1) (.var 0)) ⋏
    (i↑ₜ↑ₜ ≐ .num 0 ⟹ .var 1 ≺ₙ m↑ₜ↑ₜ) ⋏ nextZ u↑ₜ↑ₜ i↑ₜ↑ₜ (.var 1) (.var 0)))

def nodeZ (m u : Term n) : Matrix n :=
  .some u (.some u↑ₜ (.some u↑ₜ↑ₜ (u↑ₜ↑ₜ↑ₜ ≐ packT (.var 2) (.var 1) (.var 0))) ⋏
    .every (.var 0) (rowZ m↑ₜ↑ₜ u↑ₜ↑ₜ (.var 0)))

theorem ok_next (x : Fin n → M) (u i b e : Term n) :
    ok x (nextZ u i b e) ↔ Next (val x u) (val x i) (val x b) (val x e) := by
  simp only [nextZ,ok_either,ok_both,ok_some,ok_digit,ok_step,succT,pairT,val,old]
  exact Iff.rfl

theorem ok_row (x : Fin n → M) (m u i : Term n) :
    ok x (rowZ m u i) ↔ Row (val x m) (val x u) (val x i) := by
  simp only [rowZ,ok_both,ok_some,ok_digit,ok_next,ok_implies,ok_eq,ok_lt,old]
  exact Iff.rfl

theorem ok_node (x : Fin n → M) (m u : Term n) :
    ok x (nodeZ m u) ↔ Node (val x m) (val x u) := by
  simp only [nodeZ,ok_some,ok_both,ok_eq,ok_every,ok_row,old]
  exact Iff.rfl

theorem Node.total (h : Node m u) (i : M) : ∃ v, Digit u i v := by
  obtain ⟨l,_,⟨B,_,c,_,q⟩,D⟩ := h
  by_cases a : lt i l
  · obtain ⟨b,_,e,_,d,_⟩ := D i a
    exact ⟨_,d⟩
  exact ⟨_,(at_pack q).mpr (.inr ⟨a,rfl⟩)⟩

theorem Node.row (h : Node m u) (q : Digit u i v) (p : v ≠ num 0) : Row m u i := by
  obtain ⟨l,_,⟨B,_,c,_,eq⟩,D⟩ := h
  exact D _ (((at_pack eq).mp q).resolve_right (fun t => p t.2)).1

theorem Node.ended (h : Node m u) (q : Digit u i (num 0)) (p : le i j) :
    Digit u j (num 0) := by
  obtain ⟨l,_,⟨B,_,c,_,eq⟩,D⟩ := h
  apply (at_pack eq).mpr
  refine .inr ⟨fun t => ?_,rfl⟩
  obtain ⟨b,_,e,_,d,_⟩ := D _ (lt_of_le_of_lt p t)
  exact nonzero_pair _ _ (d.unique q)

theorem Node.starts (h : Node m u) (q : Digit u (num 0) (pair b e)) : lt b m := by
  obtain ⟨a,_,d,_,s,t,_⟩ := h.row q (nonzero_pair _ _)
  obtain ⟨rfl,rfl⟩ := pair_inj (s.unique q)
  exact t rfl

theorem Node.step (h : Node m u) (q : Digit u i (pair b e)) (g : Digit u (S i) (pair c d)) :
    Upper.TailStep i b e c d := by
  obtain ⟨a,_,d',_,s,_,u⟩ := h.row q (nonzero_pair _ _)
  obtain ⟨rfl,rfl⟩ := pair_inj (s.unique q)
  rcases u with z|⟨_,_,_,_,v,t⟩
  · exact (nonzero_pair _ _ (g.unique z)).elim
  obtain ⟨rfl,rfl⟩ := pair_inj (v.unique g)
  exact step_sound t

end KB

end Bounded

end
end YarnI3
