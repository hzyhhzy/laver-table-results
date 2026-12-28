import YarnI3.KBValid

/-! Finite initial segments have explicit numerical codes. The same bound covers all checked machine traces, and the comparison ignores the choice of base. -/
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

theorem common (P : Nat → Nat → Prop) (h : ∀ i, Large (P i)) (n : Nat) :
    Large (fun B => ∀ i, i < n → P i B) := by
  induction n with
  | zero => exact ⟨0,fun _ _ i l => (Nat.not_lt_zero i l).elim⟩
  | succ n ih =>
    apply (ih.both (h n)).map
    intro B g i l
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ l) with rfl|k
    · exact g.2
    exact g.1 i k

theorem list_code (f : Nat → Nat) {B : Nat} (big : 1 < B) (n : Nat)
    (small : ∀ i, i < n → f i < B) :
    ∃ c, lt c (pow B n) ∧ ∀ i, i < n → Read B c i (f i) := by
  induction n with
  | zero =>
    refine ⟨0,?_,fun i l => (Nat.not_lt_zero i l).elim⟩
    change lt (num 0) (pow B (num 0))
    rw [pow_zero]
    exact LTF.A.Model.zero_lt_one
  | succ n ih =>
    obtain ⟨c,hc,h⟩ := ih (fun i l => small i (Nat.lt_succ_of_lt l))
    obtain ⟨p,q⟩ := LTF.A.Model.Sequence.single (B:=B) (x:=f n) (small _ (Nat.lt_succ_self _))
    obtain ⟨v,t,g,s⟩ := LTF.A.Model.Sequence.append big hc p
    refine ⟨v,t,fun i l => ?_⟩
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ l) with rfl|k
    · exact s _ _ q
    exact g i k _ (h i k)

def Run (b e : Nat → Nat) :=
  ∀ i, Upper.TailStep i (b i) (e i) (b (i+1)) (e (i+1))

def Records (b e : Nat → Nat) (n u : Nat) :=
  (∀ i, i < n → Digit u i (pair (b i) (e i))) ∧ Digit u n (num 0)

def RunTo (b e : Nat → Nat) (n : Nat) :=
  ∀ i, i+1 < n → Upper.TailStep i (b i) (e i) (b (i+1)) (e (i+1))

theorem finite_record {b e : Nat → Nat} {n : Nat} (run : RunTo b e n) :
    ∃ u, Records b e n u ∧ (∃ B c, u = pack n B c) ∧
      ∀ i, i+1 < n → stepCheck u i (b i) (e i) (b (i+1)) (e (i+1)) := by
  obtain ⟨z,h⟩ := common (fun i B => i+1 < n → stepCheck B i (b i) (e i) (b (i+1)) (e (i+1)))
    (by
      intro i
      by_cases hi : i+1 < n
      · exact (step_complete (run i hi)).map (fun _ h _ => h)
      exact ⟨0,fun _ _ h => (hi h).elim⟩) n
  let f := fun i => pair (b i) (e i)
  obtain ⟨y,t⟩ := common (fun i B => lt (f i) B) (fun i => Large.bound (f i)) n
  let B := y + z + 2
  obtain ⟨c,_,d⟩ := list_code f (B:=B) (by omega) n (t B (show y < B by omega))
  let u := pack n B c
  have q := fits n B c
  have l : z < B := by omega
  refine ⟨u,⟨fun i k => ?_,?_⟩,⟨B,c,rfl⟩,fun i k => h u (lt_trans l q.2.1) i (Nat.lt_of_succ_lt k) k⟩
  · exact (at_pack q.2.2.2).mpr (.inl ⟨k,d _ k⟩)
  exact (at_pack q.2.2.2).mpr (.inr ⟨lt_irrefl _,rfl⟩)

end KB

end Bounded

end
end YarnI3
