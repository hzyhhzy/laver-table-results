import YarnI3.KBEncode

/-! An infinite run produces an external descending sequence of verifiably well-formed, independently coded words. Only the order of the single starting width is needed. -/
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

variable {b e : Nat → Nat} {m : Nat}

theorem coded_to {n : Nat} (run : RunTo b e n) (start : b 0 < m) :
    ∃ u, Node m u ∧ Records b e n u := by
  obtain ⟨u,d,⟨B,c,r⟩,h⟩ := finite_record run
  obtain ⟨hn,hB,hc,_⟩ := fits_of_eq r
  refine ⟨u,⟨n,hn,⟨B,hB,c,hc,r⟩,fun i k => ?_⟩,d⟩
  have t := d.1 i k
  refine ⟨_,lt_trans (fst_lt_pair ..) t.bound,_,lt_trans (snd_lt_pair ..) t.bound,t,?_,?_⟩
  · rintro rfl
    exact start
  rcases Nat.eq_or_lt_of_le (show i+1 ≤ n from k) with a|a
  · left
    exact (show Digit u (i+1) (num 0) by rw [a]; exact d.2)
  have q := d.1 _ a
  exact .inr ⟨_,lt_trans (fst_lt_pair ..) q.bound,_,lt_trans (snd_lt_pair ..) q.bound,q,h _ a⟩

theorem coded (run : Run b e) (start : b 0 < m) (n : Nat) :
    ∃ u, Node m u ∧ Records b e n u :=
  coded_to (fun i _ => run i) start

theorem grows {n u v : Nat} (p : Records b e n u) (q : Records b e (n+1) v) : Less v u :=
  .inl (lex (i:=n) (fun i t => (q.1 i (Nat.lt_succ_of_lt t)).equal (p.1 _ t))
    (diff (q.1 n (Nat.lt_succ_self _)) p.2 ⟨nonzero_pair _ _,.inl rfl⟩))

theorem no_run_from (sound : (wordOrder m).sound) (start : b 0 < m) (run : Run b e) :
    False := by
  let seq := fun n => Classical.choose (coded run start n)
  have spec (n) : Node m (seq n) ∧ Records b e n (seq n) :=
    Classical.choose_spec (coded run start n)
  apply no_infinite sound.2 (fun n => ⟨seq n,word_domain.mpr (spec n).1⟩)
  exact fun n => word_less.mpr (grows (spec n).2 (spec (n+1)).2)

theorem no_run (R : SegmentTheory.Reliable) (run : Run b e) : False :=
  no_run_from (R _ (word_proved (Nat.succ_pos (b 0)))) (Nat.lt_succ_self _) run

end KB

end Bounded

end
end YarnI3
