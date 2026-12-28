import YarnI3.SingleTest

/-! The single test is unconditionally linear. Well-foundedness alone is equivalent to reliability of the entire trace scheme, and hence also to existence of the first yarn as an ordinal. -/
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

open YarnI3.Dyadic
variable {H : Periods}

theorem search_linear (b : Nat) : Linear (searchOrder b).lt := by
  have edge (x y : (searchOrder b).Elem) :
      (searchOrder b).lt x y ↔ y.val < x.val := Bounded.before ..
  exact ⟨fun x p => Nat.lt_irrefl _ ((edge ..).mp p),
    fun p q => (edge ..).mpr (Nat.lt_trans ((edge ..).mp q) ((edge ..).mp p)),
    fun x y => (Nat.lt_trichotomy y.val x.val).imp (edge ..).mpr
      (Or.imp (fun e => Subtype.ext e.symm) (edge ..).mpr)⟩

theorem test_linear : Linear test.lt := by
  apply combined_rep.linear
  rintro (_|k)
  · exact records_linear
  exact search_linear k

theorem test_iff : WellFounded test.lt ↔ Traces.Tests := by
  rw [test,combined_rep.wf_iff]
  constructor
  · intro p
    exact ⟨fun k => ⟨search_linear k,p (k+1)⟩,fun k =>
      ⟨(words_linear k),(records_rep.wf_iff.mp (p 0)) k⟩⟩
  intro h
  rintro (_|k)
  · exact (records_sound h).2
  exact (h.search k).2
where
  words_linear (k : Nat) : Linear (wordOrder (k+1)).lt := by
    have node (x : (wordOrder (k+1)).Elem) := word_domain.mp x.property
    refine ⟨fun x h => Less.irrefl (word_less.mp h),?_,?_⟩
    · exact fun {x y z} a b => word_less.mpr
        (Less.trans (node x) (node y) (node z) (word_less.mp a) (word_less.mp b))
    exact fun x y => (linear_external (node x) (node y)).imp word_less.mpr
      (Or.imp Subtype.ext word_less.mpr)

theorem test_iff_trace : WellFounded test.lt ↔ Traces.Reliable :=
  test_iff.trans Traces.reliable_iff_tests.symm

theorem test_iff_segment : WellFounded test.lt ↔ SegmentTheory.Reliable :=
  test_iff_trace.trans SegmentTheory.reliable_iff_trace.symm

theorem test_iff_exists : WellFounded test.lt ↔ ∃ H : Periods, WellFounded (yarn H).lt :=
  test_iff.trans tests_iff

theorem test_sound (R : Traces.Reliable) : test.sound :=
  ⟨test_linear,test_iff_trace.mpr R⟩

theorem records_above_yarn (wf : WellFounded (yarn H).lt) (s : whole.sound) :
    LTY H wf < WO.typeOf (whole.order s) := by
  have R := Traces.tests (Traces.reliable_of_wf wf)
  apply WO.type_lt.mpr
  exact WO.le_lt (WO.type_le.mp (below_words wf R)) (WO.sup_lt_iff.mpr
    ⟨records.top,fun k => records_rep.cut k (R.words k) s⟩)

theorem test_above_records (s : whole.sound) (t : test.sound) :
    WO.typeOf (whole.order s) < WO.typeOf (test.order t) :=
  WO.type_lt.mpr ⟨combined.top,combined_rep.cut 0 s t⟩

end Series

end KB

end Bounded

end
end YarnI3
