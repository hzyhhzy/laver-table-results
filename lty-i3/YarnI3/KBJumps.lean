import YarnI3.KBStop

/-! Fill an arbitrary sequence of drops with genuine one-stage moves. The second coordinate counts down to the next required strict drop and can be reset only on such a drop. -/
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

open YarnI3.Dyadic

structure Aim (H : Periods) (p : Nat → Coord) (i : Nat) where
  j : Nat
  b : Nat
  later : i < (p j).1
  below : (p j).2 < (yarn H).push i (p j).1 b

variable {H : Periods} {p : Nat → Coord}

def Aim.wait {i : Nat} (x : Aim H p i) := (p x.j).1 - i

theorem Aim.advance {i : Nat} (x : Aim H p i) (steps : ∀ j, (yarn H).Jump (p (j+1)) (p j)) :
    ∃ y : Aim H p (i+1), Upper.TailStep i x.b x.wait y.b y.wait := by
  obtain ⟨j,b,l,g⟩ := x
  rcases Nat.eq_or_lt_of_le (show i+1 ≤ (p j).1 from l) with q|q
  · have a := (steps j).1
    have h := (steps j).2
    rw [← q] at a h g
    rw [Tower.push_one] at g
    have f : (p (j+1)).2 < (yarn H).push (i+1) (p (j+1)).1 (p j).2 := by
      rw [h]; exact Nat.lt_succ_self _
    exact ⟨⟨j+1,(p j).2,a,f⟩,row H i b,first_hit H _ _,.inl g⟩
  have t : (p j).2 < (yarn H).push (i+1) (p j).1 (row H i b) := by
    rw [← show (yarn H).push i (i+1) b = row H i b from (yarn H).push_one _ _,
      Tower.push_comp _ (Nat.le_succ _) (Nat.le_of_lt q)]
    exact g
  refine ⟨⟨j,row H i b,q,t⟩,row H i b,first_hit H _ _,.inr ⟨rfl,?_⟩⟩
  change (p j).1 - (i+1) < (p j).1 - i
  omega

theorem from_jumps (steps : ∀ j, (yarn H).Jump (p (j+1)) (p j)) :
    ∃ b e, Run b e := by
  let init : Aim H p 0 := ⟨1,(p 1).2+1,Nat.lt_of_le_of_lt (Nat.zero_le _) (steps 0).1,
    Nat.lt_of_lt_of_le (Nat.lt_succ_self _) ((yarn H).push_ge _ _ _)⟩
  let seq : (i : Nat) → Aim H p i :=
    Nat.rec (motive:=fun i => Aim H p i) init (fun _ x => Classical.choose (x.advance steps))
  exact ⟨fun i => (seq i).b,fun i => (seq i).wait,
    fun i => Classical.choose_spec ((seq i).advance steps)⟩

theorem wf (R : SegmentTheory.Reliable) (H : Periods) : WellFounded (yarn H).lt := by
  apply (yarn H).wf_iff_no_run.mpr
  intro p h
  obtain ⟨_,_,run⟩ := from_jumps h
  exact no_run R run

theorem existence (R : SegmentTheory.Reliable) :
    ∃ H : Periods, WellFounded (yarn H).lt := ⟨periods R,wf R _⟩

end KB

end Bounded

end
end YarnI3
