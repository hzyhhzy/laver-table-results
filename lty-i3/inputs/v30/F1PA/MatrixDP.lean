import F1PA.Verdict
/-! Arithmetic definitions for the induction on substitution tapes. -/
namespace F1PA.Reading.Matrix
open LTF.A.Model LTF.A.Model.Cutoff
open LTF.A.Model.Sequence (Prov tag)
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 6000
variable {M : Type} [Ops M]
variable {a b c d e f g h i j k l n m x y z q t u v w p r s B : M}

macro "matrix_def" : tactic =>
  `(tactic| repeat' first
    | apply LTF.A.Model.dt_var
    | apply LTF.A.Model.dt_const
    | apply LTF.A.Model.dt_pair
    | apply LTF.A.Model.dt_add
    | apply LTF.A.Model.dt_mul
    | apply LTF.A.Model.dt_pow
    | apply LTF.A.Model.dp_tb
    | apply LTF.A.Model.dp_mark
    | apply LTF.A.Model.dp_eq
    | apply LTF.A.Model.dp_lt
    | apply LTF.A.Model.dp_not
    | apply LTF.A.Model.dp_and
    | apply LTF.A.Model.dp_or
    | apply LTF.A.Model.dp_iff
    | apply LTF.A.Model.dp_imp
    | apply LTF.A.Model.dp_all
    | apply LTF.A.Model.dp_ex)

def SoundTable (B s u _ : M) := Closed B s u
def ExactTable (B s u _ : M) := Accurate B B s u
theorem false_def {n : Nat} : DP (M:=M) (n:=n) (fun _ => False) := by
  have m := dp_eq (n:=n) (dt_const (num 0 : M)) (dt_const (num 0))
  simpa using dp_not m
theorem true_def {n : Nat} : DP (M:=M) (n:=n) (fun _ => True) := by
  simpa using (dp_eq (n:=n) (dt_const (num 0 : M)) (dt_const (num 0)))

theorem sound_def : Definable₄ (SoundTable (M:=M)) := by
  unfold Definable₄ SoundTable Closed Atomic Binary Binder Rule Value
  matrix_def
  all_goals first | exact false_def | exact true_def

theorem exact_def : Definable₄ (ExactTable (M:=M)) := by
  unfold Definable₄ ExactTable Accurate Entry Ready
  matrix_def
  all_goals first | exact false_def | exact true_def

variable {k : Nat} {a' b' c' d' : (Fin k → M) → M}
theorem dp_closed (r : DT a') (t : DT b') (s : DT c') :
    DP (fun e => Closed (a' e) (b' e) (c' e)) := app₄ sound_def r t s (dt_const (num 0))

theorem dp_accurate (r : DT a') (t : DT b') (s : DT c') :
    DP (fun e => Accurate (a' e) (a' e) (b' e) (c' e)) :=
  app₄ (R:=ExactTable) exact_def r t s (dt_const (num 0))

theorem holds_def : Definable₂ (Holds (M:=M)) := by
  unfold Definable₂ Holds
  apply dp_ex
  apply dp_and (dp_lt (dt_var 1) (dt_var 0))
  apply dp_and (dp_lt (dt_var 2) (dt_var 0))
  apply dp_all; apply dp_imp
  · matrix_def
  apply dp_all; apply dp_imp
  · matrix_def
  apply dp_imp (dp_closed (dt_var 2) (dt_var 1) (dt_var 0))
  matrix_def


theorem dp_holds (a : DT a') (b : DT b') : DP (fun e => Holds (a' e) (b' e)) :=
  app₂ holds_def a b

macro "matrix_logic" : tactic =>
  `(tactic| repeat' first
    | apply LTF.A.Model.dt_var
    | apply LTF.A.Model.dt_const
    | apply LTF.A.Model.dt_pair
    | apply LTF.A.Model.dt_add
    | apply LTF.A.Model.dt_mul
    | apply LTF.A.Model.dt_pow
    | apply F1PA.Reading.Matrix.dp_holds
    | apply F1PA.Reading.Matrix.dp_accurate
    | apply F1PA.Reading.Matrix.dp_closed
    | apply LTF.A.Model.dp_tb
    | apply LTF.A.Model.dp_mark
    | apply LTF.A.Model.dp_eq
    | apply LTF.A.Model.dp_lt
    | apply LTF.A.Model.dp_not
    | apply LTF.A.Model.dp_and
    | apply LTF.A.Model.dp_or
    | apply LTF.A.Model.dp_iff
    | apply LTF.A.Model.dp_imp
    | apply LTF.A.Model.dp_all
    | apply LTF.A.Model.dp_ex)


def Agree (p s q t : M) := Verdict p s (Holds q t) ∧ Verdict q t (Holds q t)
theorem agree_def : Definable₄ (Agree (M:=M)) := by
  unfold Definable₄ Agree Verdict Large Marked Value
  matrix_logic

theorem twin_def : Definable₄ (Twin (M:=M)) := by
  unfold Definable₄ Twin Term Large
  matrix_logic

theorem frame_def : Definable₄ (Frames (M:=M)) := by
  unfold Definable₄ Frames Gets Drops DropClosed
  matrix_def

theorem two_def (x a y b : M) :
    Definable₂ (fun i B => Marked x (pair i a) B (Holds y (pair i b))) := by
  unfold Definable₂ Marked Value
  matrix_logic


end
end F1PA.Reading.Matrix

