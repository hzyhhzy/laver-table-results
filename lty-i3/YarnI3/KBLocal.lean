import YarnI3.KBOrder

/-! Each prefix, decoded entry, and unsuccessful cone is a local predicate of the original set model. The range set parameter can be arbitrary. -/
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

variable (A : World X) {I : Type} {Γ : Scope I X} {f g h s : I → A.NatIn}

abbrev Input (Γ : Scope I X) (f : I → A.NatIn) := Var Γ (fun e => A.presentation.bar (f e))

theorem local₂ (d : Input A Γ f) (e : Input A Γ g) (p : Matrix 2) :
    Local A.rel Γ (fun v => ok (two (f v) (g v)) p) := by
  apply Local.sat_formula A.presentation
  exact Fin.cases d (Fin.cases e (fun j => Fin.elim0 j))

theorem local₃ (d : Input A Γ f) (e : Input A Γ g) (t : Input A Γ h) (p : Matrix 3) :
    Local A.rel Γ (fun v => ok (cons (f v) (two (g v) (h v))) p) := by
  apply Local.sat_formula A.presentation
  exact Fin.cases d (Fin.cases e (Fin.cases t (fun j => Fin.elim0 j)))

theorem local_digit (d : Input A Γ f) (e : Input A Γ g) (t : Input A Γ h) :
    Local A.rel Γ (fun v => Digit (f v) (g v) (h v)) :=
  (local₃ A d e t (digitZ (.var 0) (.var 1) (.var 2))).change (fun _ => ok_digit ..)

theorem local_pair_digit (d : Input A Γ f) (e : Input A Γ g) (t : Input A Γ h) (u : Input A Γ s) :
    Local A.rel Γ (fun v => Digit (f v) (g v) (pair (h v) (s v))) := by
  let p := digitZ (Term.var (0 : Fin 4)) (.var 1) (pairT (.var 2) (.var 3))
  let σ := fun v => cons (f v) (cons (g v) (two (h v) (s v)))
  have q : Local A.rel Γ (fun v => ok (σ v) p) := by
    apply Local.sat_formula A.presentation
    exact Fin.cases d (Fin.cases e (Fin.cases t (Fin.cases u (fun j => Fin.elim0 j))))
  exact q.change fun _ => ok_digit ..

theorem local_prefix (d : Input A Γ f) (e : Input A Γ g) (t : Input A Γ h) :
    Local A.rel Γ (fun v => Prefix (f v) (g v) (h v)) :=
  (local₃ A d e t (prefixZ (.var 0) (.var 1) (.var 2))).change (fun _ => ok_prefix ..)

theorem local_less (d : Input A Γ f) (e : Input A Γ g) :
    Local A.rel Γ (fun v => Less (f v) (g v)) :=
  (local₂ A d e (lessZ (.var 0) (.var 1))).change (fun _ => ok_less ..)

def InCone (D : X) (u i v : A.NatIn) := A.rel v.val D ∧ Prefix u v i

def Bad (D : X) (u i : A.NatIn) := A.rel u.val D ∧
  ∀ v, InCone A D u i v → ∃ w, InCone A D u i w ∧ Less w v

variable (D : X)

theorem local_cone (d : Input A Γ f) (e : Input A Γ g) (t : Input A Γ h) :
    Local A.rel Γ (fun v => InCone A D (f v) (g v) (h v)) :=
  (Local.mem t (.const _)).both (local_prefix A d t e)

theorem local_bad (d : Input A Γ f) (e : Input A Γ g) :
    Local A.rel Γ (fun v => Bad A D (f v) (g v)) := by
  unfold Bad
  apply Local.both (Local.mem d (.const _))
  apply Local.forallM A.presentation
  apply Local.imp (local_cone A D d.wk e.wk (Var.top _))
  apply Local.existsM A.presentation
  exact (local_cone A D d.wk.wk e.wk.wk (Var.top _)).both
    (local_less A (Var.top _) (Var.top _).wk)

theorem local_next_bad (d : Input A Γ f) (e : Input A Γ g) :
    Local A.rel Γ (fun v => Bad A D (f v) (S (g v))) := by
  apply Local.change (P:=fun v => ∃ i, S (g v) = i ∧ Bad A D (f v) i)
  · apply Local.existsM A.presentation
    exact (Local.succM A.presentation e.wk (Var.top _)).both (local_bad A D d.wk (Var.top _))
  intro v
  exact ⟨fun ⟨_,q,h⟩ => q.symm ▸ h,fun h => ⟨_,rfl,h⟩⟩

def Live (i b e : A.NatIn) := ∃ u, Bad A D u (S i) ∧ Digit u i (pair b e)

theorem local_live : Upper.LocalFamily A.presentation (Live A D) := by
  intro I Γ i b e u v w
  unfold Live
  apply Local.existsM A.presentation
  exact (local_next_bad A D (Var.top _) u.wk).both
    (local_pair_digit A (Var.top _) u.wk v.wk w.wk)

end KB

end Bounded

end
end YarnI3
