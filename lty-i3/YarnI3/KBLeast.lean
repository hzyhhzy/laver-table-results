import YarnI3.KBLocal

/-! A nonempty cone with no least word has a narrower cone with the same defect. Two internal least-number arguments distinguish the terminal marker from positive digits. -/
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

variable {A : World X} {D : X} {m i u v a : A.NatIn}

def Available (A : World X) (D : X) (u i a : A.NatIn) :=
  lt (num 0) a ∧ ∃ v, InCone A D u i v ∧ Digit v i a

theorem local_available : Local A.rel (Root A.presentation.bar) (Available A D u i) := by
  unfold Available
  apply Local.both (Local.lt A.presentation (.const _) (Var.root _))
  apply Local.existsM A.presentation
  exact (local_cone A D (.const _) (.const _) (Var.top _)).both
    (local_digit A (Var.top _) (.const _) (Var.root _).wk)

variable (sub : ∀ x : A.NatIn, A.rel x.val D → Node m x)
include sub

theorem occupied (h : Bad A D u i) : ∃ a, Available A D u i a := by
  have c : InCone A D u i u := ⟨h.1,fun j _ => (sub u h.1).refl j⟩
  have loc : Local A.rel (Root A.presentation.bar) (InCone A D u i) :=
    local_cone A D (.const _) (.const _) (Var.root _)
  obtain ⟨v,hv,low⟩ := A.presentation.first loc c
  obtain ⟨w,hw,l⟩ := h.2 _ hv
  obtain ⟨a,d⟩ := (sub w hw.1).total i
  refine ⟨a,?_,w,hw,d⟩
  rcases zero_le a with g|g
  · exact g
  rw [← g] at d
  exact (low w (Less.at_end (sub _ hw.1) (sub _ hv.1) l (hw.2.symm.trans hv.2) d) hw).elim

theorem keep_bad (h : Bad A D u i) (hv : InCone A D u i v)
    (da : Digit v i a) (nz : lt (num 0) a)
    (low : ∀ b, lt b a → ¬ Available A D u i b) : Bad A D v (S i) := by
  refine ⟨hv.1,fun y hy => ?_⟩
  have uy := hv.2.trans (hy.2.shrink (le_of_lt (lt_succ_self i)))
  obtain ⟨z,hz,l⟩ := h.2 y ⟨hy.1,uy⟩
  have zy := hz.2.symm.trans uy
  refine ⟨z,⟨hz.1,hy.2.trans (zy.next ?_).symm⟩,l⟩
  rcases Less.at_next (sub _ hz.1) (sub _ hy.1) l zy with e|f
  · exact e
  obtain ⟨b,db⟩ := (sub _ hz.1).total i
  have g := f.order db ((hy.2 _ (lt_succ_self _)).right da)
  have n : a ≠ num 0 := fun v => lt_irrefl _ (v ▸ nz)
  exact (low b (g.first n) ⟨(zero_le _).resolve_right (Ne.symm g.1),z,hz,db⟩).elim

theorem next_bad (h : Bad A D u i) :
    ∃ v b e, Bad A D v (S i) ∧ Prefix u v i ∧ Digit v i (pair b e) := by
  obtain ⟨a,t⟩ := occupied sub h
  obtain ⟨a,⟨nz,v,hv,d⟩,low⟩ := A.presentation.first local_available t
  have k := keep_bad sub h hv d nz low
  obtain ⟨b,_,e,_,g,_⟩ := (sub _ hv.1).row d (fun z => lt_irrefl _ (z ▸ nz))
  exact ⟨v,b,e,k,hv.2,g⟩

end KB

end Bounded

end
end YarnI3
