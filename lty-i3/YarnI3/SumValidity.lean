import YarnI3.SumOrder

/-! A hypothetical set with no minimum selects a least occupied summand inside the set model. That summand may have nonstandard index. -/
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

open LTF.A.Model (dt_pair)
variable (A : World X) {I : Type} {Γ : Scope I X} {f g : I → A.NatIn}

theorem local_slice (D : X) (a : Input A Γ f) (b : Input A Γ g) :
    Local A.rel Γ (fun e => A.rel (pair (f e) (g e)).val D) := by
  apply Local.change (P:=fun e => ∃ z : A.NatIn, pair (f e) (g e) = z ∧ A.rel z.val D)
  · apply Local.existsM A.presentation
    exact (Local.arith₃ A.presentation (P:=fun i u z => pair i u = z)
      (dp_eq (dt_pair (dt_var 0) (dt_var 1)) (dt_var 2))
      a.wk b.wk (Var.top A.presentation.bar)).both
      (Local.mem (Var.top A.presentation.bar) (.const D))
  intro e
  exact ⟨fun ⟨_,rfl,t⟩ => t,fun t => ⟨_,rfl,t⟩⟩

namespace Family
variable (F : Family)

theorem founded (h : ∀ i, Founded A (F.P i) (F.R i)) : Founded A F.Member F.Before := by
  intro V loc sub nonempty smaller
  obtain ⟨D,d⟩ := cut_of_local A loc
  obtain ⟨x,a⟩ := nonempty
  obtain ⟨y,b,l⟩ := smaller x a
  have occupied : ∃ i u : A.NatIn, A.rel (pair i u).val D := by
    rcases sub y b with rfl|⟨i,u,rfl,_⟩
    · exact (F.top_last _ l).elim
    exact ⟨i,u,(d _).mpr b⟩
  obtain ⟨i,t⟩ := occupied
  have g : Local A.rel (Root A.presentation.bar)
      (fun i => ∃ u : A.NatIn, A.rel (pair i u).val D) := by
    apply Local.existsM A.presentation
    exact local_slice A D (Var.root _).wk (Var.top _)
  obtain ⟨j,e,q⟩ := A.presentation.first g t
  apply h j (fun u => A.rel (pair j u).val D) (local_slice A D (.const _) (Var.root _))
    (fun _ p => F.part (sub _ ((d _).mp p))) e
  intro u p
  obtain ⟨y,f,a⟩ := smaller _ ((d _).mp p)
  rcases sub y f with rfl|⟨m,v,rfl,_⟩
  · exact (F.top_last _ a).elim
  have k := (d _).mpr f
  rcases (F.pairs).mp a with l|⟨rfl,b⟩
  · exact (q _ l ⟨v,k⟩).elim
  exact ⟨v,k,b⟩

theorem valid (l : ∀ i : A.NatIn, OrderTest (F.P i) (F.R i)) (h : ∀ i, Founded A (F.P i) (F.R i)) :
    F.whole.WellOrderedIn A.rel :=
  well_presented (fun x => F.member_iff (one x) (.var 0))
    (fun x y => F.before_iff (two x y) (.var 0) (.var 1))
    (F.linear l) (F.founded A h)

end Family

theorem valid (h : ∀ i, Founded A (Node (S i)) Less) : whole.WellOrderedIn A.rel :=
  records.valid A (fun _ => KB.linear A _) h

theorem uniform_trace (h : Traces.All A) : whole.WellOrderedIn A.rel :=
  valid A fun i => Traces.founded A i ((Traces.all_iff A).mp h i)

theorem uniform_segment (h : ∀ i : A.NatIn, HasSeg A.rel (S i).val) :
    whole.WellOrderedIn A.rel :=
  valid A fun i => KB.founded (h i)

end Series

end KB

end Bounded

end
end YarnI3
