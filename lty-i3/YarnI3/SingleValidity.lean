import YarnI3.SingleSound

/-! The universal closure of either theory proves the single test well-ordered. This includes termination of all searches at internal, possibly nonstandard, indices. -/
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

open F1PA.Machine.Ray (K_mono shift_K crit_app move monotone K act height vk)
open LTF.A.Model (succ_le_of_lt)

theorem trace_search (A : World X) (h : Traces.All A) (b : A.NatIn) :
    ∃ t, First (num 0) b (S t) := by
  obtain ⟨_,_,_,T,g⟩ :=
    Traces.interpret A.presentation (S b) ((Traces.all_iff A).mp h (S b))
  let C := T.charts (num 0)
  have k := (C.letter_live _).mp g
  have l := lt_of_le_of_lt (K_mono C.n (le_of_lt (lt_succ_self b))) k
  have u := Traces.floor_internal C.n b l
  have v := monotone (vk C.n (num 0)) u (le_of_lt l)
  rw [← crit_app (vk C.n _) (vk C.n _),shift_K C.n (zero_le _)] at v
  exact ⟨_,C.query (le_of_lt (lt_of_le_of_lt u l)) (lt_of_le_of_lt v k)⟩

theorem segment_search (A : World X) (h : SegmentTheory.All A) (b : A.NatIn) :
    ∃ t, First (num 0) b (S t) := by
  obtain ⟨_,_,w,l,v,j,k,p,C,_⟩ := h.standard 0
  have e : w = A.w := F1PA.Sets.ext A.U fun x => (C.1 x).trans (A.W x).symm
  subst w
  exact Upper.first_all (A:=A.presentation) (C:=C) (num 0) b

theorem zero_dom : combined.P (num 0 : M) = records.Member :=
  funext fun _ => propext (dom_zero _)
theorem succ_dom (i : M) : combined.P (S i) = Searching i :=
  funext fun _ => propext (dom_next _ _)
omit [IsPA M] in
theorem zero_cmp : combined.R (num 0 : M) = records.Before :=
  funext fun _ => funext fun _ => propext (cmp_zero ..)
theorem succ_cmp (i : M) : combined.R (S i) = fun x y => lt y x :=
  funext fun _ => funext fun _ => propext (cmp_next ..)

theorem test_valid (A : World X) (h : ∀ i, Founded A (Node (S i)) Less)
    (g : ∀ b : A.NatIn, ∃ t, First (num 0) b (S t)) : test.WellOrderedIn A.rel := by
  apply combined.valid A
  · intro i
    rcases zero_or_succ i with rfl|⟨b,rfl⟩
    · rw [zero_dom,zero_cmp]
      exact records.linear fun _ => KB.linear A _
    rw [succ_dom,succ_cmp]
    exact ⟨fun _ _ => lt_irrefl _,fun x y _ _ => (lt_trichotomy y x).imp id (Or.imp Eq.symm id),
      fun _ _ _ _ _ _ a b => lt_trans b a⟩
  intro i
  rcases zero_or_succ i with rfl|⟨b,rfl⟩
  · rw [zero_dom,zero_cmp]
    exact records.founded A h
  rw [succ_dom,succ_cmp]
  obtain ⟨t,p⟩ := g b
  obtain ⟨z,v⟩ := reverse_bounded p
  exact reverse_founded A _ v

theorem trace_proof : Traces.uniform.Proves test := by
  apply (Traces.uniform.code_iff _).mpr
  intro X A p
  exact test_valid A (fun i => Traces.founded A i ((Traces.all_iff A).mp p i)) (trace_search A p)

theorem segment_proof : SegmentTheory.uniform.Proves test := by
  apply (SegmentTheory.uniform.code_iff _).mpr
  intro X A p
  exact test_valid A (fun i => KB.founded (SegmentTheory.All.succ p i)) (segment_search A p)

end Series

end KB

end Bounded

end
end YarnI3
