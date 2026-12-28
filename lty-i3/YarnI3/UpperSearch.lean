import YarnI3.PRPresentations

/-! The reverse time order on unsuccessful search bounds. Width one alone proves each such order well-ordered, including linearity. -/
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

open F1PA.Sets (Root Local Var)
variable (A : World X)

open LTF.A.Model (lt_trichotomy le_of_not_lt)
open LTF.A.Model.Cutoff (Large)

theorem cut_of_local {V : A.NatIn → Prop}
    (h : Local A.rel (Root A.presentation.bar) V) :
    ∃ d, ∀ x : A.NatIn, A.rel x.val d ↔ V x := by
  obtain ⟨d,D⟩ := A.presentation.local_cut h
  refine ⟨d,fun x => ?_⟩
  rw [D,and_iff_right x.property]
  exact ⟨fun ⟨_,e,v⟩ => (A.presentation.inj e).symm ▸ v,fun v => ⟨x,rfl,v⟩⟩

theorem reverse_founded (P : A.NatIn → Prop) {B : A.NatIn} (h : ∀ x, P x → lt x B) :
    Founded A P (fun x y => lt y x) := by
  intro V dv sub nonempty up
  obtain ⟨d,D⟩ := cut_of_local A dv
  let Q := fun b : A.NatIn => ∀ x : A.NatIn, A.rel x.val d → lt x b
  have localQ : Local A.rel (Root A.presentation.bar) Q := by
    unfold Q
    apply Local.forallM A.presentation
    exact (Local.mem (Var.top _) (.const _)).imp
      (Local.lt A.presentation (Var.top _) (Var.root _).wk)
  have q : Q B := fun x hx => h x (sub x ((D _).mp hx))
  obtain ⟨i,hi,low⟩ := A.presentation.first localQ q
  rcases zero_or_succ i with rfl|⟨i,rfl⟩
  · obtain ⟨x,hx⟩ := nonempty
    exact not_lt_zero x (hi _ ((D _).mpr hx))
  apply low i (lt_succ_self _)
  intro x hx
  obtain ⟨y,vy,u⟩ := up x ((D _).mp hx)
  exact lt_of_lt_of_le u (lt_succ.mp (hi _ ((D _).mpr vy)))

def Searching (b B : M) := ¬ ∃ t, lt t B ∧ firstCheck B (num 0) b t

def searchZ (b : Nat) : Matrix 1 :=
  negate (.some (.var 0) (firstZ (.var 1) (.num 0) (.num b) (.var 0)))

def backZ : Matrix 2 := .lt (.var 1) (.var 0)
def searchOrder (b : Nat) := present (searchZ b) backZ

theorem ok_search (b : Nat) (B : M) : ok (one B) (searchZ b) ↔ Searching (num b) B := by
  simp only [searchZ,ok_negate,ok_some,ok_first]
  exact Iff.rfl

theorem reverse_bounded {b t : M} (h : F1PA.Machine.First (num 0) b (S t)) :
    ∃ z, ∀ x, Searching b x → lt x z := by
  obtain ⟨B,g⟩ := (Large.bound t).both (first_complete h)
  refine ⟨S B,fun x u => lt_succ.mpr (le_of_not_lt fun v => ?_)⟩
  exact u ⟨t,g x v⟩

theorem search_valid (s : SegmentTheory.HoldsAt A 1) (b : Nat) :
    (searchOrder b).WellOrderedIn A.rel := by
  obtain ⟨_,_,w,l,v,j,k,p,C,_⟩ := s
  have e : w = A.w := F1PA.Sets.ext A.U fun x => (C.1 x).trans (A.W x).symm
  subst w
  obtain ⟨t,h⟩ := Upper.first_all (A:=A.presentation) (C:=C) (num 0) (num b)
  obtain ⟨z,g⟩ := reverse_bounded h
  apply well_presented (ok_search b) (R:=fun x y => lt y x) (fun _ _ => Iff.rfl)
    _ (reverse_founded A _ g)
  exact ⟨fun _ _ => lt_irrefl _,fun x y _ _ => (lt_trichotomy y x).imp id (Or.imp Eq.symm id),
    fun _ _ _ _ _ _ a b => lt_trans b a⟩

theorem search_proved (b : Nat) : SegmentTheory.Proves (searchOrder b) :=
  SegmentTheory.single _ (m:=1) (by decide) fun A s => search_valid A s b

theorem standard_hit (H : SegmentTheory.Reliable) (b : Nat) :
    ∃ t : Nat, F1PA.Machine.First 0 b (t+1) := by
  apply Classical.byContradiction
  intro bad
  have all (x : Nat) : (searchOrder b).member x := by
    apply (member ..).mpr
    apply (ok_search ..).mpr
    rintro ⟨t,_,v⟩
    exact bad ⟨t,first_sound v⟩
  have wf := (H _ (search_proved b)).2
  exact no_infinite wf (fun i => ⟨i,all i⟩) fun i =>
    (before ..).mpr (show i < i+1 from Nat.lt_succ_self _)

theorem periods (H : SegmentTheory.Reliable) : Dyadic.Periods := by
  intro b
  obtain ⟨t,q⟩ := standard_hit H b
  have a := F1PA.Machine.Ray.K_query (0 : Nat) q.1.1
  have d := a.unique q.value
  rw [Dyadic.k_zero] at d
  refine ⟨t+1,Dyadic.pa_le.mp q.1.1,?_⟩
  exact LTF.A.Model.lt_of_le_of_lt (.inr d) (LTF.A.Model.pow_lt_pow_two (lt_succ_self t))

end Bounded

end
end YarnI3
