import YarnI3.PRFirst
import YarnI3.SegmentTheory

/-! From bounded formulas to the same presentation type as in PTO. A definable nonempty subset with no least element suffices to refute internal well-ordering. -/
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

def present (p : Matrix 1) (q : Matrix 2) : YarnI3.Presentation := ⟨test p,test q⟩

def one (a : M) : Fin 1 → M := cons a Fin.elim0
def two (a b : M) : Fin 2 → M := cons a (one b)

theorem member (p : Matrix 1) (q : Matrix 2) (a : Nat) :
    (present p q).member a ↔ ok (one a) p := natural_test _ _

theorem before (p : Matrix 1) (q : Matrix 2) (a b : Nat) :
    (present p q).before a b ↔ ok (two a b) q := natural_test _ _

theorem dom (p : Matrix 1) (q : Matrix 2) (a : A.NatIn) :
    (present p q).Dom A.rel a.val ↔ ok (one a) p := by
  have v := world_test A (one a) p
  have e : (fun j : Fin 1 => (one a j).val) = cons a.val Fin.elim0 := by
    funext j
    cases j using Fin.cases with
    | zero => rfl
    | succ j => exact Fin.elim0 j
  rw [e] at v
  exact ⟨fun g => v.mp g.2,fun h => ⟨A.nat a,v.mpr h⟩⟩

theorem less (p : Matrix 1) (q : Matrix 2) (a b : A.NatIn) :
    (present p q).Less A.rel a.val b.val ↔ ok (two a b) q := by
  have v := world_test A (two a b) q
  have e : (fun j : Fin 2 => (two a b j).val) = cons a.val (cons b.val Fin.elim0) := by
    funext j
    cases j using Fin.cases with
    | zero => rfl
    | succ j =>
      cases j using Fin.cases with
      | zero => rfl
      | succ j => exact Fin.elim0 j
  rw [e] at v
  exact v

structure OrderTest (P : M → Prop) (R : M → M → Prop) : Prop where
  irrel : ∀ x, P x → ¬ R x x
  tri : ∀ x y, P x → P y → R x y ∨ x = y ∨ R y x
  trans : ∀ x y z, P x → P y → P z → R x y → R y z → R x z

def Founded (P : A.NatIn → Prop) (R : A.NatIn → A.NatIn → Prop) :=
  ∀ V : A.NatIn → Prop, Local A.rel (Root A.presentation.bar) V →
    (∀ x, V x → P x) → (∃ x, V x) → (∀ x, V x → ∃ y, V y ∧ R y x) → False

variable {A}
theorem well_presented {p : Matrix 1} {q : Matrix 2}
    {P : A.NatIn → Prop} {R : A.NatIn → A.NatIn → Prop}
    (d : ∀ x, ok (one x) p ↔ P x) (c : ∀ x y, ok (two x y) q ↔ R x y)
    (linear : OrderTest P R) (found : Founded A P R) :
    (present p q).WellOrderedIn A.rel := by
  have D (i) := (dom A p q i).trans (d i)
  have C (i j) := (less A p q i j).trans (c i j)
  have reduce (a) (h : (present p q).Dom A.rel a) : ∃ x : A.NatIn, a = x.val ∧ P x :=
    ⟨⟨a,(A.W a).mpr h.1⟩,rfl,(D _).mp h⟩
  constructor
  · refine ⟨?_,?_,?_⟩
    · intro a h k
      obtain ⟨i,rfl,f⟩ := reduce a h
      exact linear.irrel _ f ((C i i).mp k)
    · intro a b ha hb
      obtain ⟨i,rfl,f⟩ := reduce a ha
      obtain ⟨j,rfl,g⟩ := reduce b hb
      exact (linear.tri i j f g).imp (C _ _).mpr
        (Or.imp (congrArg Subtype.val) (C _ _).mpr)
    intro a b e ha hb he u v
    obtain ⟨i,rfl,f⟩ := reduce a ha
    obtain ⟨j,rfl,g⟩ := reduce b hb
    obtain ⟨k,rfl,m⟩ := reduce e he
    exact (C _ _).mpr (linear.trans _ _ _ f g m ((C _ _).mp u) ((C _ _).mp v))
  rintro ⟨w,f,W,F,B⟩
  have e : w = A.w := F1PA.Sets.ext A.U (fun z => (W z).trans (A.W z).symm)
  subst w
  let V := fun x : A.NatIn => ∃ i : A.NatIn, At A.rel f i.val x.val
  have dv : Local A.rel (Root A.presentation.bar) V := by
    apply Local.existsM A.presentation
    exact Local.at_ (.const _) (Var.top _) (Var.root _).wk
  apply found V dv
  · rintro x ⟨i,fx⟩
    obtain ⟨_,a,_,_,fa,_,h,_⟩ := B _ i.property
    exact (D x).mp (F.1.unique fa fx ▸ h)
  · obtain ⟨x,u⟩ := F.1.get (A.presentation.mem (num 0))
    exact ⟨⟨x,F.2 _ _ u⟩,num 0,u⟩
  rintro x ⟨i,fx⟩
  obtain ⟨t,a,b,s,fa,fb,_,hb,g⟩ := B _ i.property
  obtain ⟨j,rfl,_⟩ := reduce b hb
  exact ⟨j,⟨⟨t,A.W.next A.U i.property s⟩,fb⟩,(C j x).mp (F.1.unique fa fx ▸ g)⟩

end Bounded

end
end YarnI3
