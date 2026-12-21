import StandardCore
import StandardMeasure

/-! # Full pure separation and collection, with arbitrary parameters -/
set_option autoImplicit false
noncomputable section
namespace Q5Bounds.StandardReading
open LaverWA0 WholenessProof SetArithmetic Q5.Lower
open YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open private LaverWA0.WholenessProof.ctx LaverWA0.WholenessProof.params
  LaverWA0.WholenessProof.close LaverWA0.WholenessProof.wk LaverWA0.WholenessProof.top
  LaverWA0.WholenessProof.onTuple LaverWA0.WholenessProof.mem from Q5Bounds.Theory.WholenessProof
open private Q5Bounds.AxiomReading.readTuple from AxiomReading

universe u
variable {n : Nat} {B : SortContext lang}

local notation "ctx₀" => LaverWA0.WholenessProof.ctx

private theorem close_valid {p : Formula lang (ctx₀ n) []}
    (h : ∀ e : Env V.{u} (ctx₀ n) [], p.satisfies e) :
    (LaverWA0.WholenessProof.close n p).satisfies (Env.empty (M:=V.{u})) := by
  induction n with
  | zero => exact h _
  | succ n ih =>
    rw [LaverWA0.WholenessProof.close]
    exact ih (p:=.forallE () p) (fun e x => h (e.pushBound x))

private theorem eval_top (e : Env V.{u} B []) (a : ZFSet.{u}) :
    LaverWA0.WholenessProof.top.eval (e.pushBound (sort:=()) a) = a := rfl

private theorem eval_wk (e : Env V.{u} B []) (a : ZFSet.{u}) (t : FirstOrder.Term lang B [] ()) :
    (LaverWA0.WholenessProof.wk t).eval (e.pushBound (sort:=()) a) = t.eval e :=
  Term.eval_weakenBound e a t

private theorem eval_mem (e : Env V.{u} B []) (x y : FirstOrder.Term lang B [] ()) :
    (LaverWA0.WholenessProof.mem x y).satisfies e ↔ mem (x.eval e) (y.eval e) := Iff.rfl

theorem separation_valid (φ : HF.Formula (n+1)) :
    (WholenessProof.separation φ).satisfies (Env.empty (M:=V.{u})) := by
  unfold WholenessProof.separation
  apply close_valid
  intro e
  rw [Formula.satisfies]
  intro a
  rw [Formula.satisfies]
  let ρ := fun i => (LaverWA0.WholenessProof.params n i).eval e
  let P := fun z : ZFSet.{u} => Holds mem φ (Fin.cases z ρ)
  refine ⟨ZFSet.sep P a,?_⟩
  rw [Formula.satisfies]
  intro x
  rw [Formula.satisfies,Formula.satisfies,eval_mem,eval_mem,Q5Bounds.AxiomReading.readTuple]
  have eq (s : Fin (n+1) → ZFSet.{u}) (h : s 0 = x) (t : ∀ i : Fin n, s i.succ = ρ i) :
      Holds (AxiomReading.Rel V.{u}) φ s ↔ P x := by
    have z : s = Fin.cases x ρ := by
      funext i
      cases i using Fin.cases with
      | zero => exact h
      | succ i => exact t i
    rw [z]
    rfl
  refine ZFSet.mem_sep.trans (and_congr_right fun _ => (eq _ ?_ ?_).symm)
  · rfl
  · intro i
    rfl

theorem collection_valid (φ : HF.Formula (n+2)) :
    (WholenessProof.collection φ).satisfies (Env.empty (M:=V.{u})) := by
  unfold WholenessProof.collection
  apply close_valid
  intro e
  rw [Formula.satisfies]
  intro a
  rw [Formula.satisfies]
  intro total
  rw [Formula.satisfies] at total
  let ρ := fun i => (LaverWA0.WholenessProof.params n i).eval e
  let P := fun x y : ZFSet.{u} => Holds mem φ (Fin.cases y (Fin.cases x ρ))
  have eq (x y : ZFSet.{u}) (s : Fin (n+2) → ZFSet.{u}) (h : s 0 = y)
      (j : s 1 = x) (t : ∀ i : Fin n, s i.succ.succ = ρ i) :
      Holds (AxiomReading.Rel V.{u}) φ s ↔ P x y := by
    have z : s = Fin.cases y (Fin.cases x ρ) := by
      funext i
      cases i using Fin.cases with
      | zero => exact h
      | succ i =>
        cases i using Fin.cases with
        | zero => exact j
        | succ i => exact t i
    rw [z]
    rfl
  let A : ZFSet.{u} := a
  have get (i : A) : ∃ y, P i.val y := by
    have z := total i.val
    rw [Formula.satisfies,Formula.satisfies] at z
    obtain ⟨y,ok⟩ := z i.property
    rw [Q5Bounds.AxiomReading.readTuple] at ok
    refine ⟨y,(eq _ _ _ ?_ ?_ ?_).mp ok⟩
    · rfl
    · rfl
    · intro i
      rfl
  choose f hf using get
  rw [Formula.satisfies]
  refine ⟨ZFSet.range f,?_⟩
  rw [Formula.satisfies]
  intro x
  rw [Formula.satisfies,eval_mem,Formula.satisfies]
  intro b
  let i : A := ⟨x,b⟩
  refine ⟨f i,?_⟩
  rw [Formula.satisfies,eval_mem,Q5Bounds.AxiomReading.readTuple]
  refine ⟨ZFSet.mem_range_self i,(eq _ _ _ ?_ ?_ ?_).mpr (hf i)⟩
  · rfl
  · rfl
  · intro j
    rfl

def H2 : Prop :=
  ∃ κ τ : Cardinal.{u}, Cardinal.aleph0 < κ ∧ κ < τ ∧ MeasurePresentation.TwoHugeMeasure κ τ

theorem models_iff : Models V.{u} ZFCtwoHuge ↔ H2.{u} := by
  constructor
  · exact fun h => two_huge_iff.mp (h _ (Or.inr rfl))
  · rintro h s ((p|rfl)|rfl)
    · cases p with
      | core a => exact core_valid a
      | sep φ => exact separation_valid φ
      | collect φ => exact collection_valid φ
    · exact choice_valid
    · exact two_huge_iff.mpr h

#print axioms models_iff
end Q5Bounds.StandardReading
end