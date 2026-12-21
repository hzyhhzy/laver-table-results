import StandardGraph
import CertCosts

/-! # The translated sentences in the standard universe -/
set_option autoImplicit false
noncomputable section
namespace Q5Bounds.StandardReading
open YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open Item1SchemaChallenge (sig fullModel)
open Item1IntrinsicQuantified (N)
open Item1IntrinsicArithmeticLeaves (Arithmetic)
open LaverWA0 SetArithmetic VonNeumannArithmetic Q5.Lower
open private LaverWA0.SetArithmetic.noSlots from Q5Bounds.Theory.Arithmetic

universe u
variable {n : Nat} {B F : SortContext sig}
local notation "S₀" => ArithmeticPath.canonical

theorem domain_iff (s : Fin n → ZFSet.{u}) (x : ZFSet.{u}) :
    Holds mem (rename (fun _ => 0) (S₀).domain) (Fin.cases x s) ↔ ∃ i, x = num i := by
  rw [holds_rename]
  exact number_iff 0 _

theorem formula_correct (s : Slots B F n) (p : Formula sig B F) :
    ∀ (ρ : Fin n → ZFSet.{u}) (e : Env fullModel B F), Aligned s ρ e → Arithmetic p →
      (Holds mem (SetArithmetic.formula S₀ s p) ρ ↔ p.satisfies e) := by
  induction s,p using SetArithmetic.formula.induct with
  | case1 => intros; rfl
  | case2 =>
    intros
    rw [SetArithmetic.formula,eval_imp,Formula.satisfies]
    exact iff_true_intro id
  | case3 =>
    intro _ _ _ h
    exact False.elim h
  | case4 =>
    intro _ _ _ h
    cases h
  | @case5 B F n s x y =>
    intro ρ e a _
    rw [SetArithmetic.formula,ex_iff,Formula.satisfies]
    constructor
    · rintro ⟨u,p⟩
      obtain ⟨hx,hy⟩ := (conj_iff _ _ _).mp p
      exact num_injective (((graph_iff _ _ _ _ _ (a.up u)).mp hx).symm.trans
        ((graph_iff _ _ _ _ _ (a.up u)).mp hy))
    · intro h
      let u := num.{u} (x.eval e)
      exact ⟨u,(conj_iff _ _ _).mpr ⟨(graph_iff _ _ _ _ _ (a.up u)).mpr rfl,
        (graph_iff _ _ _ _ _ (a.up u)).mpr (congrArg num h)⟩⟩
  | @case6 _ _ _ _ _ ih =>
    intro ρ e a h
    rw [SetArithmetic.formula,neg_iff,Formula.satisfies]
    exact not_congr (ih _ _ a h)
  | @case7 _ _ _ _ _ _ ih jh =>
    intro ρ e a h
    rw [SetArithmetic.formula,eval_imp,Formula.satisfies]
    exact imp_congr (ih _ _ a h.1) (jh _ _ a h.2)
  | @case8 _ _ _ _ _ _ ih jh =>
    intro ρ e a h
    rw [SetArithmetic.formula,eval_imp,neg_iff,Formula.satisfies,ih _ _ a h.1,jh _ _ a h.2]
    constructor
    · intro b
      exact or_iff_not_imp_left.mpr b
    · exact or_iff_not_imp_left.mp
  | @case9 _ _ _ _ _ _ ih jh =>
    intro ρ e a h
    rw [SetArithmetic.formula,conj_iff,Formula.satisfies]
    exact and_congr (ih _ _ a h.1) (jh _ _ a h.2)
  | @case10 _ _ _ _ _ _ ih jh =>
    intro ρ e a h
    rw [SetArithmetic.formula,conj_iff,eval_imp,eval_imp,Formula.satisfies,
      ih _ _ a h.1,jh _ _ a h.2]
    exact ⟨fun k => ⟨k.1,k.2⟩,fun k => ⟨k.mp,k.mpr⟩⟩
  | @case11 _ _ _ s p ih =>
    intro ρ e a h
    rw [SetArithmetic.formula,eval_all,Formula.satisfies]
    constructor
    · intro k x
      exact (ih _ _ (a.bind x) h.2).mp ((eval_imp _ _ _ _).mp (k (num x))
        ((domain_iff _ _).mpr ⟨x,rfl⟩))
    · intro k x
      apply (eval_imp _ _ _ _).mpr
      intro dx
      obtain ⟨i,rfl⟩ := (domain_iff _ _).mp dx
      exact (ih _ _ (a.bind i) h.2).mpr (k i)
  | @case12 _ _ _ s p ih =>
    intro ρ e a h
    rw [SetArithmetic.formula,ex_iff,Formula.satisfies]
    constructor
    · rintro ⟨x,k⟩
      obtain ⟨dx,ok⟩ := (conj_iff _ _ _).mp k
      obtain ⟨i,rfl⟩ := (domain_iff _ _).mp dx
      exact ⟨i,(ih _ _ (a.bind i) h.2).mp ok⟩
    · rintro ⟨i,k⟩
      exact ⟨num i,(conj_iff _ _ _).mpr ⟨(domain_iff _ _).mpr ⟨i,rfl⟩,
        (ih _ _ (a.bind i) h.2).mpr k⟩⟩
  | case13 | case14 =>
    intro _ _ _ h
    cases h.1

def TrueInV (p : Matrix) : Prop :=
  (RawEndpoint.translation (.existsE N p)).satisfies (Env.empty (M:=V.{u}))

theorem translation_iff {p : Matrix} (h : RawEndpoint.Bounded p) :
    TrueInV.{u} p ↔ ∃ w, witnessed p w := by
  rw [TrueInV,RawEndpoint.translation,AxiomReading.readPure]
  have a : Aligned LaverWA0.SetArithmetic.noSlots (Fin.elim0 : Fin 0 → ZFSet.{u})
      (Env.empty (M:=fullModel)) :=
    ⟨(fun i => nomatch i),(fun i => nomatch i)⟩
  exact formula_correct _ (.existsE N p) _ _ a ⟨rfl,h.arithmetic⟩

open Q5
theorem first_iff : TrueInV.{u} Cert.first ↔ ∃ d, 32 ≤ period d 1 :=
  (translation_iff (Cert.bounded _)).trans Cert.first_spec.iff
theorem thirteen_iff : TrueInV.{u} Cert.thirteen ↔ ∃ d, 2^17 ≤ period d 13 :=
  (translation_iff (Cert.bounded _)).trans Cert.thirteen_spec.iff
theorem word_iff : TrueInV.{u} Cert.closedWord ↔ ∃ d, word d ≠ 0 :=
  (translation_iff (Cert.bounded _)).trans Cert.word_spec.iff

#print axioms translation_iff
#print axioms first_iff
#print axioms thirteen_iff
#print axioms word_iff
end Q5Bounds.StandardReading
end