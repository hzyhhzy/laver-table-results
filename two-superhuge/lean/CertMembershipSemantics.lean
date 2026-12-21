import CertMembershipResult
import StandardProjection
import Q5Bounds.Foundation.Logic.Theory

/-!
# The pure theory and the three sentences in the ordinary set universe

Forgetting the unused function preserves truth of the included formulas.
-/
set_option autoImplicit false
noncomputable section
universe u
namespace Q5Bounds.Membership
open YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open LaverWA0 WholenessProof Q5 Q5.Lower

def reduct (M : Structure.{0,0,0,u} lang) : Structure.{0,0,0,u} memSig where
  Carrier := M.Carrier
  nonempty := M.nonempty
  relInterp := M.relInterp
  funcInterp f := nomatch f

variable {M : Structure.{0,0,0,u} lang} {B F : SortContext memSig}

def reduceEnv (e : Env M B F) : Env (reduct M) B F := ⟨e.boundVal,e.freeVal⟩

theorem eval_term (e : Env M B F) {s} (t : Term memSig B F s) :
    (tm t).eval e = t.eval (reduceEnv e) := by
  match t with
  | .bvar _ => rfl
  | .fvar _ => rfl
  | .app u _ => nomatch u

theorem eval_args (e : Env M B F) {S : List memSig.SortSymbol} (a : Arguments memSig B F S) :
    (args a).eval e = a.eval (reduceEnv e) := by
  induction S with
  | nil => cases a; rfl
  | cons _ _ ih => cases a; simp only [args,Arguments.eval,eval_term,ih]; rfl

private theorem pushed (e : Env M B F) {s : lang.SortSymbol} (v : M.Carrier s) :
    reduceEnv (e.pushBound v) = (reduceEnv e).pushBound v := by
  apply Env.ext
  · intro _ x
    cases x <;> rfl
  · intro _ x
    rfl

theorem satisfies (e : Env M B F) (p : Formula memSig B F) :
    (lift p).satisfies e ↔ p.satisfies (reduceEnv e) := by
  induction p with
  | falsum | truth => rfl
  | equal _ _ => simp only [lift,Formula.satisfies,eval_term]; rfl
  | rel _ _ =>
    rw [lift,Formula.satisfies,eval_args,Formula.satisfies]
    rfl
  | neg _ h => exact not_congr (h e)
  | conj _ _ h i => exact and_congr (h e) (i e)
  | disj _ _ h i => exact or_congr (h e) (i e)
  | imp _ _ h i => exact imp_congr (h e) (i e)
  | iff _ _ h i => exact iff_congr (h e) (i e)
  | forallE s p h =>
    rw [lift,Formula.satisfies,Formula.satisfies]
    apply forall_congr'
    intro v
    rw [←pushed]
    exact h _
  | existsE s p h =>
    rw [lift,Formula.satisfies,Formula.satisfies]
    apply exists_congr
    intro v
    rw [←pushed]
    exact h _

theorem truth (s : Sentence memSig) : (lift s).TrueIn M ↔ s.TrueIn (reduct M) := by
  have a : reduceEnv (Env.empty (M:=M)) = Env.empty := by
    apply Env.ext <;> intro _ i <;> cases i
  unfold Formula.TrueIn
  rw [satisfies,a]

theorem model (A : Structure.{0,0,0,u} lang) :
    Theory2.Models (reduct A) ↔ StandardReading.Models A ZFCsuperTwo := by
  constructor
  · intro h s a
    obtain ⟨t,b,rfl⟩ := (theory_image _).mp a
    exact (truth _).mpr (h _ b)
  · exact fun h s a => (truth _).mp (h _ (include_axiom _ a))

def V : Structure.{0,0,0,u+1} memSig := reduct StandardReading.V.{u}

theorem theory_in_sets : Theory2.Models V.{u} ↔ Targets.ManyFirst.{u} :=
  (model _).trans StandardReading.super_models_iff

theorem true_in_sets (p : Matrix) :
    (statement p).TrueIn V.{u} ↔ StandardReading.TrueInV.{u} p := by
  have a := truth (M:=StandardReading.V.{u}) (statement p)
  rw [statement_lift] at a
  exact a.symm

theorem first_in_sets : (statement Cert.first).TrueIn V.{u} ↔ ∃ d, 32 ≤ period d 1 :=
  (true_in_sets _).trans StandardReading.first_iff

theorem thirteen_in_sets : (statement Cert.thirteen).TrueIn V.{u} ↔ ∃ d, 2^17 ≤ period d 13 :=
  (true_in_sets _).trans StandardReading.thirteen_iff

theorem word_in_sets : (statement Cert.closedWord).TrueIn V.{u} ↔ ∃ d, word d ≠ 0 :=
  (true_in_sets _).trans StandardReading.word_iff

#print axioms theory_in_sets
#print axioms first_in_sets
#print axioms thirteen_in_sets
#print axioms word_in_sets
end Q5Bounds.Membership
end
