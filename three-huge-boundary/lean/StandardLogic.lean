import AxiomReading
import Q5Bounds.Q5.Lower.Request

/-! # Semantic soundness for the Hilbert calculus whose proofs we count -/
set_option autoImplicit false
namespace Q5Bounds.StandardReading
open YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open LaverWA0 WholenessProof
universe u

variable {M : Structure.{0,0,0,u} lang} {F : SortContext lang}
  {p : OpenFormula lang F} {T : Theory lang}

def Models (M : Structure.{0,0,0,u} lang) (T : Theory lang) :=
  ∀ s, T s → s.satisfies (Env.empty (M:=M))

private theorem weakened (e : Env M [] F) {s} (x : M.Carrier s) (q : OpenFormula lang F) :
    (q.weakenFree s).satisfies (e.pushFree x) ↔ q.satisfies e := by
  change (q.renameMapped VariableRenaming.id (VariableRenaming.weaken s)).satisfies _ ↔ _
  rw [← Formula.substituteMapped_of_renaming]
  exact Formula.satisfies_substituteFree (e.pushFree x)
    (VariableSubstitution.of_renaming (VariableRenaming.weaken s)) q

private theorem closed (e : Env M [] F) (q : Sentence lang) :
    (Formula.fromSentence q).satisfies e ↔ q.satisfies (Env.empty (M:=M)) := by
  have uniq (x : Env M [] []) : x = Env.empty := by
    cases x with
    | mk b f =>
      have hb : @b = @Assignment.empty _ M := by funext _ i; cases i
      have hf : @f = @Assignment.empty _ M := by funext _ i; cases i
      rw [hb,hf]
      rfl
  cases F with
  | nil => rw [uniq e]; rfl
  | cons s F =>
    change (q.renameMapped VariableRenaming.id VariableRenaming.empty).satisfies e ↔ _
    rw [← Formula.substituteMapped_of_renaming]
    refine (Formula.satisfies_substituteFree e
      (VariableSubstitution.of_renaming VariableRenaming.empty) q).trans ?_
    exact iff_of_eq (congrArg (fun x => q.satisfies x) (uniq _))

private theorem basic (a : HilbertBaseAxiom lang p) (e : Env M [] F) : p.satisfies e := by
  cases a with
  | forall_specialization s body t =>
    rw [Formula.satisfies,Formula.satisfies,Formula.satisfies_instantiateTop]
    exact fun h => h _
  | forall_distribution s a b =>
    simp only [Formula.satisfies,Formula.satisfies_forallFreeTop]
    exact fun h t x => h x (t x)
  | vacuous_forall s a =>
    rw [Formula.satisfies,Formula.satisfies_forallFreeTop]
    exact fun h x => (weakened _ _ _).mpr h
  | exists_introduction s body t =>
    rw [Formula.satisfies,Formula.satisfies_instantiateTop,Formula.satisfies]
    exact fun h => ⟨_,h⟩
  | exists_elimination s a b =>
    simp only [Formula.satisfies,Formula.satisfies_forallFreeTop,Formula.satisfies_existsFreeTop]
    rintro h ⟨x,t⟩
    exact (weakened e x b).mp (h x t)
  | equality_substitution s l r b =>
    simp only [Formula.satisfies,Formula.satisfies_instantiateTop]
    intro h
    rw [h]
    exact id
  | equality_reflexivity => exact rfl
  | _ => simp only [Formula.satisfies] <;> tauto

theorem sound (m : Models M T) (d : HilbertDerivation T F p) (e : Env M [] F) :
    p.satisfies e := by
  induction d with
  | logical_axiom a => exact basic a e
  | theory_axiom a => exact (closed e _).mpr (m _ a)
  | modus_ponens _ _ l r => exact (r e) (l e)
  | forall_generalization _ ih =>
    rw [Formula.satisfies_forallFreeTop]
    exact fun x => ih (e.pushFree x)
  | @free_strengthening _ s _ _ ih =>
    let x := Classical.choice (M.nonempty s)
    exact (weakened e x _).mp (ih (e.pushFree x))
  | free_substitution r _ ih =>
    rw [Formula.satisfies_substituteFree]
    exact ih _

#print axioms sound
end Q5Bounds.StandardReading
