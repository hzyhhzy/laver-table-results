import F1PA.CodeDefinitions
/-! Work with codes of representatives and environments. Quantification
over the actual quotient will be derived from quantification over codes.
All positions, assignments, formulas and updates can be nonstandard. -/
namespace F1PA.Reading
open LTF.A.Model
open LTF.A.Model.Sequence (Prov tag)
open LTF.B.FromTape.Source
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 6000
variable {M : Type} [Ops M] {k : Kind} {B : M}


structure Diagram (M : Type) [Ops M] where
  same : Setoid M
  edge : M → M → Prop
  congr : ∀ {x x' y y'}, same.r x x' → same.r y y' → (edge x y ↔ edge x' y')
  entry : M → M → M
  write : M → M → M → M
  numeral : M → M
  top : ∀ a i x, same.r (entry (write a i x) i) x
  keep : ∀ a i x j, j ≠ i → same.r (entry (write a i x) j) (entry a j)
  test : M → M → Prop
  stable : ∀ p a b, (∀ i, same.r (entry a i) (entry b i)) → (test p a ↔ test p b)
  eqn : ∀ a i j, test (equal i j) a ↔ same.r (entry a i) (entry a j)
  member : ∀ a i j, test (LTF.B.FromTape.Source.member i j) a ↔ edge (entry a i) (entry a j)
  neg : ∀ a p, test (negS p) a ↔ ¬test p a
  imp : ∀ a p q, test (impS p q) a ↔ (test p a → test q a)
  all : ∀ a i p, test (allS i p) a ↔ ∀ x, test p (write a i x)
  zero : ∀ x, ¬edge x (numeral (num 0))
  succ : ∀ i x, edge x (numeral (S i)) ↔ edge x (numeral i) ∨ same.r x (numeral i)
  eqDef : Definable (fun r => ∃ a i b j, r = tag 0 [a,i,b,j] ∧ same.r (entry a i) (entry b j))
  nameDef : Definable (fun r => ∃ a i m, r = tag 0 [a,i,m] ∧ same.r (entry a i) (numeral m))
  truthDef : Definable₂ test

namespace Diagram
variable (D : Diagram M)
abbrev Class := Quotient D.same
def rep (x : M) : D.Class := Quotient.mk D.same x
def env (a : M) (i : M) := D.rep (D.entry a i)
def valid (s : M → D.Class) := ∃ a, D.env a = s
def holds (p : M) (s : M → D.Class) := ∃ a, D.env a = s ∧ D.test p a

def mem (x y : D.Class) : Prop :=
  Quotient.liftOn₂ x y D.edge (fun _ _ _ _ a b => propext (D.congr a b))

theorem rep_eq (x y : M) : D.rep x = D.rep y ↔ D.same.r x y :=
  ⟨Quotient.exact,Quotient.sound⟩

theorem project (x : D.Class) : ∃ a, D.rep a = x := Quotient.exists_rep x

theorem mem_rep (x y : M) : D.mem (D.rep x) (D.rep y) ↔ D.edge x y := Iff.rfl

theorem env_write (a i x : M) : D.env (D.write a i x) = put (D.env a) i (D.rep x) := by
  funext j
  by_cases h : j = i
  · subst j
    rw [here]
    exact (D.rep_eq _ _).mpr (D.top ..)
  rw [away _ _ h]
  exact (D.rep_eq _ _).mpr (D.keep _ _ _ _ h)

theorem truth (p a : M) : D.holds p (D.env a) ↔ D.test p a := by
  constructor
  · rintro ⟨b,e,h⟩
    exact (D.stable _ _ _ (fun i => (D.rep_eq _ _).mp (congrFun e i))).mp h
  exact fun t => ⟨a,rfl,t⟩

theorem true_write (p a i x : M) :
    D.holds p (put (D.env a) i (D.rep x)) ↔ D.test p (D.write a i x) := by
  rw [← D.env_write,D.truth]

def interpretation : Interpretation M D.Class where
  mem := D.mem
  name i := D.rep (D.numeral i)
  good := D.valid
  update := by
    rintro _ ⟨a,rfl⟩ i x
    obtain ⟨x,rfl⟩ := D.project x
    exact ⟨_,D.env_write ..⟩
  holds := D.holds
  eqn := by
    rintro _ ⟨a,rfl⟩ i j
    exact (D.truth ..).trans ((D.eqn ..).trans (D.rep_eq ..).symm)
  elt := by
    rintro _ ⟨a,rfl⟩ i j
    exact (D.truth ..).trans (D.member ..)
  neg := by
    rintro _ ⟨a,rfl⟩ p
    rw [D.truth,D.neg,D.truth]
  imp := by
    rintro _ ⟨a,rfl⟩ p q
    rw [D.truth,D.imp,D.truth,D.truth]
  all := by
    rintro _ ⟨a,rfl⟩ i p
    rw [D.truth,D.all]
    constructor
    · intro h y
      obtain ⟨x,rfl⟩ := D.project y
      exact (D.true_write ..).mpr (h x)
    exact fun h x => (D.true_write ..).mp (h (D.rep x))
  zero := by
    intro x
    obtain ⟨x,rfl⟩ := D.project x
    exact D.zero x
  succ := by
    intro i x
    obtain ⟨a,rfl⟩ := D.project x
    rw [D.mem_rep,D.mem_rep,D.rep_eq,D.succ]

def codes : Codes D.interpretation where
  env := D.env
  good := fun a => ⟨a,rfl⟩
  full := fun _ h => h
  eqDef := by
    unfold Definable SameValue
    apply dp_change D.eqDef
    intro e
    simp only [env,D.rep_eq]
  nameDef := by
    unfold Definable NamedValue
    apply dp_change D.nameDef
    intro e
    simp only [env,interpretation,D.rep_eq]
  truthDef := by
    unfold Definable₂
    apply dp_change D.truthDef
    exact fun e => (D.truth ..).symm

end Diagram
end
end F1PA.Reading
