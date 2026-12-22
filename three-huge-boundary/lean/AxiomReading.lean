import Two.Theory
import Q5Bounds.Foundation.Logic.FirstOrder.Derivation.Substitution.Semantics

/-!
# What the extra object-language axiom says

Decode the exact sentence used in ZFCthreeHuge in any ordinary membership
structure. Everything on the right of the final equivalence is a predicate
on elements and their membership relation. In particular the distinguished
second iterate of the increasing enumeration is its domain.
-/
set_option autoImplicit false
noncomputable section
namespace Q5Bounds.AxiomReading
open YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open LaverWA0 WholenessProof VonNeumannArithmetic
open SetArithmetic (Form Holds)
open Q5.Lower
open private LaverWA0.WholenessProof.onTuple LaverWA0.WholenessProof.wk
  LaverWA0.WholenessProof.top from Q5Bounds.Theory.WholenessProof
open private LaverWA0.VonNeumannArithmetic.iffF LaverWA0.VonNeumannArithmetic.eval_iff
  LaverWA0.VonNeumannArithmetic.inductiveSet from Q5Bounds.Theory.VonNeumannArithmetic

universe u
variable {A : Type u} (r : A → A → Prop) {n : Nat}

def Rel (M : Structure.{0,0,0,u} lang) (x y : M.Carrier ()) :=
  M.relInterp () (.cons x (.cons y .nil))

private theorem readTuple {n : Nat} (p : HF.Formula n) {B : SortContext lang}
    {M : Structure.{0,0,0,u} lang} (e : Env M B [])
    (s : Fin n → FirstOrder.Term lang B [] ()) :
    (LaverWA0.WholenessProof.onTuple p s).satisfies e ↔ Holds (Rel M) p (fun i => (s i).eval e) := by
  induction p generalizing B with
  | bot => rfl
  | eq => rfl
  | mem => rfl
  | imp p q ih jh =>
    rw [LaverWA0.WholenessProof.onTuple,Formula.satisfies,eval_imp,ih,jh]
  | all p ih =>
    rw [LaverWA0.WholenessProof.onTuple,Formula.satisfies,eval_all]
    apply forall_congr'
    intro x
    rw [ih]
    apply iff_of_eq
    apply congrArg (fun t => Holds (Rel M) p t)
    funext i
    cases i using Fin.cases with
    | zero => rfl
    | succ i => exact Term.eval_weakenBound e x (s i)

theorem readPure (M : Structure.{0,0,0,u} lang) (p : HF.Formula 0) :
    (pureSentence p).satisfies (Env.empty (M:=M)) ↔ Holds (Rel M) p Fin.elim0 := by
  rw [pureSentence,readTuple]
  apply iff_of_eq
  apply congrArg (fun t => Holds (Rel M) p t)
  exact funext fun i => i.elim0

def Sub (a b : A) := ∀ z, r z a → r z b
def GraphMap (g a b : A) :=
  (∀ x y z, Entry r g x y → Entry r g x z → y = z) ∧
  (∀ x, r x a → ∃ y, r y b ∧ Entry r g x y) ∧
  (∀ p, r p g → ∃ x y, r x a ∧ r y b ∧ Ordered r x y p)
def Bij (g a b : A) :=
  GraphMap r g a b ∧ (∀ y, r y b → ∃ x, r x a ∧ Entry r g x y) ∧
  (∀ x y z, Entry r g x z → Entry r g y z → x = y)
def Increasing (g : A) := ∀ x y u v, Entry r g x u → Entry r g y v → (r x y ↔ r u v)
def Seed (s κ : A) :=
  ∃ b, r b s ∧ ∃ g, Bij r g b s ∧ Increasing r g ∧ ∃ y, Entry r g κ y ∧ Entry r g y b

private theorem readBoth (p q : Form n) (s : Fin n → A) :
    Holds r (Superhuge.both p q) s ↔ (Holds r p s ↔ Holds r q s) :=
  LaverWA0.VonNeumannArithmetic.eval_iff r p q s

private theorem readNot (p : Form n) (s : Fin n → A) :
    Holds r (Superhuge.notF p) s ↔ ¬ Holds r p s := Iff.rfl

theorem readSub (a b : Fin n) (s : Fin n → A) :
    Holds r (Superhuge.subset a b) s ↔ Sub r (s a) (s b) := by
  rw [Superhuge.subset,eval_all]
  rfl

theorem readMap (g a b : Fin n) (s : Fin n → A) :
    Holds r (Superhuge.mapOn g a b) s ↔ GraphMap r (s g) (s a) (s b) := by
  simp only [Superhuge.mapOn,functional,eval_and,eval_all,eval_imp,eval_ex,
    eval_eq,eval_mem,eval_entry,eval_ordered]
  rfl

theorem readBij (g a b : Fin n) (s : Fin n → A) :
    Holds r (Superhuge.bijective g a b) s ↔ Bij r (s g) (s a) (s b) := by
  simp only [Superhuge.bijective,readMap,eval_and,eval_all,eval_imp,eval_ex,
    eval_mem,eval_entry,eval_eq]
  rfl

theorem readIncreasing (g : Fin n) (s : Fin n → A) :
    Holds r (Two.increasing g) s ↔ Increasing r (s g) := by
  simp only [Two.increasing,eval_all,eval_imp,readBoth,eval_mem,eval_entry]
  rfl

theorem readSeed (t κ : Fin n) (s : Fin n → A) :
    Holds r (Two.orderType t κ) s ↔ Seed r (s t) (s κ) := by
  simp only [Two.orderType,twoStep,eval_ex,eval_and,eval_mem,readBij,readIncreasing,eval_entry]
  rfl


def Trans (a : A) := ∀ x, r x a → ∀ y, r y x → r y a
def Ord (a : A) := Trans r a ∧ ∀ x, r x a → Trans r x
def InductiveSet (a : A) :=
  (∃ x, Empty r x ∧ r x a) ∧
    ∀ x, r x a → ∃ y, (∀ z, r z y ↔ r z x ∨ z = x) ∧ r y a
def Uncountable (κ : A) :=
  Ord r κ ∧ (∃ w, r w κ ∧ ∀ x, r x w ↔ ∀ a, InductiveSet r a → r x a) ∧
    ∀ b, r b κ → ¬ ∃ g, Bij r g b κ

theorem readOrd (a : Fin n) (s : Fin n → A) :
    Holds r (Q5Bounds.Theory.ordinalFormula a) s ↔ Ord r (s a) := by
  simp only [Q5Bounds.Theory.ordinalFormula,Q5Bounds.Theory.transitiveFormula,
    eval_all,eval_and,eval_imp,eval_mem]
  rfl

theorem readNumber (x : Fin n) (s : Fin n → A) :
    Holds r (number x) s ↔ ∀ a, InductiveSet r a → r (s x) a := by
  simp only [number,LaverWA0.VonNeumannArithmetic.inductiveSet,successor,
    eval_all,eval_and,eval_imp,eval_ex,eval_empty,LaverWA0.VonNeumannArithmetic.eval_iff,
    eval_or,eval_mem,eval_eq]
  rfl

theorem readUncountable (κ : Fin n) (s : Fin n → A) :
    Holds r (Superhuge.uncountableCardinal κ) s ↔ Uncountable r (s κ) := by
  simp only [Superhuge.uncountableCardinal,readOrd,eval_and,eval_ex,eval_all,eval_imp,
    readBoth,eval_mem,readNumber,readNot,readBij]
  rfl

def Domain (D κ τ : A) := ∀ x, r x D ↔ Sub r x τ ∧ Seed r x κ
def Ultra (U D : A) :=
  r D U ∧
  (∀ x, r x U → Sub r x D ∧ ∃ z, r z x) ∧
  (∀ x y, r x U → Sub r x y → Sub r y D → r y U) ∧
  (∀ x y, r x U → r y U → ∃ z, r z U ∧ Sub r z x ∧ Sub r z y) ∧
  ∀ x, Sub r x D → r x U ∨ ∃ y, r y U ∧ ∀ z, r z y → ¬ r z x
def Fine (U τ : A) := ∀ i, r i τ → ∃ x, r x U ∧ ∀ s, r s x → r i s
def Complete (U κ : A) :=
  ∀ b, r b κ → ∀ g, GraphMap r g b U →
    ∃ x, r x U ∧ ∀ i y, Entry r g i y → Sub r x y
def Normal (U τ : A) :=
  ∀ x, r x U → ∀ g, GraphMap r g x τ → (∀ s i, Entry r g s i → r i s) →
    ∃ i y, r i τ ∧ r y U ∧ Sub r y x ∧ ∀ s, r s y → Entry r g s i

theorem readDomain (D κ τ : Fin n) (s : Fin n → A) :
    Holds r (Two.domain D κ τ) s ↔ Domain r (s D) (s κ) (s τ) := by
  simp only [Two.domain,eval_all,readBoth,eval_and,eval_mem,readSub,readSeed]
  rfl

theorem readUltra (U D : Fin n) (s : Fin n → A) :
    Holds r (Superhuge.ultrafilter U D) s ↔ Ultra r (s U) (s D) := by
  simp only [Superhuge.ultrafilter,eval_and,eval_all,eval_imp,eval_mem,readSub,
    eval_ex,eval_or,readNot]
  rfl

theorem readFine (U τ : Fin n) (s : Fin n → A) :
    Holds r (Superhuge.fine U τ) s ↔ Fine r (s U) (s τ) := by
  simp only [Superhuge.fine,eval_all,eval_imp,eval_mem,eval_ex,eval_and]
  rfl

theorem readComplete (U κ : Fin n) (s : Fin n → A) :
    Holds r (Superhuge.complete U κ) s ↔ Complete r (s U) (s κ) := by
  simp only [Superhuge.complete,eval_all,eval_imp,eval_mem,eval_ex,eval_and,
    readMap,eval_entry,readSub]
  rfl

theorem readNormal (U τ : Fin n) (s : Fin n → A) :
    Holds r (Superhuge.normal U τ) s ↔ Normal r (s U) (s τ) := by
  simp only [Superhuge.normal,eval_all,eval_imp,eval_mem,eval_ex,eval_and,
    readMap,eval_entry,readSub]
  rfl

def PointedMeasure (κ τ : A) :=
  r κ τ ∧ Uncountable r κ ∧ Uncountable r τ ∧
   ∃ D U, Domain r D κ τ ∧ Ultra r U D ∧ Fine r U τ ∧ Complete r U κ ∧ Normal r U τ

theorem readAt (κ τ : Fin n) (s : Fin n → A) :
    Holds r (Two.hugeAt κ τ) s ↔ PointedMeasure r (s κ) (s τ) := by
  simp only [Two.hugeAt,eval_and,eval_mem,readUncountable,eval_ex,
    readDomain,readUltra,readFine,readComplete,readNormal]
  rfl

/-- Literal decoding of the extra nonlogical axiom of ZFCthreeHuge.
The auxiliary function symbol of the common language does not occur. -/
theorem readThreeHuge (M : Structure.{0,0,0,u} lang) :
    threeHugeSentence.satisfies (Env.empty (M:=M)) ↔ ∃ κ τ, PointedMeasure (Rel M) κ τ := by
  rw [threeHugeSentence,readPure,Two.single,eval_ex]
  apply exists_congr
  intro κ
  rw [eval_ex]
  apply exists_congr
  intro τ
  exact readAt (Rel M) _ _ _

#print axioms readThreeHuge
#print axioms readPure
#print axioms readSeed
end Q5Bounds.AxiomReading
end
