import F1PA.ConeToSeg

namespace F1PA.Reading
open LTF.A.Model
open LTF.A.Model.Sequence (Prov Read Seen Good)
open LTF.B.FromTape.Source
noncomputable section
set_option maxHeartbeats 1100000
variable {M X : Type} {p q a b c h i j x y z m : M} {k : Kind}

/-! §23. The outer PA model M, the inner quotient X, and its class of
admissible assignments are separate. Bindings below change a single name.
No surjectivity of the numeral embedding or external induction on M. -/

open Classical in
def put (s : M → X) (i : M) (a : X) : M → X := fun j => if j = i then a else s j

@[simp] theorem here (s : M → X) (i : M) (a : X) : put s i a i = a := by simp [put]
theorem away (s : M → X) (a : X) (h : i ≠ j) : put s j a i = s i := by simp [put,h]
@[simp] theorem shadow (s : M → X) (i : M) (a b : X) :
    put (put s i a) i b = put s i b := by
  funext j; by_cases k : j = i <;> simp [put,k]
@[simp] theorem same (s : M → X) (i : M) : put s i (s i) = s := by
  funext j; by_cases k : j = i <;> simp [put,k]
theorem commute (s : M → X) (a b : X) (h : i ≠ j) :
    put (put s i a) j b = put (put s j b) i a := by
  funext t
  by_cases e : t = i
  · subst t; simp [put,h]
  · simp [put,e]

/-- Tarski equations on the assignments used by the interpretation.
One may totalize the syntax by treating ill-formed leaves as false.
Separation and replacement below are required only for certified matrices. -/
structure Interpretation (M X : Type) [Ops M] where
  mem : X → X → Prop
  name : M → X
  good : (M → X) → Prop
  update : ∀ {s}, good s → ∀ i a, good (put s i a)
  holds : M → (M → X) → Prop
  eqn : ∀ {s}, good s → ∀ i j, holds (equal i j) s ↔ s i = s j
  elt : ∀ {s}, good s → ∀ i j, holds (member i j) s ↔ mem (s i) (s j)
  neg : ∀ {s}, good s → ∀ p, holds (negS p) s ↔ ¬ holds p s
  imp : ∀ {s}, good s → ∀ p q, holds (impS p q) s ↔ (holds p s → holds q s)
  all : ∀ {s}, good s → ∀ i p, holds (allS i p) s ↔ ∀ a, holds p (put s i a)
  zero : ∀ a, ¬ mem a (name (num 0))
  succ : ∀ m a, mem a (name (S m)) ↔ mem a (name m) ∨ a = name m

namespace Interpretation
variable [Ops M]
variable (V : Interpretation M X) {s : M → X}
def TrueAtAll (p : M) := ∀ s, V.good s → V.holds p s
def Independent (p i : M) := ∀ s, V.good s → ∀ a, V.holds p (put s i a) ↔ V.holds p s
def Below (p h : M) := ∀ i, ¬ lt i h → V.Independent p i
def Subst (p i j q : M) :=
  ∀ s, V.good s → (V.holds q s ↔ V.holds p (put s i (s j)))
def Names (m i p : M) :=
  lt i (num 2) ∧ ∀ s, V.good s → s i = V.name m → V.holds p s

theorem conj (g : V.good s) (p q : M) : V.holds (andS p q) s ↔ V.holds p s ∧ V.holds q s := by
  rw [andS,V.neg g,V.imp g,V.neg g]
  grind
theorem disj (g : V.good s) (p q : M) : V.holds (orS p q) s ↔ V.holds p s ∨ V.holds q s := by
  rw [orS,V.imp g,V.neg g]
  grind
theorem equiv (g : V.good s) (p q : M) : V.holds (iffS p q) s ↔ (V.holds p s ↔ V.holds q s) := by
  rw [iffS,V.conj g,V.imp g,V.imp g]
  exact ⟨fun h => ⟨h.1,h.2⟩,fun h => ⟨h.mp,h.mpr⟩⟩
theorem exists_ (g : V.good s) (x p : M) :
    V.holds (exS x p) s ↔ ∃ a, V.holds p (put s x a) := by
  rw [exS,V.neg g,V.all g,Classical.not_forall]
  exact exists_congr fun a => by rw [V.neg (V.update g _ _),Classical.not_not]

theorem atom_ind (h : IsAtom p a b) (ha : a ≠ i) (hb : b ≠ i) :
    V.Independent p i := by
  intro s g u
  rcases h with rfl | rfl
  · rw [V.eqn (V.update g _ _),V.eqn g,away _ _ ha,away _ _ hb]
  · rw [V.elt (V.update g _ _),V.elt g,away _ _ ha,away _ _ hb]

theorem neg_ind (d : V.Independent p i) : V.Independent (negS p) i := by
  intro s g u
  rw [V.neg (V.update g _ _),V.neg g,d s g]
theorem imp_ind (d : V.Independent p i) (e : V.Independent q i) :
    V.Independent (impS p q) i := by
  intro s g u
  rw [V.imp (V.update g _ _),V.imp g,d s g,e s g]
theorem all_ind (d : x = i ∨ V.Independent p i) : V.Independent (allS x p) i := by
  intro s g u
  rw [V.all (V.update g _ _),V.all g]
  apply forall_congr'
  intro v
  by_cases e : x = i
  · subst x; rw [shadow]
  · rw [commute _ _ _ (Ne.symm e)]
    exact d.resolve_left e _ (V.update g _ _) u

omit [Ops M] in
theorem change_var (s : M → X) (h : Change i j x y) : s y = put s i (s j) x := by
  rcases h with ⟨rfl,rfl⟩ | ⟨n,rfl⟩
  · exact (here ..).symm
  · exact (away _ _ n).symm

theorem all_sub (e : x ≠ i) (f : x ≠ j) (h : V.Subst p i j q) :
    V.Subst (allS x p) i j (allS x q) := by
  intro s g
  rw [V.all g,V.all (V.update g _ _)]
  apply forall_congr'
  intro a
  rw [h _ (V.update g _ _),away _ _ f.symm,commute _ _ _ e]

theorem all_valid (x : M) (h : V.TrueAtAll p) : V.TrueAtAll (allS x p) :=
  fun _ g => (V.all g x p).mpr fun _ => h _ (V.update g _ _)

end Interpretation

end
end F1PA.Reading

