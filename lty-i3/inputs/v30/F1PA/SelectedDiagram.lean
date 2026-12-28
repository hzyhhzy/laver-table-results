import F1PA.JointRead
/-! A representative diagram obtained from command decisions. Logical
connectives are consequences of the command law, not part of the diagram
data to be supplied. -/
namespace F1PA.Reading
open LTF.A.Model
open LTF.A.Model.Sequence
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 5000
variable {M : Type} [Ops M]
variable {a b c d e f g h i j k l n m x y z q t u : M}

open LTF.B.FromTape.Source

structure Records (M : Type) [Ops M] where
  search : Process M
  tests : TestCodes M
  reject : M → M → M
  same : Setoid M
  edge : M → M → Prop
  congr : ∀ {x x' y y'}, same.r x x' → same.r y y' → (edge x y ↔ edge x' y')
  entry : M → M → M
  write : M → M → M → M
  numeral : M → M
  top : ∀ a i x, same.r (entry (write a i x) i) x
  keep : ∀ a i x j, j ≠ i → same.r (entry (write a i x) j) (entry a j)
  zero : ∀ x, ¬edge x (numeral (num 0))
  succ : ∀ i x, edge x (numeral (S i)) ↔ edge x (numeral i) ∨ same.r x (numeral i)
  eqDef : Definable (fun r => ∃ a i b j, r = tag 0 [a,i,b,j] ∧ same.r (entry a i) (entry b j))
  nameDef : Definable (fun r => ∃ a i m, r = tag 0 [a,i,m] ∧ same.r (entry a i) (numeral m))

namespace Records
variable (R : Records M)
def yes (p a : M) := R.search.Selected (R.tests.mark p a)
def no (p a : M) := R.search.Selected (R.reject p a)

structure Decisions where
  total : ∀ p a, R.yes p a ∨ R.no p a
  incompatible : ∀ p a c, R.search.viable c → R.search.has c (R.tests.mark p a) →
    R.search.has c (R.reject p a) → False
  stable : ∀ p a b, (∀ i, R.same.r (R.entry a i) (R.entry b i)) →
    (R.yes p a ↔ R.yes p b)
  eqn : ∀ a i j, R.yes (equal i j) a ↔ R.same.r (R.entry a i) (R.entry a j)
  member : ∀ a i j, R.yes (LTF.B.FromTape.Source.member i j) a ↔ R.edge (R.entry a i) (R.entry a j)
  neg : ∀ a p, R.yes (negS p) a ↔ R.no p a
  imp : ∀ a p q, Process.Command R.search (R.tests.mark (impS p q) a)
      (fun (_ : Unit) z => z = R.tests.mark p a ∨ z = R.reject q a)
  all : ∀ a i p, Process.Command R.search (R.tests.mark (allS i p) a)
      (fun x z => z = R.reject p (R.write a i x))

variable [IsPA M] (H : R.Decisions)
include H
theorem complement (p a : M) : R.no p a ↔ ¬ R.yes p a := by
  constructor
  · rintro ⟨i,c,x,k⟩ ⟨j,d,y,t⟩
    obtain ⟨_,_,u,v,w⟩ := R.search.joins x y
    exact H.incompatible p a _ (R.search.viable_at u) (w _ t) (v _ k)
  exact (H.total p a).resolve_left

theorem implies (a p q : M) : R.yes (impS p q) a ↔ (R.yes p a → R.yes q a) := by
  rw [yes,(H.imp a p q).law]
  constructor
  · intro h u
    apply Classical.byContradiction
    intro t
    apply h
    refine ⟨(),?_⟩
    intro z w
    rcases w with rfl|rfl
    · exact u
    exact (R.complement H q a).mpr t
  rintro d ⟨_,s⟩
  exact (R.complement H q a).mp (s _ (.inr rfl)) (d (s _ (.inl rfl)))

theorem every (a i p : M) : R.yes (allS i p) a ↔ ∀ x, R.yes p (R.write a i x) := by
  rw [yes,(H.all a i p).law]
  constructor
  · intro h x
    apply Classical.byContradiction
    intro k
    exact h ⟨x,fun z e => e.symm ▸ (R.complement H _ _).mpr k⟩
  rintro d ⟨x,s⟩
  exact (R.complement H _ _).mp (s _ rfl) (d x)

def diagram (H : R.Decisions) : Diagram M where
  same := R.same
  edge := R.edge
  congr := R.congr
  entry := R.entry
  write := R.write
  numeral := R.numeral
  top := R.top
  keep := R.keep
  test := R.yes
  stable := H.stable
  eqn := H.eqn
  member := H.member
  neg := fun a p => (H.neg a p).trans (R.complement H _ _)
  imp := R.implies H
  all := R.every H
  zero := R.zero
  succ := R.succ
  eqDef := R.eqDef
  nameDef := R.nameDef
  truthDef := R.tests.truth_def R.search

end Records
end
end F1PA.Reading
