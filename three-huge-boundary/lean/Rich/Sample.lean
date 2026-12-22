import Rich.Transfer

noncomputable section
open Cardinal Set
open scoped Classical
set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace ThreeHuge.Tree
universe u
variable {O : Type u} [LinearOrder O] [OrderTop O] [OrderBot O] [WellFoundedLT O]
variable {a b : Tree O} {x z t : O}

structure SampleSup (D : Set O) (a : Tree O) (x z : O) : Prop where
  bound : ∀ i ∈ D, i < x → a.act i ≤ z
  cofinal : ∀ w ∈ D, w < z → ∃ i ∈ D, i < x ∧ w < a.act i

def CorrectSup (D : Set O) (P : Set (Tree O)) : Prop :=
  ∀ a ∈ P, ∀ i ∈ D, ∀ y ∈ D, SampleSup D a i y ↔ SupAt a i y

/-- Counterexamples to heredity can be selected at one input,
one coordinate and its proposed least upper bound. -/
def Tests (D : Set O) (a b : Tree O) : Prop :=
  (∀ i ∈ D, i < a.dom → ∀ y ∈ D, y < a.dom →
      SupAt b i y → SupAt (a.op b) (a.act i) (a.act y)) ∧
  (Rich b → Rich (a.op b))

def Enough (D : Set O) (P : Set (Tree O)) : Prop :=
  ∀ a ∈ P, (∀ b ∈ P, b ∈ X a.dom → Tests D a b) → Rich a

namespace Sampling
variable {ι : Type u} {U : Ultra ι} {I : ι → Set O} {P : ι → Set (Tree O)}
  (u : Sampling U I P)
include u

theorem oneSup (a : Tree O) (i y : O) :
    U.many fun x => SampleSup (I x) a i y ↔ SupAt a i y := by
  by_cases h : SupAt a i y
  · apply U.mono (u.line.diag (fun x w => w < y → ∃ j ∈ I x, j < i ∧ w < a.act j) ?_)
    · intro x hx
      exact ⟨fun _ => h,fun _ => ⟨fun j _ l => h.bound _ l,hx⟩⟩
    · intro w _
      by_cases e : w < y
      · obtain ⟨j,v,k⟩ := h.cofinal w e
        exact U.mono (u.coord j) fun x hj _ => ⟨j,hj,v,k⟩
      exact U.pure fun _ k => (e k).elim
  apply U.by_contra
  intro nc
  apply h
  have take : U.many fun x => SampleSup (I x) a i y :=
    U.mono nc fun x hn => of_not_not fun no => hn ⟨fun e => (no e).elim,fun e => (h e).elim⟩
  constructor
  · intro j hj
    obtain ⟨_,e,g⟩ := U.together take (u.coord j)
    exact e.bound j g hj
  · intro w hw
    obtain ⟨_,e,g⟩ := U.together take (u.coord w)
    obtain ⟨j,_,l,v⟩ := e.cofinal w g hw
    exact ⟨j,l,v⟩

theorem correct : U.many fun x => CorrectSup (I x) (P x) := by
  apply u.trees.diag
  intro a _
  exact u.line.diag₂ u.line fun i _ y _ => u.oneSup a i y

theorem sufficient : U.many fun x => Enough (I x) (P x) := by
  apply u.trees.diag
  intro a _
  apply U.by_contra
  intro neg
  have many : U.many fun x => ∀ b ∈ P x, b ∈ X a.dom → Tests (I x) a b :=
    U.mono neg (fun _ h => of_not_not fun g => h fun v => (g v).elim)
  have hr : Rich a := by
    apply (rich_iff _).mpr
    intro _ _ b hb
    have sel := U.mono₂ many (u.actor b hb.2) (fun _ f h => f b h hb)
    refine ⟨?_,U.const (U.mono sel fun _ h => h.2)⟩
    intro i hi y hy v
    obtain ⟨_,w,l,k⟩ := U.together sel (U.both (u.coord i) (u.coord y))
    exact w.1 _ l hi _ k hy v
  exact U.not_both (U.pure fun _ _ => hr) neg

end Sampling

end ThreeHuge.Tree
