import F1PA.OuterSyntax
/-! Sign induction with the double command semantics of §8.2.
Implication is the negation of a conjunction. Universal quantification is
the negation of an existential. No recursion along an external order on M. -/
namespace F1PA.Reading
open LTF.A.Model
open LTF.A.Model.Sequence
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 5000
variable {M : Type} [Ops M]
variable {a b c d e f g h i j k l n m x y z q t u : M}

open LTF.B.FromTape.Source
namespace Agenda
variable [IsPA M] {A : Agenda M} {T : Trials M} {H : A.Feasible T}

/-- Positive and negative signs, with separate codes for the inner
commands. No Boolean equations for compound formulas are required. -/
structure Signs (H : A.Feasible T) where
  pos : TestCodes M
  neg : TestCodes M
  leaf : ∀ p a, Leaf p → ∃ i j, Nonempty (Refusal H i (pos.mark p a)) ∧
    Nonempty (Refusal H j (neg.mark p a)) ∧ Clash T (pos.mark p a) (neg.mark p a) ∧ Clash T i j
  swap : ∀ p a, pos.mark (negS p) a = neg.mark p a ∧ neg.mark (negS p) a = pos.mark p a
  conjunction : ∀ p q a, ∃ t i j,
    Nonempty (Both H t (pos.mark p a) (neg.mark q a)) ∧
    Nonempty (Refusal H (neg.mark (impS p q) a) t) ∧
    Nonempty (Refusal H i (neg.mark p a)) ∧ Nonempty (Refusal H j (pos.mark q a)) ∧
    Nonempty (Both H (pos.mark (impS p q) a) i j)
  existential : ∀ i p a, ∃ t k,
    Nonempty (Bind H t (fun x => neg.mark p (Store.write a i x))) ∧
    Nonempty (Refusal H (neg.mark (allS i p) a) t) ∧
    (∀ x, Nonempty (Refusal H (k x) (pos.mark p (Store.write a i x)))) ∧
    Nonempty (Bind H (pos.mark (allS i p) a) k)

namespace Signs
variable (Sg : Signs H)
def yes (p a : M) := chosen H (Sg.pos.mark p a)
def no (p a : M) := chosen H (Sg.neg.mark p a)
def dual (p : M) := ∀ a, Sg.no p a ↔ ¬Sg.yes p a

theorem positive_def : Definable₂ Sg.yes := Sg.pos.truth_def (A.process T H)
theorem negative_def : Definable₂ Sg.no := Sg.neg.truth_def (A.process T H)

theorem dual_def : Definable Sg.dual := by
  unfold Definable dual
  apply dp_all
  exact dp_iff (app₂ Sg.negative_def (dt_var 1) (dt_var 0))
    (dp_not (app₂ Sg.positive_def (dt_var 1) (dt_var 0)))

theorem flip (u : Sg.dual p) (a : M) : Sg.yes p a ↔ ¬Sg.no p a := by
  rw [u,Classical.not_not]

theorem implication (u : Sg.dual p) (v : Sg.dual q) (a : M) :
    (Sg.yes (impS p q) a ↔ (Sg.yes p a → Sg.yes q a)) ∧
    (Sg.no (impS p q) a ↔ ¬ Sg.yes (impS p q) a) := by
  obtain ⟨_,_,_,⟨d⟩,⟨r⟩,⟨i⟩,⟨j⟩,⟨t⟩⟩ := Sg.conjunction p q a
  have f := conj_signs (u a) (Sg.flip v a) d r i j t
  change (Sg.no (impS p q) a ↔ Sg.yes p a ∧ Sg.no q a) ∧
    (Sg.yes (impS p q) a ↔ ¬ Sg.no (impS p q) a) at f
  rw [v a] at f
  grind

theorem universal (u : Sg.dual p) (a i : M) :
    (Sg.yes (allS i p) a ↔ ∀ x, Sg.yes p (Store.write a i x)) ∧
    (Sg.no (allS i p) a ↔ ¬ Sg.yes (allS i p) a) := by
  obtain ⟨t,k,⟨r⟩,⟨s⟩,g,⟨l⟩⟩ := Sg.existential i p a
  have f := ex_signs (fun x => Sg.flip u (Store.write a i x)) r s
    (fun x => Classical.choice (g x)) l
  change (Sg.no (allS i p) a ↔ ∃ x, Sg.no p (Store.write a i x)) ∧
    (Sg.yes (allS i p) a ↔ ¬ Sg.no (allS i p) a) at f
  constructor
  · rw [f.2,f.1]
    rw [not_exists]
    exact forall_congr' fun _ => (Sg.flip u _).symm
  rw [f.2,Classical.not_not]

theorem complete (p : M) : Sg.dual p := by
  apply syntax_induct Sg.dual_def _ _ _ _ p
  · intro p h a
    obtain ⟨_,_,⟨v⟩,⟨w⟩,g,t⟩ := Sg.leaf p a h
    exact complement v w g t
  · intro p h a
    obtain ⟨x,y⟩ := Sg.swap p a
    unfold yes no
    rw [x,y]
    exact Sg.flip h a
  · exact fun _ _ u v a => (Sg.implication u v a).2
  exact fun i _ u a => (Sg.universal u a i).2

theorem negation (p a : M) : Sg.yes (negS p) a ↔ ¬Sg.yes p a := by
  have h : Sg.yes (negS p) a ↔ Sg.no p a := by unfold yes no; rw [(Sg.swap p a).1]
  exact h.trans (Sg.complete p a)

theorem implies (p q a : M) : Sg.yes (impS p q) a ↔ (Sg.yes p a → Sg.yes q a) :=
  (Sg.implication (Sg.complete p) (Sg.complete q) a).1

theorem every (i p a : M) : Sg.yes (allS i p) a ↔ ∀ x, Sg.yes p (Store.write a i x) :=
  (Sg.universal (Sg.complete p) a i).1

end Signs
end Agenda

end
end F1PA.Reading

