import F1PA.Diagram

/-! Separation and replacement descend to actual quotient sets.
Uniqueness in the input is only modulo the relation on representatives. -/
namespace F1PA.Reading
open LTF.A.Model
open LTF.A.Model.Sequence (Prov tag)
open LTF.B.FromTape.Source
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 6000
variable {M : Type} [Ops M] {k : Kind} {B : M}


namespace Diagram
variable (D : Diagram M)

def two (p a x y : M) := D.test p (D.write (D.write a (num 0) x) (num 1) y)

theorem read_two (p a x y : M) :
    D.holds p (put (put (D.env a) (num 0) (D.rep x)) (num 1) (D.rep y)) ↔ D.two p a x y := by
  rw [← D.env_write,← D.env_write,D.truth]
  exact Iff.rfl

structure SetRequirements (k : Kind) : Prop where
  fixed : ∀ p, Fixed p → ∀ a, D.test p a
  separate : ∀ p h, F1PA.ZF.Row k 0 [p,h] → ∀ a x, ∃ y, ∀ z,
    D.edge z y ↔ D.edge z x ∧ D.test p (D.write a (num 0) z)
  replace : ∀ p h, F1PA.ZF.Row k 0 [p,h] → ∀ a x,
    (∀ u, D.edge u x → ∃ v, D.two p a u v ∧ ∀ t, D.two p a u t → D.same.r t v) →
       ∃ y, ∀ v, D.edge v y ↔ ∃ u, D.edge u x ∧ D.two p a u v

theorem theory (W : D.SetRequirements k) : D.interpretation.ZFData k := by
  constructor
  · rintro p fp _ ⟨a,rfl⟩
    exact (D.truth p a).mpr (W.fixed _ fp _)
  · rintro p h hp _ ⟨a,rfl⟩ x
    obtain ⟨x,rfl⟩ := D.project x
    obtain ⟨y,s⟩ := W.separate _ _ hp a x
    refine ⟨D.rep y,?_⟩
    intro u
    obtain ⟨z,rfl⟩ := D.project u
    exact (s z).trans (and_congr_right fun _ => (D.true_write ..).symm)
  rintro p h hp _ ⟨a,rfl⟩ x
  obtain ⟨x,rfl⟩ := D.project x
  intro F total
  have single (u : M) (h : D.edge u x) :
      ∃ v, D.two p a u v ∧ ∀ t, D.two p a u t → D.same.r t v := by
    obtain ⟨v,d,uniq⟩ := total (D.rep u) h
    obtain ⟨v,rfl⟩ := D.project v
    exact ⟨v,(D.read_two ..).mp d,fun t ht =>
      (D.rep_eq ..).mp (uniq (D.rep t) ((D.read_two ..).mpr ht))⟩
  obtain ⟨y,d⟩ := W.replace _ _ hp a x single
  refine ⟨D.rep y,?_⟩
  intro w
  obtain ⟨v,rfl⟩ := D.project w
  apply (d v).trans
  constructor
  · rintro ⟨u,m,t⟩
    exact ⟨D.rep u,m,(D.read_two ..).mpr t⟩
  rintro ⟨z,m,t⟩
  obtain ⟨u,rfl⟩ := D.project z
  exact ⟨u,m,(D.read_two ..).mp t⟩

def Widths (k : Kind) (B : M) := ∀ m, lt (num 0) m → lt m B → ∀ a,
  D.test (F1PA.ZF.body k) (D.write a (num 0) (D.numeral m))

theorem widths (W : D.Widths k B) : D.interpretation.Widths k B := by
  rintro m p l _ ⟨a,rfl⟩
  exact (D.true_write ..).mpr (W m p l a)

end Diagram
end
end F1PA.Reading
