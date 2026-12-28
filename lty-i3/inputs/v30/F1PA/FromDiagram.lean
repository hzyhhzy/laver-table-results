import F1PA.DiagramZF
import F1PA.FromRanks
/-! A second, representative-level route to the two implications. -/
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

def Numeric (x : M) := ∃ j b, D.same.r (D.entry b j) x ∧ D.test (ZCode.isNat j) b

def Realizations : Prop :=
  ∀ a n p q f, Prov Sequence.Rule (tag 3 [a,n,p,q]) → Prov Tr.rules (tag 1 [n,q,f]) →
    ∀ b, (∀ i, lt i n → D.Numeric (D.entry b i)) → D.test f b →
      ∃ s, Drops s n a ∧ Holds p s

theorem realize (h : D.Realizations) : D.interpretation.Realize := by
  intro a n p q f sub tr hit
  obtain ⟨b,r,u⟩ := (D.codes.hit_iff n f).mp hit
  apply h a n p q f sub tr b _ ((D.truth ..).mp u)
  intro i l
  obtain ⟨j,c,e,d⟩ := r i l
  exact ⟨j,c,(D.rep_eq ..).mp e,(D.truth ..).mp d⟩

theorem work [IsPA M] (law : D.SetRequirements k) (w : D.Widths k B)
    (h : D.Realizations) : D.interpretation.Work k B :=
  ⟨D.codes.inhabited,D.theory law,D.widths w,D.codes.row k,D.codes.hit,D.realize h⟩

end Diagram

def Diagrams (k : Kind) : Prop :=
  ∀ (M : Type) [Ops M] [IsPA M], sat (Internal.empty (M:=M)) Tot →
    ∀ B : M, lt (num 1) B → ∃ D : Diagram M, D.SetRequirements k ∧ D.Widths k B ∧ D.Realizations

theorem construction (C : Diagrams k) : Construction k := by
  intro M _ _ t B h
  obtain ⟨D,s,u,w⟩ := C M t B h
  exact ⟨D.Class,D.interpretation,D.work s u w⟩

theorem positive_of_diagrams (C : Diagrams .cone) : Laver.Arith.PA (Tot.imp (RF .seg)) :=
  positive (construction C)

end
end F1PA.Reading

namespace F1PA

theorem from_diagram (C : Reading.Diagrams .cone) (H : Sets.RankRules) : Target :=
  from_ranks (Reading.construction C) H

end F1PA
