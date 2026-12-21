import ThreeHuge.Write
import ThreeHuge.Fill

noncomputable section
open Cardinal
open scoped Classical
set_option linter.unusedSectionVars false
namespace ThreeHuge
universe u
variable {O : Type u} [LinearOrder O] [OrderTop O] [OrderBot O] [WellFoundedLT O]


open Tree Set

/-- This is the ordinary period of a binary Laver table's first row.
The arguments are natural-number representatives, not a new operation. -/
def Period32 (s : ℕ) := (tables s).FirstZero 1 32

def Q5 (s : ℕ) : Prop := Period32 s ∧ ∀ m < s, ¬ Period32 m

theorem Huge.period32 {ι : Type u} {U : Ultra ι} {D : ι → Set O} {k l m s : O}
    (v : Huge U D k l m s) : ∃ n, (tables n).FirstZero 1 32 := by
  have big := v.large
  have small := size_all big v.endpt
  obtain ⟨B,hB⟩ := tree_selection big v.endpt v.normal
  have sample : Sampling U (fun x => marked s (D x)) B :=
    ⟨marked_full v.endpt v.normal,hB⟩
  obtain ⟨x,⟨p,hp,eq,e⟩,sel,full⟩ := U.together (stretches v)
    (U.both sample.selected (sample.filled small))
  rw [← eq] at sel full
  exact (Conversion.jump hp sel full).gives32 small e

theorem least32 (h : ∃ n, (tables n).FirstZero 1 32) : ∃ n, Q5 n := by
  let A := {n | Period32 n}
  have he : A.Nonempty := h
  let n := wellFounded_lt.min A he
  exact ⟨n,wellFounded_lt.min_mem A he,fun m l e =>
    l.not_ge (WellFounded.min_le wellFounded_lt (show m ∈ A from e))⟩

theorem Huge.q5 {ι : Type u} {U : Ultra ι} {D : ι → Set O} {k l m s : O}
    (v : Huge U D k l m s) : ∃ n, Q5 n := least32 v.period32


end ThreeHuge
