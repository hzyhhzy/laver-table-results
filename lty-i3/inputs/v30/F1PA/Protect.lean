import F1PA.ProtectSelected
/-! Finite record comparison, §§7–12.1, and its use on marked
trials. Instantiation requires the finite label tables, their
future slots, and the interpretation of the marks on trials. -/
namespace F1PA.Protect
open LTF.A.Model F1PA.Reading
noncomputable section
variable {M : Type} [Ops M] [IsPA M] {T : Trials M} {A : Agenda M}

/-- Bundle auxiliary domains for a single pair of signed marks. -/
structure Link (T : Trials M) (r d : Bool → M) where
  W : Type
  X : Type
  Y : Type
  F : Path M W
  G : Path M X
  H : Path M Y
  g : M
  record : Record F G H g
  marks : Selected record T
  read : marks.read = r
  formula : marks.formula = d

theorem Link.law {r d : Bool → M} (L : Link T r d) {B : A.Feasible T}
    (hr : Agenda.chosen B (r false) ↔ ¬Agenda.chosen B (r true))
    (hd : Agenda.chosen B (d false) ↔ ¬Agenda.chosen B (d true)) :
    Agenda.chosen B (r true) ↔ Agenda.chosen B (d true) := by
  have h := L.marks.law (B:=B)
  rw [L.read,L.formula] at h
  exact h hr hd

end
end F1PA.Protect
