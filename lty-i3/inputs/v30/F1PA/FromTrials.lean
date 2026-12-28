import F1PA.WidthStart
import F1PA.Reverse
/-! Sufficiency of one finite-trial construction at the base of the
proof tape. The two label sorts may depend on the base. -/
namespace F1PA.Labels
open F1PA.Reading LTF.A.Model
noncomputable section
set_option maxRecDepth 6000
set_option maxHeartbeats 2500000

structure LocalBase (M : Type) [Ops M] [IsPA M] (k : Kind) where
  X : Type
  Y : Type
  B : Board X
  C : Board Y
  f : X → Y
  incl : B.Inclusion C f
  raw : Enum B M
  digits : Digits raw
  trials : Trials M
  agenda : Agenda M
  moves : agenda.Moves trials
  signs : Agenda.Signs moves.feasible
  atoms : signs.Atoms (digits.names incl.small)
  matrices : Collapse.Matrices atoms.diagram.interpretation
    (Digits.collapse atoms) C f k
  chart : Transport.Chart atoms.diagram
  arithmetic : chart.Arithmetic moves.feasible
  requests : chart.Requests moves.feasible

variable {M : Type} [Ops M] [IsPA M] {k : Kind} {b : M}

namespace LocalBase
variable (L : LocalBase M k)
abbrev D := L.atoms.diagram

theorem theory : L.D.interpretation.ZFData k :=
  Collapse.theory (Digits.collapse L.atoms) L.incl L.matrices

theorem pure : LTF.HUGE.Standard.PureZF L.D.mem :=
  L.D.interpretation.pure L.D.codes.inhabited L.theory

theorem work (widths : L.D.interpretation.Widths k b) :
    L.atoms.diagram.interpretation.Work k b :=
  ⟨L.atoms.diagram.codes.inhabited,
   L.theory,widths, L.atoms.diagram.codes.row k,
   L.atoms.diagram.codes.hit, L.atoms.diagram.realize (Transport.Chart.realizations L.arithmetic L.requests)⟩

end LocalBase

structure LocalSystem (M : Type) [Ops M] [IsPA M] (k : Kind) (b : M)
    extends LocalBase M k where
  widths : toLocalBase.D.Widths k b

def TrialConstruction (k : Kind) : Prop :=
  ∀ (M : Type) [Ops M] [IsPA M], sat (Internal.empty (M:=M)) Tot →
    ∀ b : M, lt (num 1) b → Nonempty (LocalSystem M k b)

theorem construction (H : TrialConstruction k) : Construction k := by
  intro M _ _ t b h
  obtain ⟨L⟩ := H M t b h
  exact ⟨_,_,L.toLocalBase.work (L.toLocalBase.D.widths L.widths)⟩

end
end F1PA.Labels

namespace F1PA

theorem of_trials (H : Labels.TrialConstruction .cone) : Target :=
  of_construction (Labels.construction H)

end F1PA

