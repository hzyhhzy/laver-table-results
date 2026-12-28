import F1PA.ComprehendAmbient
/-! §§14–17. The cut construction supplies the two neighboring boards,
richness and elementary inclusion, and both schemes for every outer
code with its PA certificate. All remaining hypotheses of this route
are displayed in Source, including the raw ambient language data. -/
namespace F1PA.Labels
open F1PA.Reading
open LTF.A.Model
open Board
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 6500
variable {X Y Z M I J : Type} {n : Nat}
namespace Cut


structure Source (M : Type) [Ops M] [IsPA M] (k : Kind) where
  X : Type
  A : Space X
  K : Chain A M
  i : M
  hi : lt i K.last
  hj : lt (S i) K.last
  cells : Cells K
  shift : Shift K A.bare
  record : Record cells A.bare
  raw : Enum (A.board (K.y i)) M
  digits : Digits raw
  auxiliary : Auxiliary cells raw digits k
  trials : Trials M
  agenda : Agenda M
  moves : agenda.Moves trials
  signs : Agenda.Signs moves.feasible
  atoms : signs.Atoms (digits.names ((shift.bare record).rich hi))
  chart : Transport.Chart atoms.diagram
  arithmetic : chart.Arithmetic moves.feasible
  requests : chart.Requests moves.feasible

def Source.base [Ops M] [IsPA M] {k : Kind} (H : Source M k) : Base M k where
  X := H.X
  A := H.A
  K := H.K
  i := H.i
  hi := H.hi
  hj := H.hj
  laws := H.shift.bare H.record
  raw := H.raw
  digits := H.digits
  trials := H.trials
  agenda := H.agenda
  moves := H.moves
  signs := H.signs
  atoms := H.atoms
  translate := H.auxiliary.translates H.atoms
  chart := H.chart
  arithmetic := H.arithmetic
  requests := H.requests

def Source.localBase [Ops M] [IsPA M] {k : Kind} (H : Source M k) : LocalBase M k :=
  H.base.localBase

def Inputs : Prop :=
  ∀ (M : Type) [Ops M] [IsPA M], sat (Internal.empty (M:=M)) Tot →
    ∀ b : M, lt (num 1) b → ∃ H : Source M .seg,
      Sets.HasObservations H.atoms.diagram.mem (H.atoms.diagram.interpretation.name b)

theorem Inputs.observations (I : Inputs) : Observations := by
  intro M _ _ t b h
  obtain ⟨H,v⟩ := I M t b h
  exact ⟨H.localBase,v⟩

theorem Inputs.target (I : Inputs) : Target := of_observations I.observations
end Cut
end
end F1PA.Labels
