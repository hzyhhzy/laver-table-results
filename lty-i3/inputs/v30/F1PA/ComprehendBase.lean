import F1PA.ComprehendMatrices
namespace F1PA.Labels
open F1PA.Reading
open LTF.A.Model
open Board
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 6500
variable {X Y Z M I J : Type} {n : Nat}
namespace Cut


/-- Input to the label step with the two neighboring boards, inclusion
and both ZF scheme obligations discharged by §§15–17. -/
structure Base (M : Type) [Ops M] [IsPA M] (k : Kind) where
  X : Type
  A : Space X
  K : Chain A M
  i : M
  hi : lt i K.last
  hj : lt (S i) K.last
  laws : Laws K A.bare
  raw : Enum (A.board (K.y i)) M
  digits : Digits raw
  trials : Trials M
  agenda : Agenda M
  moves : agenda.Moves trials
  signs : Agenda.Signs moves.feasible
  atoms : signs.Atoms (digits.names (laws.rich hi))
  translate : Translates K i atoms.diagram.interpretation (Digits.collapse atoms) k
  chart : Transport.Chart atoms.diagram
  arithmetic : chart.Arithmetic moves.feasible
  requests : chart.Requests moves.feasible

def Base.localBase [Ops M] [IsPA M] {k : Kind} (H : Base M k) : LocalBase M k where
  X := Seg H.A (H.K.y H.i)
  Y := Seg H.A (H.K.y (S H.i))
  B := H.A.board (H.K.y H.i)
  C := H.A.board (H.K.y (S H.i))
  f := Chain.inc H.hi
  incl := H.laws.inclusion H.hi H.hj
  raw := H.raw
  digits := H.digits
  trials := H.trials
  agenda := H.agenda
  moves := H.moves
  signs := H.signs
  atoms := H.atoms
  matrices := H.translate.matrices H.hi H.hj
  chart := H.chart
  arithmetic := H.arithmetic
  requests := H.requests
end Cut
end
end F1PA.Labels
