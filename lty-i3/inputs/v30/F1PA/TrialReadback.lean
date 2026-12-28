import F1PA.MatrixSubstitution
import F1PA.NamedQuotient
import F1PA.FromDiagram
/-! Simultaneous realization of all the numeric names of an internal
assignment and a single bounded truth atom, followed by substitution. -/
namespace F1PA.Reading
open LTF.A.Model
open LTF.A.Model.Sequence
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 5000
variable {M : Type} [Ops M]
variable {a b c d e f g h i j k l n m x y z q t u : M}


variable [IsPA M] {T : Trials M} {A : Agenda M} {H : A.Feasible T} {D : Diagram M}

structure ArithmeticAtoms (H : A.Feasible T) (D : Diagram M) where
  digit : M → M → M
  graph : ∀ b, Definable₂ (fun i z => z = digit b i)
  value : M → M → M → M → Prop
  values : ∀ w b, Definable₂ (value w b)
  present : ∀ b i, D.Numeric (D.entry b i) → Agenda.chosen H (digit b i)
  actual : ∀ w b i, T.satisfies w (digit b i) → ∃ v, value w b i v
  atom : M → M → M → M
  translate : ∀ n q f, Prov Tr.rules (tag 1 [n,q,f]) → ∀ b,
    (∀ i, lt i n → D.Numeric (D.entry b i)) → D.test f b →
    Agenda.chosen H (atom n q b)
  positive : ∀ w n q b, T.satisfies w (atom n q b) →
    ∀ t, Drops t n (num 0) → Matrix.Reads (value w b) n t → Holds q t

namespace ArithmeticAtoms
variable (R : ArithmeticAtoms H D)

theorem simultaneous (a : Agenda.chosen H x) (h : ∀ i, lt i n → D.Numeric (D.entry b i)) :
    ∃ w, T.satisfies w x ∧ ∀ i, lt i n → ∃ v, R.value w b i v := by
  let P := A.process T H
  have d : Definable₂ (fun i c => bit c (R.digit b i)) := by
    have e : Definable₂ (fun i c => ∃ z, z = R.digit b i ∧ bit c z) := by
      apply dp_ex
      exact dp_and (app₂ (R:=fun i z => z = R.digit b i) (R.graph b) (dt_var 1) (dt_var 0))
        (app₂ Packet.bit_def (dt_var 2) (dt_var 0))
    simpa using e
  obtain ⟨j,c,u,t⟩ := P.jointly n d (fun i _ _ sub v => sub _ v)
    (fun i l => R.present b i (h i l))
  obtain ⟨i,k,v,s⟩ := a
  obtain ⟨_,m,p,y,z⟩ := P.joins u v
  obtain ⟨w,_,e⟩ := (show T.viable m from P.viable_at p) (num 0)
  exact ⟨w,e _ (z _ s),fun i l => R.actual w b i (e _ (y _ (t i l)))⟩

include R in
theorem realizations : D.Realizations := by
  intro a n p q f sub tr b h u
  obtain ⟨w,j,k⟩ := R.simultaneous (R.translate _ _ _ tr b h u) h
  exact Matrix.read sub (R.values w b) k (R.positive _ _ _ _ j)

end ArithmeticAtoms

end
end F1PA.Reading

