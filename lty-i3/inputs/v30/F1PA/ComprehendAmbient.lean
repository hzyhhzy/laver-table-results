import F1PA.ComprehendRecord
namespace F1PA.Labels
open F1PA.Reading
open LTF.A.Model
open Board
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 6500
variable {X Y Z M I J : Type} {n : Nat}
namespace Cut

variable {A : Space X} {E : Block A Z} {Γ : Slots I X} {u v x y z a b c d : X}
variable [Ops M] {K : Chain A M}

open LTF.B.FromTape.Source
variable [IsPA M] {i : M} {mode : Kind}
variable {N : Enum (A.board (K.y i)) M} {D : Digits N} {H : (A.board (K.y i)).Rich}
variable {U : Agenda M} {T : Trials M} {F : U.Feasible T} {G : Agenda.Signs F}


/-- The part of the ambient elementary shift and the definability
of selected tests used by the cut argument. -/
structure Shift (K : Chain A M) (E : Block A Z) : Prop where
  elem : ∀ {I : Type} {Γ : Slots I X} {P : I → Z → Prop}, Local E Γ P →
    ∀ i j, (∀ x, Γ x → A.h (x i) = x j) → ∀ p, P i p ↔ P j (E.move p)
  definable : ∀ {P : X × X → Z → Prop}, Local E Two P →
    Definable (fun i => ∀ p, P (K.y i,K.y (S i)) p)

/-- Elementarity for the universal closure over one parameter block. -/
def Universal (E : Block A Z) :=
  ∀ {P : X × X → Z → Prop}, Local E Two P → ∀ a b,
    (∀ p, P (a,b) p) → ∀ p, P (A.h a,A.h b) p

variable {B : Cells K}
omit [IsPA M] in
theorem Shift.bare (L : Shift K A.bare) (R : Record B A.bare) : Laws K A.bare := by
  refine ⟨L.elem,?_,L.definable,fun _ _ => rfl,R.unary,R.binary⟩
  intro P h a b d p
  exact (L.elem h (a,b) (A.h a,A.h b) (by intro f w; cases w <;> rfl) p).mp (d p)

omit [IsPA M] in
theorem Shift.block {R : Family A M} {q : M} (L : Shift K (R.block q))
    (u : Universal (R.block q)) (e : Record B (R.block q)) : Laws K (R.block q) := by
  refine ⟨L.elem,u,L.definable,?_,e.unary,e.binary⟩
  intro p h
  exact Subtype.ext (funext fun j => K.fix _ (h j))

structure Auxiliary (B : Cells K) (N : Enum (A.board (K.y i)) M) (D : Digits N)
    (k : Kind) where
  family : Family A M
  semantics : Rules family N D
  tuples : ∀ q h, F1PA.ZF.Row k 0 [q,h] → ∀ a, family.allowed q (tuple N a)
  formulas : ∀ q h, F1PA.ZF.Row k 0 [q,h] →
    Shift K (family.block q) ∧ Universal (family.block q) ∧ Record B (family.block q)

theorem Auxiliary.translates (W : Auxiliary B N D mode) (g : G.Atoms (D.names H)) :
    Translates K i g.diagram.interpretation (Digits.collapse g) mode := by
  apply W.semantics.translate g W.tuples
  intro q h u
  obtain ⟨s,v,r⟩ := W.formulas q h u
  exact s.block v r

theorem Auxiliary.theory (W : Auxiliary B N D mode) (g : G.Atoms (D.names H))
    (s : Shift K A.bare) (r : Record B A.bare) (hi : lt i K.last) (hj : lt (S i) K.last) :
    g.diagram.interpretation.ZFData mode :=
  (W.translates g).theory (s.bare r) hi hj
end Cut
end
end F1PA.Labels
