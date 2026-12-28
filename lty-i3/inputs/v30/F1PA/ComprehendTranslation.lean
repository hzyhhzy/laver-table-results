import F1PA.ComprehendTuples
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

variable {R : Family A M}
theorem Rules.forall_names (E : Rules R N D) (j p a : M) :
    R.named N (allS j p) a ↔ ∀ x, R.named N p (Store.write a j x) := by
  rw [E.all]
  constructor
  · intro b x
    rw [Family.named,tuple_write]
    exact b _
  intro b x
  obtain ⟨k,rfl⟩ := N.onto x
  specialize b k
  rw [Family.named,tuple_write] at b
  exact b

/-- Strong induction *inside* M on the original arithmetic code.
No external bound on the syntax depth or arity is used. -/
theorem Rules.matchesSigns (E : Rules R N D) (g : G.Atoms (D.names H)) (p a : M) :
    R.named N p a ↔ G.yes p a := by
  let P := fun p => ∀ a, R.named N p a ↔ G.yes p a
  have d : Definable P := by
    unfold Definable P
    apply dp_all
    exact dp_iff (app₂ E.definable (dt_var 1) (dt_var 0))
      (app₂ G.positive_def (dt_var 1) (dt_var 0))
  suffices P p from this a
  apply syntax_induct d _ _ _ _ p
  · intro p h b
    by_cases u : ∃ j k, IsAtom p j k
    · obtain ⟨j,k,rfl|rfl⟩ := u
      · exact (E.eq _ _ _).trans (g.eq _ _ _).symm
      exact (E.mem _ _ _).trans (g.mem _ _ _).symm
    have e : Blank p := ⟨h,fun i j v => u ⟨_,_,v⟩⟩
    exact iff_of_false (E.blank _ e b) (g.blank _ e b)
  · intro p u a
    rw [E.neg,G.negation,u a]
  · intro p q u v a
    rw [E.imp,G.implies,u a,v a]
  intro j p u a
  rw [E.forall_names,G.every]
  exact forall_congr' fun x => u _

/-- The old quotient, the empty-set convention, the update of both
distinguished positions and all old assignments are derived here. -/
theorem Rules.translate (E : Rules R N D) (g : G.Atoms (D.names H))
    (allowed : ∀ q h, F1PA.ZF.Row mode 0 [q,h] → ∀ a, R.allowed q (tuple N a))
    (laws : ∀ q h, F1PA.ZF.Row mode 0 [q,h] → Laws K (R.block q)) :
    Translates K i g.diagram.interpretation (Digits.collapse g) mode := by
  intro q h u
  refine ⟨_,R.block q,laws q h u,?_⟩
  rintro s ⟨a,rfl⟩
  refine ⟨⟨tuple N a,allowed q h u a⟩,fun j => (N.atName _).property,?_⟩
  funext x y
  apply propext
  obtain ⟨b,rfl⟩ := N.onto x
  obtain ⟨c,rfl⟩ := N.onto y
  change R.eval q (K.y i)
    (put (put (tuple N a) (num 0) (N.atName b).val) (num 1) (N.atName c).val) ↔
    g.diagram.holds q (put (put (g.diagram.env a) (num 0)
       ((Digits.collapse g).toSet (N.atName b))) (num 1) ((Digits.collapse g).toSet (N.atName c)))
  rw [← tuple_write,← tuple_write,raw_rep g,raw_rep g,← g.diagram.env_write,
    ← g.diagram.env_write,g.diagram.truth]
  exact E.matchesSigns g _ _
end Cut
end
end F1PA.Labels
