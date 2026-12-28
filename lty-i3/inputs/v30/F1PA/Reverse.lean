import F1PA.Restriction
import F1PA.FromDiagram
/-! The reverse PA implication has no remaining hypotheses. -/
namespace F1PA
namespace Sets
theorem lemma24_verified : Lemma24 :=
  critical_of_tables (tables_from_sections (sections_from_traces
    (member_traces_of_algebras (algebras_of_lifts
      (lifts_of_interpolation (interpolation_of_ranks rank_rules))))))
end Sets

theorem seg_to_tot : Laver.Arith.PA ((RF .seg).imp Tot) :=
  Span.reflection Sets.lemma24_verified

theorem cone_to_tot : Laver.Arith.PA ((RF .cone).imp Tot) :=
  compose reflection_translation seg_to_tot

theorem of_construction (C : Reading.Construction .cone) : Target :=
  Laver.Arith.Proof.pair (Reading.positive C) seg_to_tot

theorem of_diagrams (C : Reading.Diagrams .cone) : Target :=
  of_construction (Reading.construction C)

end F1PA
