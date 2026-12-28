import YarnI3
import Lean

open Lean Elab Command
open YarnI3
#print YarnI3.Target
#print YarnI3.Sound
#print YarnI3.Presentation.Proves
#print YarnI3.Presentation.targetCode
#print YarnI3.I3
#print YarnI3.UniformExclusion
#print YarnI3.ExclusionAt
#check YarnI3.strict_iff_anchor
#check YarnI3.LTY_gt_PTO_of_exclusion
#check YarnI3.target_of_exclusion
#print axioms YarnI3.target_of_exclusion
#print axioms YarnI3.Dyadic.Trial.certificates
#print axioms YarnI3.PR.Checks.correct
#print axioms YarnI3.Presentation.proof_sound
#print axioms YarnI3.Dyadic.total_of_wf
#print YarnI3.Universal.Supply
#print YarnI3.Universal.Reader
#check YarnI3.Universal.plenty
#check YarnI3.Universal.impossible
#check YarnI3.Universal.target_of_no_supply
#print axioms YarnI3.Universal.plenty
#print axioms YarnI3.Universal.impossible
#print axioms YarnI3.Universal.need_ok
#print axioms YarnI3.Universal.target_of_no_supply
#print axioms YarnI3.Inner.no_oracle

#print YarnI3.Universal.Rich
#print YarnI3.Arithmetic.Work
#check YarnI3.Arithmetic.counter
#check YarnI3.Arithmetic.target
#print axioms YarnI3.Arithmetic.target
#check YarnI3.Label.Clause.close
#check YarnI3.Label.Seed.record_ok
#check YarnI3.Label.Seed.enter
#print axioms YarnI3.Label.Seed.record_ok
#print axioms YarnI3.Label.Seed.enter
#check YarnI3.Label.Seed.full_after
#check YarnI3.Label.Seed.compare
#print axioms YarnI3.Label.Seed.full_after
#print axioms YarnI3.Label.Seed.compare
#check YarnI3.Label.Prepared.actual
#check YarnI3.Label.Prepared.available
#print axioms YarnI3.Label.Prepared.available
#print axioms YarnI3.Label.Fields.make
#check YarnI3.Coordinated.create
#check YarnI3.Coordinated.pair_exists
#check YarnI3.Coordinated.comprehension
#print axioms YarnI3.Coordinated.create
#print axioms YarnI3.Coordinated.paired.test
#print axioms YarnI3.Coordinated.comprehension
#print axioms YarnI3.Arithmetic.stream_good
#print axioms YarnI3.Arithmetic.Env.transfer
#print axioms YarnI3.Arithmetic.induction
#print axioms YarnI3.Arithmetic.tape
#print axioms YarnI3.Arithmetic.Work.impossible
#print axioms YarnI3.Rapid.obtain
#print axioms YarnI3.larger_than_PTO

#check YarnI3.SortOf.Ambient.binary
#print axioms YarnI3.SortOf.Ambient.binary
#check YarnI3.SortOf.Pilot.rich
#print axioms YarnI3.SortOf.Pilot.rich
#check YarnI3.SortOf.Pilot.inclusion
#print axioms YarnI3.SortOf.Pilot.inclusion

#check YarnI3.RowModel.zf
#print axioms YarnI3.RowModel.zf
#check YarnI3.Cell.first_run
#print axioms YarnI3.Cell.first_run
#check YarnI3.Concrete.tower
#print axioms YarnI3.Concrete.tower
#check YarnI3.Concrete.pure_model
#print axioms YarnI3.Concrete.pure_model

#check YarnI3.ArrayRows.interior
#print axioms YarnI3.ArrayRows.interior
#check YarnI3.ArrayRows.boundary
#print axioms YarnI3.ArrayRows.boundary
#check YarnI3.ArrayRows.Room.exit_low
#print axioms YarnI3.ArrayRows.Room.exit_low
#check YarnI3.ArrayRows.Plot.exist
#print axioms YarnI3.ArrayRows.Plot.exist
#check YarnI3.ArrayRows.Model.pilot
#print axioms YarnI3.ArrayRows.Model.pilot
#check YarnI3.ArrayRows.Model.graph_table
#print axioms YarnI3.ArrayRows.Model.graph_table
#check YarnI3.ArrayRows.Model.Raises.chart
#print axioms YarnI3.ArrayRows.Model.Raises.chart

#check YarnI3.RowModel.elementary
#print axioms YarnI3.RowModel.elementary
#check YarnI3.RowModel.pullback
#print axioms YarnI3.RowModel.pullback
#check YarnI3.SortOf.Ambient.transported
#print axioms YarnI3.SortOf.Ambient.transported
#check YarnI3.SortOf.Pilot.up_slice
#print axioms YarnI3.SortOf.Pilot.up_slice
#check YarnI3.ArrayRows.Model.inner_row
#print axioms YarnI3.ArrayRows.Model.inner_row
#check YarnI3.ArrayRows.Model.back_row
#print axioms YarnI3.ArrayRows.Model.back_row
#check YarnI3.ArrayRows.Model.Raises.square
#print axioms YarnI3.ArrayRows.Model.Raises.square
#check YarnI3.ArrayRows.Model.stable
#print axioms YarnI3.ArrayRows.Model.stable
#check YarnI3.ArrayRows.Model.cascade
#print axioms YarnI3.ArrayRows.Model.cascade
#check YarnI3.ArrayRows.Model.J_elem
#print axioms YarnI3.ArrayRows.Model.J_elem
#check YarnI3.ArrayRows.Model.J_whole
#print axioms YarnI3.ArrayRows.Model.J_whole
#check YarnI3.ArrayRows.Model.J_low
#print axioms YarnI3.ArrayRows.Model.J_low
#check YarnI3.ArrayRows.Model.J_last
#print axioms YarnI3.ArrayRows.Model.J_last
#check YarnI3.ArrayRows.Model.J_still
#print axioms YarnI3.ArrayRows.Model.J_still
#check YarnI3.ArrayRows.Model.bar_inj
#print axioms YarnI3.ArrayRows.Model.bar_inj
#check YarnI3.ArrayRows.Model.omega_exact
#print axioms YarnI3.ArrayRows.Model.omega_exact
#check YarnI3.ArrayRows.Model.toNat_lt
#print axioms YarnI3.ArrayRows.Model.toNat_lt

#check YarnI3.SortOf.Pilot.collect_old
#print axioms YarnI3.SortOf.Pilot.collect_old
#check YarnI3.Inner.of_codes
#print axioms YarnI3.Inner.of_codes
#check YarnI3.Universal.ArithIso.good
#print axioms YarnI3.Universal.ArithIso.good
#check YarnI3.ArrayRows.Model.copy
#print axioms YarnI3.ArrayRows.Model.copy
#check YarnI3.ArrayRows.Model.records
#print axioms YarnI3.ArrayRows.Model.records
#check YarnI3.ArrayRows.Model.actual_map
#print axioms YarnI3.ArrayRows.Model.actual_map
#check YarnI3.ArrayRows.Model.valid_records
#print axioms YarnI3.ArrayRows.Model.valid_records
#check YarnI3.ArrayRows.Model.obstruction
#print axioms YarnI3.ArrayRows.Model.obstruction
#check YarnI3.ArrayRows.Model.target_of_extensions
#print axioms YarnI3.ArrayRows.Model.target_of_extensions
#check YarnI3.ArrayRows.Model.strict_of_extensions
#print axioms YarnI3.ArrayRows.Model.strict_of_extensions

#check YarnI3.ArrayRows.Model.whole_frame
#print axioms YarnI3.ArrayRows.Model.whole_frame
#check YarnI3.ArrayRows.Model.low_frame
#print axioms YarnI3.ArrayRows.Model.low_frame
#check YarnI3.ArrayRows.Model.critical_order
#print axioms YarnI3.ArrayRows.Model.critical_order
#check YarnI3.ArrayRows.Model.critical_move
#print axioms YarnI3.ArrayRows.Model.critical_move
#check YarnI3.ArrayRows.Model.critical_exit
#print axioms YarnI3.ArrayRows.Model.critical_exit
#check YarnI3.ArrayRows.Model.Graph.elementary
#print axioms YarnI3.ArrayRows.Model.Graph.elementary
#check YarnI3.ArrayRows.Model.directory_exists
#print axioms YarnI3.ArrayRows.Model.directory_exists
#check YarnI3.ArrayRows.Model.full_of_display
#print axioms YarnI3.ArrayRows.Model.full_of_display
#check YarnI3.ArrayRows.Model.Full.elementary
#print axioms YarnI3.ArrayRows.Model.Full.elementary
#check YarnI3.ArrayRows.Model.Full.transported
#print axioms YarnI3.ArrayRows.Model.Full.transported
#check YarnI3.ArrayRows.Model.graph_application
#print axioms YarnI3.ArrayRows.Model.graph_application
#check YarnI3.ArrayRows.Model.graph_on_subset
#print axioms YarnI3.ArrayRows.Model.graph_on_subset
#check YarnI3.ArrayRows.Model.graph_family
#print axioms YarnI3.ArrayRows.Model.graph_family

#check YarnI3.Interval.regroup
#print axioms YarnI3.Interval.regroup
#check YarnI3.Interval.collect_critical
#print axioms YarnI3.Interval.collect_critical
#check YarnI3.Interval.Scheme.geometry
#print axioms YarnI3.Interval.Scheme.geometry
#check YarnI3.Interval.Scheme.has_seg
#print axioms YarnI3.Interval.Scheme.has_seg
#check YarnI3.ArrayRows.Model.numbers
#print axioms YarnI3.ArrayRows.Model.numbers
#check YarnI3.ArrayRows.Model.fifth_read
#print axioms YarnI3.ArrayRows.Model.fifth_read
#check YarnI3.ArrayRows.Model.e5_exit
#print axioms YarnI3.ArrayRows.Model.e5_exit
#check YarnI3.ArrayRows.Model.rows_square
#print axioms YarnI3.ArrayRows.Model.rows_square
#check YarnI3.ArrayRows.Model.rows_application
#print axioms YarnI3.ArrayRows.Model.rows_application
#check YarnI3.ArrayRows.Model.scheme
#print axioms YarnI3.ArrayRows.Model.scheme
#check YarnI3.ArrayRows.Model.width_one
#print axioms YarnI3.ArrayRows.Model.width_one
#check YarnI3.ArrayRows.Model.rank_embedding
#print axioms YarnI3.ArrayRows.Model.rank_embedding
#check YarnI3.ArrayRows.Model.segment_bad
#print axioms YarnI3.ArrayRows.Model.segment_bad
#check YarnI3.ArrayRows.Model.countermodel
#print axioms YarnI3.ArrayRows.Model.countermodel
#check YarnI3.ArrayRows.Model.exclude_of_extensions
#print axioms YarnI3.ArrayRows.Model.exclude_of_extensions
#check YarnI3.ArrayRows.Model.strict_of_segment
#print axioms YarnI3.ArrayRows.Model.strict_of_segment
#check YarnI3.ArrayRows.Model.target_of_segment
#print axioms YarnI3.ArrayRows.Model.target_of_segment

#check YarnI3.Universal.model_of_not_rich
#print axioms YarnI3.Universal.model_of_not_rich
#check YarnI3.Universal.sound_of_not_rich
#print axioms YarnI3.Universal.sound_of_not_rich
#check YarnI3.Universal.target_of_not_rich
#print axioms YarnI3.Universal.target_of_not_rich
#check YarnI3.FiniteLift.witness
#print axioms YarnI3.FiniteLift.witness
#check YarnI3.FiniteLift.Witness.no_family
#print axioms YarnI3.FiniteLift.Witness.no_family

#check YarnI3.Numeric.solution
#print axioms YarnI3.Numeric.solution
#check YarnI3.Numeric.Solution.model
#print axioms YarnI3.Numeric.Solution.model
#check YarnI3.Numeric.Solution.induction
#print axioms YarnI3.Numeric.Solution.induction
#check YarnI3.Numeric.Solution.data
#print axioms YarnI3.Numeric.Solution.data
#check YarnI3.Numeric.rank_pure
#print axioms YarnI3.Numeric.rank_pure
#check YarnI3.Numeric.rank_no_i3
#print axioms YarnI3.Numeric.rank_no_i3
#check YarnI3.Numeric.closed_of_map
#print axioms YarnI3.Numeric.closed_of_map
#check YarnI3.FiniteLift.Witness.omega_mem
#print axioms YarnI3.FiniteLift.Witness.omega_mem
#check YarnI3.FiniteLift.Witness.closed
#print axioms YarnI3.FiniteLift.Witness.closed
#check YarnI3.FiniteLift.Witness.pure
#print axioms YarnI3.FiniteLift.Witness.pure
#check YarnI3.FiniteLift.Witness.no_i3
#print axioms YarnI3.FiniteLift.Witness.no_i3

#check YarnI3.DescentModel.small
#print axioms YarnI3.DescentModel.small
#check YarnI3.DescentModel.target
#print axioms YarnI3.DescentModel.target
#check YarnI3.FiniteLift.Witness.carry
#print axioms YarnI3.FiniteLift.Witness.carry
#check YarnI3.FiniteLift.Witness.groundMap
#print axioms YarnI3.FiniteLift.Witness.groundMap
#check YarnI3.FiniteLift.Witness.ground_pure
#print axioms YarnI3.FiniteLift.Witness.ground_pure

#check YarnI3.FiniteLift.Witness.act_stage
#print axioms YarnI3.FiniteLift.Witness.act_stage
#check YarnI3.FiniteLift.Witness.act_height
#print axioms YarnI3.FiniteLift.Witness.act_height
#check YarnI3.FiniteLift.Witness.graph_ground
#print axioms YarnI3.FiniteLift.Witness.graph_ground

#check YarnI3.FiniteLift.Witness.ground_regular
#print axioms YarnI3.FiniteLift.Witness.ground_regular

#check YarnI3.Upper.first_all
#print axioms YarnI3.Upper.first_all
#check YarnI3.Upper.no_continuing
#print axioms YarnI3.Upper.no_continuing
#check YarnI3.SegmentTheory.prove
#print axioms YarnI3.SegmentTheory.prove
#check YarnI3.Bounded.natural_test
#print axioms YarnI3.Bounded.natural_test
#check YarnI3.Bounded.world_test
#print axioms YarnI3.Bounded.world_test
#check YarnI3.Bounded.search_proved
#print axioms YarnI3.Bounded.search_proved
#check YarnI3.Bounded.periods
#print axioms YarnI3.Bounded.periods
#check YarnI3.Bounded.KB.linear
#print axioms YarnI3.Bounded.KB.linear
#check YarnI3.Bounded.KB.word_proved
#print axioms YarnI3.Bounded.KB.word_proved
#check YarnI3.Bounded.KB.no_run_from
#print axioms YarnI3.Bounded.KB.no_run_from
#check YarnI3.Bounded.KB.from_jumps
#print axioms YarnI3.Bounded.KB.from_jumps
#check YarnI3.Bounded.KB.wf
#print axioms YarnI3.Bounded.KB.wf
#check YarnI3.Bounded.KB.existence
#print axioms YarnI3.Bounded.KB.existence

#check YarnI3.Plain.proved_iff
#print axioms YarnI3.Plain.proved_iff
#check YarnI3.Plain.segment_proof
#print axioms YarnI3.Plain.segment_proof
#check YarnI3.Plain.i3_iff
#print axioms YarnI3.Plain.i3_iff
#check YarnI3.Plain.from_checker
#print axioms YarnI3.Plain.from_checker
#check YarnI3.Plain.reliable
#print axioms YarnI3.Plain.reliable
#check YarnI3.Plain.strict
#print axioms YarnI3.Plain.strict

#check YarnI3.Traces.Chart.grow
#print axioms YarnI3.Traces.Chart.grow
#check YarnI3.Traces.Chart.transported
#print axioms YarnI3.Traces.Chart.transported
#check YarnI3.Traces.Thread.no_continuing
#print axioms YarnI3.Traces.Thread.no_continuing
#check YarnI3.Traces.cuts
#print axioms YarnI3.Traces.cuts
#check YarnI3.Traces.surface
#print axioms YarnI3.Traces.surface
#check YarnI3.Traces.interpret
#print axioms YarnI3.Traces.interpret
#check YarnI3.Traces.view_AxiomAt
#print axioms YarnI3.Traces.view_AxiomAt
#check YarnI3.Traces.entails
#print axioms YarnI3.Traces.entails
#check YarnI3.Traces.words_proved
#print axioms YarnI3.Traces.words_proved
#check YarnI3.Traces.search_proved
#print axioms YarnI3.Traces.search_proved
#check YarnI3.Traces.existence
#print axioms YarnI3.Traces.existence

#check YarnI3.Bounded.KB.finite_record
#print axioms YarnI3.Bounded.KB.finite_record
#check YarnI3.Bounded.KB.Ends.extend
#print axioms YarnI3.Bounded.KB.Ends.extend
#check YarnI3.Bounded.KB.Ready.lower
#print axioms YarnI3.Bounded.KB.Ready.lower
#check YarnI3.Bounded.KB.Ready.fits
#print axioms YarnI3.Bounded.KB.Ready.fits
#check YarnI3.Bounded.KB.below_words
#print axioms YarnI3.Bounded.KB.below_words
#check YarnI3.Bounded.KB.below_trace
#print axioms YarnI3.Bounded.KB.below_trace
#check YarnI3.Bounded.KB.below_segment
#print axioms YarnI3.Bounded.KB.below_segment
#check YarnI3.Bounded.KB.words_external
#print axioms YarnI3.Bounded.KB.words_external
#check YarnI3.Bounded.KB.tests_iff
#print axioms YarnI3.Bounded.KB.tests_iff

#check YarnI3.Fixed.descending
#print axioms YarnI3.Fixed.descending
#check YarnI3.Fixed.reliable
#print axioms YarnI3.Fixed.reliable
#check YarnI3.Fixed.bound
#print axioms YarnI3.Fixed.bound

#check YarnI3.ArrayRows.Model.w_compose
#print axioms YarnI3.ArrayRows.Model.w_compose
#check YarnI3.ArrayRows.Model.power_diagonal
#print axioms YarnI3.ArrayRows.Model.power_diagonal
#check YarnI3.ArrayRows.Model.generators_allowed
#print axioms YarnI3.ArrayRows.Model.generators_allowed
#check YarnI3.ArrayRows.Model.realizes_trace
#print axioms YarnI3.ArrayRows.Model.realizes_trace
#check YarnI3.Traces.reliable_of_wf
#print axioms YarnI3.Traces.reliable_of_wf
#check YarnI3.Traces.reliable_iff
#print axioms YarnI3.Traces.reliable_iff
#check YarnI3.Traces.reliable_iff_tests
#print axioms YarnI3.Traces.reliable_iff_tests
#check YarnI3.Traces.LTY_eq_PTO₁
#print axioms YarnI3.Traces.LTY_eq_PTO₁
#check YarnI3.Traces.strict_for_proof
#print axioms YarnI3.Traces.strict_for_proof

#check YarnI3.ArrayRows.Model.many_segments
#print axioms YarnI3.ArrayRows.Model.many_segments
#check YarnI3.SegmentTheory.reliable_iff
#print axioms YarnI3.SegmentTheory.reliable_iff
#check YarnI3.SegmentTheory.LTY_eq_PTOseg
#print axioms YarnI3.SegmentTheory.LTY_eq_PTOseg
#check YarnI3.SegmentTheory.equals_trace
#print axioms YarnI3.SegmentTheory.equals_trace

#check YarnI3.Hilbert.accepted
#print axioms YarnI3.Hilbert.accepted
#check YarnI3.Hilbert.checker_iff
#print axioms YarnI3.Hilbert.checker_iff
#check YarnI3.Hilbert.complete
#print axioms YarnI3.Hilbert.complete
#check YarnI3.Hilbert.consequence_iff
#print axioms YarnI3.Hilbert.consequence_iff
#check YarnI3.Hilbert.sound_iff
#print axioms YarnI3.Hilbert.sound_iff
#check YarnI3.Hilbert.PTO_eq_logical
#print axioms YarnI3.Hilbert.PTO_eq_logical

#check YarnI3.Normal.cofinal_iff
#print axioms YarnI3.Normal.cofinal_iff
#check YarnI3.Normal.nontrivial_iff
#print axioms YarnI3.Normal.nontrivial_iff
#check YarnI3.Normal.Convention.same
#print axioms YarnI3.Normal.Convention.same
#check YarnI3.Normal.Convention.equal_PTO
#print axioms YarnI3.Normal.Convention.equal_PTO
#check YarnI3.Dyadic.table_eq
#print axioms YarnI3.Dyadic.table_eq
#check YarnI3.Dyadic.table_mod
#print axioms YarnI3.Dyadic.table_mod
#check YarnI3.Dyadic.concrete_first
#print axioms YarnI3.Dyadic.concrete_first
#check YarnI3.Dyadic.periods_iff_LT
#print axioms YarnI3.Dyadic.periods_iff_LT
#check YarnI3.Dyadic.exact_first
#print axioms YarnI3.Dyadic.exact_first
#check YarnI3.Dyadic.LT_iff_stable
#print axioms YarnI3.Dyadic.LT_iff_stable
#check YarnI3.Dyadic.natural_eq
#print axioms YarnI3.Dyadic.natural_eq
#check YarnI3.Dyadic.terms_eq
#print axioms YarnI3.Dyadic.terms_eq
#check YarnI3.Dyadic.stable_eq
#print axioms YarnI3.Dyadic.stable_eq

#check YarnI3.Absoluteness.well_iff
#print axioms YarnI3.Absoluteness.well_iff
#check YarnI3.Absoluteness.internal_ranking
#print axioms YarnI3.Absoluteness.internal_ranking
#check YarnI3.Absoluteness.sound
#print axioms YarnI3.Absoluteness.sound
#check YarnI3.Absoluteness.of_models
#print axioms YarnI3.Absoluteness.of_models
#check YarnI3.Absoluteness.of_segment_models
#print axioms YarnI3.Absoluteness.of_segment_models
#check YarnI3.Absoluteness.of_model
#print axioms YarnI3.Absoluteness.of_model
#check YarnI3.Absoluteness.of_segment_model
#print axioms YarnI3.Absoluteness.of_segment_model
#check YarnI3.Absoluteness.i3_sound
#print axioms YarnI3.Absoluteness.i3_sound
#check YarnI3.Scheme.eval_compile
#print axioms YarnI3.Scheme.eval_compile
#check YarnI3.PR.compile_expand
#print axioms YarnI3.PR.compile_expand
#check YarnI3.Presentation.compile_expand
#print axioms YarnI3.Presentation.compile_expand
#check YarnI3.Normal.Convention.proof_iff_descent
#print axioms YarnI3.Normal.Convention.proof_iff_descent
#check YarnI3.Ordinary.proof_iff
#print axioms YarnI3.Ordinary.proof_iff
#check YarnI3.Ordinary.ordinal_eq
#print axioms YarnI3.Ordinary.ordinal_eq
#check YarnI3.Traces.axiom_down
#print axioms YarnI3.Traces.axiom_down
#check YarnI3.Traces.holds_down
#print axioms YarnI3.Traces.holds_down
#check YarnI3.Traces.one_width
#print axioms YarnI3.Traces.one_width
#check YarnI3.Traces.reliable_by_width
#print axioms YarnI3.Traces.reliable_by_width
#check YarnI3.Traces.fragment_mono
#print axioms YarnI3.Traces.fragment_mono
#check YarnI3.Traces.union_ordinal
#print axioms YarnI3.Traces.union_ordinal

#check YarnI3.ArrayRows.Model.bottom_elem
#print axioms YarnI3.ArrayRows.Model.bottom_elem
#check YarnI3.ArrayRows.Model.bottom_closed
#print axioms YarnI3.ArrayRows.Model.bottom_closed

#check YarnI3.SemanticMap.reflect_elementary
#print axioms YarnI3.SemanticMap.reflect_elementary
#check YarnI3.Sentence.no_stream
#print axioms YarnI3.Sentence.no_stream
#check YarnI3.Sentence.common
#print axioms YarnI3.Sentence.common
#check YarnI3.Sentence.strict
#print axioms YarnI3.Sentence.strict
#check YarnI3.Traces.uniform_cut
#print axioms YarnI3.Traces.uniform_cut
#check YarnI3.Traces.strict_width
#print axioms YarnI3.Traces.strict_width
#check YarnI3.Traces.later_width
#print axioms YarnI3.Traces.later_width
#check YarnI3.SegmentTheory.seg_down
#print axioms YarnI3.SegmentTheory.seg_down
#check YarnI3.SegmentTheory.one_width
#print axioms YarnI3.SegmentTheory.one_width
#check YarnI3.SegmentTheory.union_ordinal
#print axioms YarnI3.SegmentTheory.union_ordinal
#check YarnI3.SegmentTheory.strict_width
#print axioms YarnI3.SegmentTheory.strict_width
#check YarnI3.SegmentTheory.later_width
#print axioms YarnI3.SegmentTheory.later_width
#check YarnI3.Bounded.KB.sup_words
#print axioms YarnI3.Bounded.KB.sup_words
#check YarnI3.Bounded.KB.cofinal
#print axioms YarnI3.Bounded.KB.cofinal

#check YarnI3.Traces.floor_internal
#print axioms YarnI3.Traces.floor_internal
#check YarnI3.Traces.founded
#print axioms YarnI3.Traces.founded
#check YarnI3.Sentence.code_iff
#print axioms YarnI3.Sentence.code_iff
#check YarnI3.Traces.fixed_iff
#print axioms YarnI3.Traces.fixed_iff
#check YarnI3.SegmentTheory.fixed_iff
#print axioms YarnI3.SegmentTheory.fixed_iff
#check YarnI3.Traces.proves_whole
#print axioms YarnI3.Traces.proves_whole
#check YarnI3.SegmentTheory.proves_whole
#print axioms YarnI3.SegmentTheory.proves_whole
#check YarnI3.Bounded.KB.Series.test_linear
#print axioms YarnI3.Bounded.KB.Series.test_linear
#check YarnI3.Bounded.KB.Series.test_iff_trace
#print axioms YarnI3.Bounded.KB.Series.test_iff_trace
#check YarnI3.Bounded.KB.Series.test_iff_exists
#print axioms YarnI3.Bounded.KB.Series.test_iff_exists
#check YarnI3.Bounded.KB.Series.trace_proof
#print axioms YarnI3.Bounded.KB.Series.trace_proof
#check YarnI3.Bounded.KB.Series.segment_proof
#print axioms YarnI3.Bounded.KB.Series.segment_proof
#check YarnI3.Bounded.KB.Series.trace_not_proved
#print axioms YarnI3.Bounded.KB.Series.trace_not_proved
#check YarnI3.Bounded.KB.Series.segment_not_proved
#print axioms YarnI3.Bounded.KB.Series.segment_not_proved
#check YarnI3.Bounded.KB.Series.stronger_trace
#print axioms YarnI3.Bounded.KB.Series.stronger_trace
#check YarnI3.Bounded.KB.Series.stronger_segment
#print axioms YarnI3.Bounded.KB.Series.stronger_segment

set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let mut count : Nat := 0
  let mut decls : Nat := 0
  let mut mods : Array Name := #[]
  let mut used : Array Name := #[]
  for (nm, info) in env.constants.toList do
    let some idx := env.getModuleIdxFor? nm | continue
    let modName := env.header.moduleNames[idx.toNat]!
    unless (`YarnI3).isPrefixOf modName do continue
    if !mods.contains modName then mods := mods.push modName
    decls := decls + 1
    if info.isTheorem then count := count + 1
    let ax ← collectAxioms nm
    for d in ax do
      unless #[`propext, `Classical.choice, `Quot.sound].contains d do
        throwError "Unexpected axiom {d} in {nm}"
      unless used.contains d do used := used.push d
  if count < 100 then throwError "Incomplete project import graph"
  logInfo m!"Checked {decls} declarations, including {count} theorems, in {mods.size} modules. Axioms {used}"
  logInfo m!"Audited modules {mods}"
