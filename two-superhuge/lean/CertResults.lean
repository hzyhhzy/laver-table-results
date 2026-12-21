import CertObstruction
import StandardTranslation
import CertShared
import CertGrowth
import CertSound
import Two.SmallResult

/-!
# Concrete short-proof barriers in ZFC plus a proper class of super-2-huge cardinals

Each statement has one particular arithmetical formula. No arithmetic
representability premise is required. The hypothesis in each theorem can
be confined to the corresponding finite-table event.
-/
set_option autoImplicit false
namespace Q5Bounds.Cert
open LaverWA0.RawEndpoint Q5 Q5.Lower

theorem explicit_word (h : ∃ d, word d ≠ 0) :
    Obstruction closedWord (fun d => word d ≠ 0) := by
  obtain ⟨c,w,_,low⟩ := entry_twohuge (wordIndex_spec h).1
  exact protectWord h (w.mono ((Nat.le_succ c).trans low.le) le_rfl)

theorem explicit_thirteen (h : ∃ d, 2^17 ≤ period d 13) :
    Obstruction thirteen (fun d => 2^17 ≤ period d 13) :=
  protectThirteen h (q13_17_short_witness h)

theorem explicit_first (h : ∃ d, 32 ≤ period d 1) :
    Obstruction first (fun d => 32 ≤ period d 1) := by
  let k := q13_exists_of_q5 h
  exact protectFirst h (WitnessBound.mono (q13_17_short_witness k) (q13_lt_q5 k h).le le_rfl)

/-- Unfolding cost gives the size of the translated sentence alone.
The last bound is the size of the actual derivation of that very sentence. -/
theorem first_length (h : ∃ d, 32 ≤ period d 1) (proof : Request ZFCsuperTwo first) :
    cost first < 2^64 ∧ 2^64 < Two.tower 10 1 ∧
    Two.tower 10 1 < Hierarchy.fastEpsilon 120 ∧
    Hierarchy.fastEpsilon 120 < proofSize proof :=
  ⟨first_cost,cost_room,((explicit_first h).fast proof).2⟩

universe u

/-- The very sentence whose proofs we count is true in the ordinary
membership universe, when the first-row threshold is defined. -/
theorem first_in_sets (h : ∃ d, 32 ≤ period d 1) :
    StandardReading.TrueInV.{u} first ∧ cost first < 2^64 ∧
    2^64 < Two.tower 10 1 ∧ Two.tower 10 1 < Hierarchy.fastEpsilon 120 ∧
    ∀ d : Request ZFCsuperTwo first, Hierarchy.fastEpsilon 120 < proofSize d :=
  ⟨StandardReading.first_iff.mpr h,first_cost,cost_room,tower_lt_fast,
    fun d => ((explicit_first h).fast d).2.2⟩

/-- Arbitrary re-use of prior lines is allowed. Even the references
to the earlier lines are free in this measure of proof length. -/
theorem shared_first (h : ∃ d, 32 ≤ period d 1)
    {k} (d : Shared.Proved ZFCsuperTwo first k) :
    Two.tower 10 1 < k ∧ Hierarchy.fastEpsilon 119 < k ∧ Hierarchy.fastEpsilon 120 < 2^k :=
  Shared.fast_length (explicit_first h) d

theorem shared_thirteen (h : ∃ d, 2^17 ≤ period d 13)
    {k} (d : Shared.Proved ZFCsuperTwo thirteen k) :
    Two.tower 10 1 < k ∧ Hierarchy.fastEpsilon 119 < k ∧ Hierarchy.fastEpsilon 120 < 2^k :=
  Shared.fast_length (explicit_thirteen h) d

theorem shared_word (h : ∃ d, word d ≠ 0)
    {k} (d : Shared.Proved ZFCsuperTwo closedWord k) :
    Two.tower 10 1 < k ∧ Hierarchy.fastEpsilon 119 < k ∧ Hierarchy.fastEpsilon 120 < 2^k :=
  Shared.fast_length (explicit_word h) d

/-- No q(5)-existence assumption occurs here. The only assumption is a
proper class of super-2-huge cardinals in the external membership universe. -/
theorem no_short_proofs (h : Targets.ManyFirst.{u}) :
    NoShort first ∧ NoShort thirteen ∧ NoShort closedWord :=
  ⟨sound_barrier h StandardReading.first_iff (fun h => explicit_first h),
   sound_barrier h StandardReading.thirteen_iff (fun h => explicit_thirteen h),
   sound_barrier h StandardReading.word_iff (fun h => explicit_word h)⟩

#print axioms no_short_proofs
#print axioms shared_first
#print axioms shared_thirteen
#print axioms shared_word
#print axioms first_in_sets
#print axioms explicit_first
#print axioms explicit_thirteen
#print axioms explicit_word
#print axioms first_length
end Q5Bounds.Cert