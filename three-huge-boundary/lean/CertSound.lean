import StandardSchemes
import StandardTranslation
import CertShared
import CertGrowth

/-!
# A formulation using only 3-huge in the metatheory

If the membership universe has a 3-huge cardinal, any alleged proof
of the specified sentence makes the corresponding table event true.
It is therefore enough to rule out short proofs under the event itself.
-/
set_option autoImplicit false
namespace Q5Bounds.Cert
open LaverWA0.RawEndpoint Q5 Q5.Lower StandardReading
universe u
variable {p : Matrix} {E : Nat → Prop}

theorem request_true (h : ThreeHuge.H3.{u}) (r : Request ZFCthreeHuge p) :
    TrueInV.{u} p := sound (models_iff.mpr h) r _

theorem request_event (h : ThreeHuge.H3.{u}) (meaning : TrueInV.{u} p ↔ ∃ d, E d)
    (r : Request ZFCthreeHuge p) : ∃ d, E d :=
  meaning.mp (request_true h r)

/-- One statement covering both ordinary trees and line sharing. -/
def NoShort (p : Matrix) : Prop :=
  (∀ r : Request ZFCthreeHuge p, Hierarchy.fastEpsilon 120 < proofSize r) ∧
  ∀ k, Shared.Proved ZFCthreeHuge p k →
    Two.tower 10 1 < k ∧ Hierarchy.fastEpsilon 119 < k ∧ Hierarchy.fastEpsilon 120 < 2^k

theorem sound_barrier (h : ThreeHuge.H3.{u}) (meaning : TrueInV.{u} p ↔ ∃ d, E d)
    (protect : (∃ d, E d) → Obstruction p E) : NoShort p := by
  constructor
  · intro r
    exact ((protect (request_event h meaning r)).fast r).2.2
  · intro k d
    obtain ⟨r,_⟩ := Shared.to_request d
    exact Shared.fast_length (protect (request_event h meaning r)) d

#print axioms request_true
#print axioms sound_barrier
end Q5Bounds.Cert
