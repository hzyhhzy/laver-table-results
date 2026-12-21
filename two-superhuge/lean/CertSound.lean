import SuperTwo
import StandardTranslation
import CertShared
import CertGrowth

/-!
# A formulation using a proper class of super-2-huge cardinals in the metatheory

If the membership universe has a proper class of super-2-huge cardinals, any alleged proof
of the specified sentence makes the corresponding table event true.
It is therefore enough to rule out short proofs under the event itself.
-/
set_option autoImplicit false
namespace Q5Bounds.Cert
open LaverWA0.RawEndpoint Q5 Q5.Lower StandardReading
universe u
variable {p : Matrix} {E : Nat → Prop}

theorem request_true (h : Targets.ManyFirst.{u}) (r : Request ZFCsuperTwo p) :
    TrueInV.{u} p := sound (super_models_iff.mpr h) r _

theorem request_event (h : Targets.ManyFirst.{u}) (meaning : TrueInV.{u} p ↔ ∃ d, E d)
    (r : Request ZFCsuperTwo p) : ∃ d, E d :=
  meaning.mp (request_true h r)

/-- One statement covering both ordinary trees and line sharing. -/
def NoShort (p : Matrix) : Prop :=
  (∀ r : Request ZFCsuperTwo p, Hierarchy.fastEpsilon 120 < proofSize r) ∧
  ∀ k, Shared.Proved ZFCsuperTwo p k →
    Two.tower 10 1 < k ∧ Hierarchy.fastEpsilon 119 < k ∧ Hierarchy.fastEpsilon 120 < 2^k

theorem sound_barrier (h : Targets.ManyFirst.{u}) (meaning : TrueInV.{u} p ↔ ∃ d, E d)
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