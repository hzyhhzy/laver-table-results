import F1PA.RayStopFirst
/-! The retained stages of §5.1 are exactly an internally finite
initial segment. The bound is definable, and the clearance estimate
from RayPass gives a quantitative lower bound on that segment. -/
namespace F1PA.Machine.Ray
open LTF.A.Model hiding slot
open LTF.A.Model.Sequence
open F1PA.Internal (dt_tag2)
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 6800
variable {M : Type} [Ops M] [IsPA M]
variable {a b i j k h m n t u v r z x y d : M}
variable (H : sat (Internal.empty (M:=M)) Tot)


def cutoff (t b : M) := Classical.choose (first_discard H t b)

theorem cutoff_spec (t b : M) :
    Discard H t b (cutoff H t b) ∧ ∀ j, lt j (cutoff H t b) → Retain H t b j :=
  Classical.choose_spec (first_discard H t b)

theorem cutoff_min (q : Discard H t b d) : le (cutoff H t b) d :=
  le_of_not_lt fun p => not_lt_of_le q ((cutoff_spec H t b).2 d p)

theorem discarded_iff :
    le (limitAt H t b d) (critical H (add t d)) ↔ le (cutoff H t b) d :=
  ⟨cutoff_min H,tail_discard H (cutoff_spec H t b).1⟩

theorem retained_iff :
    lt (critical H (add t d)) (limitAt H t b d) ↔ lt d (cutoff H t b) := by
  refine ⟨?_,(cutoff_spec H t b).2 d⟩
  intro h
  exact Classical.byContradiction fun k =>
    not_lt_of_le ((discarded_iff H).mpr (le_of_not_lt k)) h

theorem cutoff_iff :
    cutoff H t b = d ↔ Discard H t b d ∧ ∀ j, lt j d → Retain H t b j := by
  constructor
  · rintro rfl
    exact cutoff_spec H _ _
  rintro ⟨q,u⟩
  apply le_antisymm (cutoff_min H q)
  exact le_of_not_lt fun p => not_lt_of_le (cutoff_spec H t b).1 (u _ p)

theorem cutoff_def (t b : M) : Definable (fun d => cutoff H t b = d) := by
  unfold Definable
  apply F1PA.Reading.dp_change
    (P:=fun e => Discard H t b (e 0) ∧ ∀ j, lt j (e 0) → Retain H t b j)
    _ (fun _ => (cutoff_iff H).symm)
  apply dp_and (app₁ (discard_def H t b) (dt_var 0))
  apply dp_all
  exact dp_imp (dp_lt (dt_var 0) (dt_var 1)) (app₁ (retain_def H t b) (dt_var 0))

theorem cutoff_large (p : le (critical H t) x) (q : lt (add x d) b) :
    lt d (cutoff H t b) := by
  obtain ⟨l,u⟩ := pass H p q (le_refl _)
  exact (retained_iff H).mp (lt_of_le_of_lt l u)

theorem cutoff_pos : lt (num 0) (cutoff H t b) ↔ lt (critical H t) b := by
  rw [← retained_iff,add_zero,limitAt,walk_zero]

end
end F1PA.Machine.Ray
