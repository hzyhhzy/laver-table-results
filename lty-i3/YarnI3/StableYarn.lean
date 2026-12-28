import YarnI3.PeriodIdentity
import YarnI3.Comparison

/-! Characterize the transition tower by its eventual finite-table equations alone. Verify the same tower using the original v30 action on application terms. -/
namespace YarnI3.Dyadic
open F1PA F1PA.Machine F1PA.Machine.Ray
open scoped LTF.HUGE.Finite
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 7600
variable {d a b z i x y : Nat}

/-- The direct system in order one: the ith transition is eventual action by
the right power R_i of 1, starting with R_0 = 1. -/
def StableRows (T : Tower) : Prop :=
  ∀ i b, ∃ n, ∀ z, n ≤ z → Laver.act z (Laver.R z 1 i) b = T.row i b

theorem same_rows {T U : Tower} (e : ∀ i b, T.row i b = U.row i b) : T = U := by
  cases T
  cases U
  have g := funext (fun i => funext (e i))
  dsimp at g
  cases g
  rfl

theorem stable_rows (H : Periods) : StableRows (yarn H) :=
  fun i b => ⟨row H i b + 1,fun _ p => stable_action H p⟩

theorem StableRows.unique {T U : Tower} (p : StableRows T) (q : StableRows U) : T = U := by
  apply same_rows
  intro i b
  obtain ⟨m,h⟩ := p i b
  obtain ⟨n,g⟩ := q i b
  exact (h (max m n) (Nat.le_max_left ..)).symm.trans (g _ (Nat.le_max_right ..))

theorem StableRows.periods {T : Tower} (p : StableRows T) : Periods := by
  rw [periods_iff_LT,Laver.LT_iff_nonzero]
  intro b
  obtain ⟨n,h⟩ := p 0 b
  let z := n + T.row 0 b + 1
  have t := h z (by unfold z; omega)
  rw [Laver.R,Laver.act,Laver.table_mod_left] at t
  refine ⟨z,by unfold z; omega,?_⟩
  apply (Laver.v_ne (Laver.table_lt _ _ _)).mp
  rw [t]
  unfold z
  omega

theorem LT_iff_stable : Laver.LT ↔ ∃ T, StableRows T :=
  ⟨fun p => ⟨_,stable_rows (periods_iff_LT.mpr p)⟩,
    fun ⟨_,p⟩ => periods_iff_LT.mp p.periods⟩

open F1.Finite.Family (Unbounded natural action action_value first_value)

def fromTerms (U : Unbounded) : Tower :=
  ⟨fun i b => action U (F1.right i) b,fun i => F1.Finite.Family.strict U (F1.right i)⟩

theorem terms_eq (U : Unbounded) (H : Periods) : fromTerms U = yarn H := by
  apply same_rows
  intro i b
  exact Nat.succ.inj (F1.first_unique (first_value U i b)
    ((concrete_first ..).mp (first_hit H i b)))

theorem natural_eq (U : Unbounded) (H : Periods) (i b : Nat) :
    (natural U).K i b = row H i b :=
  (action_value U i b).trans (congrArg (fun t : Tower => t.row i b) (terms_eq U H))

theorem terms_stable (U : Unbounded) : StableRows (fromTerms U) := by
  rw [terms_eq U (unbounded_iff.mpr U)]
  exact stable_rows _

def sequenceOrdinal (T : Tower) (wf : WellFounded T.lt) := WO.typeOf (T.order wf)

theorem stable_eq {T : Tower} (p : StableRows T) (wf : WellFounded T.lt)
    (H : Periods) (w : WellFounded (yarn H).lt) : sequenceOrdinal T wf = LTY H w := by
  have e := p.unique (stable_rows H)
  subst T
  rfl

end
end YarnI3.Dyadic
