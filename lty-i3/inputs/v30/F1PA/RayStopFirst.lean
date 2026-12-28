import F1PA.RayStopTrace
/-! The first discarded displacement is given by the *first* weak
inequality of heights. Subsequent values need not be zero. -/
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


def Discard (t b d : M) := le (limitAt H t b d) (critical H (add t d))
def Retain (t b d : M) := lt (critical H (add t d)) (limitAt H t b d)

theorem discard_def (t b : M) : Definable (Discard H t b) :=
  (Graph.limitAt H t b (var 0)).le (Graph.critical H ((con t).add (var 0)))

theorem retain_def (t b : M) : Definable (Retain H t b) :=
  (Graph.critical H ((con t).add (var 0))).lt (Graph.limitAt H t b (var 0))

theorem reaches_bound (t b : M) :
    ∃ d, le (limitAt H t b d) (critical H (add t d)) := by
  obtain ⟨d,p⟩ := reaches_zero H t b
  exact ⟨d,by rw [p]; exact zero_le _⟩

theorem first_discard (t b : M) :
    ∃ d, Discard H t b d ∧ ∀ j, lt j d → Retain H t b j := by
  let P := fun i => Discard H t b i →
    ∃ d, Discard H t b d ∧ ∀ j, lt j d → Retain H t b j
  have defP : Definable P := by
    unfold Definable P
    apply dp_imp (app₁ (discard_def H t b) (dt_var 0))
    apply dp_ex
    apply dp_and (app₁ (discard_def H t b) (dt_var 0))
    apply dp_all
    exact dp_imp (dp_lt (dt_var 0) (dt_var 1)) (app₁ (retain_def H t b) (dt_var 0))
  obtain ⟨d,h⟩ := reaches_bound H t b
  suffices P d from this h
  apply strong_induction_on d defP
  intro i ih q
  by_cases k : ∃ j, lt j i ∧ Discard H t b j
  · obtain ⟨j,l,r⟩ := k
    exact ih j l r
  exact ⟨i,q,fun j l => Classical.byContradiction
    (fun r => k ⟨j,l,le_of_not_lt r⟩)⟩

theorem tail_discard (h : Discard H t b i) (u : le i j) : Discard H t b j := by
  obtain ⟨k,rfl⟩ := add_repr u
  let P := fun k => Discard H t b (add i k)
  have defP : Definable P := by
    unfold P Definable
    exact app₁ (R:=Discard H t b) (discard_def H t b) (dt_add (dt_const i) (dt_var 0))
  apply induction_on k defP
  · unfold P; rwa [add_zero]
  intro n ih
  unfold P Discard limitAt at ih ⊢
  rw [add_succ,walk_succ,add_succ,←value_crit]
  apply le_trans _ (value_order H _ ih)
  unfold next
  generalize value H _ _ = a
  rcases (dec_iff (a:=a)).mp rfl with e|⟨e,f⟩
  · exact le_of_lt (show lt (dec a) a from lt_of_lt_of_le (lt_succ_self _) (.inr e.symm))
  rw [f,e]
  exact le_refl _

end
end F1PA.Machine.Ray
