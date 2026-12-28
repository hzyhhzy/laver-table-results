import F1PA.RayPass
/-! Follow one internally coded trace all the way to the zero
counter. The offset, starting time and initial height are parameters
in the PA model and may all be nonstandard. -/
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


theorem next_counter (w : First i x (add y (num 2))) : next H i x = y := by
  rw [add_two] at w
  exact dec_iff.mpr (.inl ((value_spec H i x).unique (first_iff_valuation.mp w)))

def MeetsZero (t b u : M) :=
  ∀ i x, u = tag 4 [i,x] → ∀ j, i = add t j → limitAt H t b j = x →
    ∃ d, le j d ∧ limitAt H t b d = num 0

theorem meets_def (t b : M) : Definable (MeetsZero H t b) := by
  unfold Definable MeetsZero
  apply dp_all
  apply dp_all
  apply dp_imp (dp_eq (dt_var 2) (dt_tag2 4 (dt_var 1) (dt_var 0)))
  apply dp_all
  apply dp_imp (dp_eq (dt_var 2) (dt_add (dt_const t) (dt_var 0)))
  apply dp_imp ((Graph.limitAt H t b (var 0)).eq (var 1))
  apply dp_ex
  exact dp_and (dp_le (dt_var 1) (dt_var 0)) ((Graph.limitAt H t b (var 0)).eq (con _))

theorem trace_zero (s : Stops (add t j) (limitAt H t b j)) :
    ∃ d, le j d ∧ limitAt H t b d = num 0 := by
  suffices MeetsZero H t b (tag 4 [add t j,limitAt H t b j]) from
    this _ _ rfl _ rfl rfl
  apply trace_induction (meets_def H t b) _ s
  intro u rule i x p a c e
  subst u
  have out : checkStop (fun w => Prov step w ∧ MeetsZero H t b w) i x := by
    simpa [step,tag,Internal.pair_eq,num_inj,and_assoc] using rule
  rcases out with k|⟨_,z,q,y,skip,w,h,rfl,tail⟩
  · exact ⟨a,le_refl _,e.trans k⟩
  have f : First i x (add y (num 2)) := ⟨(skipped ..).mp skip.1,q,w.1,h⟩
  have v : limitAt H t b (S a) = y := by
    unfold limitAt
    rw [walk_succ,←c]
    unfold limitAt at e
    rw [e]
    exact next_counter H f
  obtain ⟨d,r,g⟩ := tail.2 _ _ rfl (S a) (by rw [c,add_succ]) v
  exact ⟨d,le_trans (le_of_lt (lt_succ_self _)) r,g⟩

theorem reaches_zero (t b : M) : ∃ d, limitAt H t b d = num 0 := by
  obtain ⟨d,_,u⟩ := trace_zero H (t:=t) (b:=b) (j:=num 0) (all_starts H _ _)
  exact ⟨_,u⟩
end
end F1PA.Machine.Ray
