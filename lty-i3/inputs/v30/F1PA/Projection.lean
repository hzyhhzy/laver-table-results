import F1PA.Cycle

/-! Projection to a half-size table is proved along the actual
nonstandard record. Only the smaller last-column law is required. -/
namespace F1PA.Machine
open LTF.A.Model hiding slot
open LTF.A.Model.Sequence
open F1PA.Internal (dt_tag2 dt_tag4)
open F1PA.Reading (dt_tag3)
noncomputable section
set_option maxHeartbeats 1300000
variable {M : Type} [Ops M] {d i b a c y t z j u v w f q l : M} {n : Nat}
variable {m n' r s p o k : M}

def Proj (d a b c : M) := ∀ u v, Red d a u → Red d b v → ∃ w, Red d c w ∧ Look d u v w
def ProjectRow (d x : M) :=
  ∀ a b c, x = tag 0 [add d d,a,b,c] → Proj d a b c

theorem proj_def (d : M) : Definable (ProjectRow d) := by
  unfold Definable ProjectRow Proj
  apply dp_all; apply dp_all; apply dp_all; apply dp_imp
  · exact dp_eq (dt_var 3) (dt_tag4 0 (dt_const _) (dt_var 2) (dt_var 1) (dt_var 0))
  apply dp_all; apply dp_all
  apply dp_imp (dp_red _ (dt_var 4) (dt_var 1))
  apply dp_imp (dp_red _ (dt_var 3) (dt_var 0))
  apply dp_ex
  exact dp_and (dp_red _ (dt_var 3) (dt_var 0))
    (app₁ prov_def (dt_tag4 0 (dt_const _) (dt_var 2) (dt_var 1) (dt_var 0)))

variable [IsPA M]
theorem projection (pd : lt (num 0) d) (L : Last d) (q : Look (add d d) a b c) :
    Proj d a b c := by
  suffices ProjectRow d (tag 0 [add d d,a,b,c]) from this _ _ _ rfl
  apply trace_induction (proj_def d) _ q
  intro x recd a b c e u v au bv
  subst x
  have h : checkLook (fun t => Prov step t ∧ ProjectRow d t) (add d d) a b c := by
    simpa [step,tag,Internal.pair_eq,num_inj,and_assoc] using recd
  rcases h.2.2.2.2.2.2 with ⟨e,f⟩|⟨ad,s⟩
  · subst a; subst c
    rw [au.unique (red_top pd)]
    exact ⟨v,bv,look_top bv.1⟩
  obtain ⟨w,aw,next⟩ := red_step au ad
  rcases s with ⟨e,f⟩|⟨y,t,py,eq,h₁,h₂⟩
  · subst b; subst c
    rw [bv.unique (red_small (Valid.one pd))]
    exact ⟨_,aw,first_col au.1.1 next⟩
  subst b
  have bd : lt y (add d d) := lt_of_lt_of_le (lt_succ_self y) (lt_succ.mp h.2.2.2.1)
  obtain ⟨i,yi⟩ := reduce (d:=d) ⟨py,le_of_lt bd⟩
  obtain ⟨j,bj,e⟩ := red_step yi bd
  obtain ⟨r,tr,g⟩ := h₁.2 _ _ _ rfl u i au yi
  obtain ⟨s,cs,k⟩ := h₂.2 _ _ _ rfl r w tr aw
  rw [bv.unique bj]
  exact ⟨_,cs,cyclic L next e g k⟩

theorem half_last (pd : lt (num 0) d) (L : Last d) (q : Look (add d d) a b c)
    (bd : Red d b d) : c = d ∨ c = add d d := by
  obtain ⟨u,au⟩ := reduce q.left
  obtain ⟨v,cv,t⟩ := projection pd L q _ _ au bd
  have e := t.unique (L u au.1)
  subst v
  exact cv.2

end
end F1PA.Machine
