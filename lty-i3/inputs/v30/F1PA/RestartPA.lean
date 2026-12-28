import F1PA.LastColumn

/-! Lemma 3.1 as an actual theorem of PA. Simultaneously delay the
starting step and lower the counter subject to a single sum bound. -/
namespace F1PA.Machine
open LTF.A.Model hiding slot
open LTF.A.Model.Sequence
open F1PA.Internal (dt_tag2 dt_tag4)
open F1PA.Reading (dt_tag3)
noncomputable section
set_option maxHeartbeats 1300000
variable {M : Type} [Ops M] {d i b a c y t z j u v w f q l : M} {n : Nat}
variable {m n' r s p o k : M}

def Hit (i b z : M) := ∃ c, Query i b z c ∧ lt c (size z)

theorem hit_def (i b : M) : Definable (Hit i b) := by
  unfold Definable Hit
  apply dp_ex
  exact dp_and (app₁ prov_def (dt_tag4 2 (dt_const i) (dt_const b) (dt_var 1) (dt_var 0)))
    (dp_lt (dt_var 0) (dt_pow (dt_const _) (dt_var 1)))

theorem first_def (i b : M) : Definable (First i b) := by
  unfold Definable First Rejected
  apply dp_and _ (app₁ (hit_def i b) (dt_var 0))
  apply dp_and (dp_le (dt_const _) (dt_var 0))
  apply dp_all; apply dp_imp (dp_le (dt_const _) (dt_var 0))
  apply dp_imp (dp_lt (dt_var 0) (dt_var 1))
  exact app₁ prov_def (dt_tag4 2 (dt_const i) (dt_const b)
    (dt_var 0) (dt_pow (dt_const _) (dt_var 0)))

def Restart (r : M) := ∀ i b, r = tag 4 [i,b] →
  ∀ t a, le i t → le (add t a) (add i b) → Stops t a

theorem restart_def : Definable (Restart (M:=M)) := by
  unfold Definable Restart
  apply dp_all; apply dp_all; apply dp_imp
  · exact dp_eq (dt_var 2) (dt_tag2 4 (dt_var 1) (dt_var 0))
  apply dp_all; apply dp_all
  apply dp_imp (dp_le (dt_var 3) (dt_var 1))
  apply dp_imp (dp_le (dt_add (dt_var 1) (dt_var 0)) (dt_add (dt_var 3) (dt_var 2)))
  exact app₁ prov_def (dt_tag2 4 (dt_var 1) (dt_var 0))

variable [IsPA M]
theorem Hit.first (h : Hit i b z) : ∃ u, le u z ∧ First i b u := by
  let P := fun z => Hit i b z → ∃ u, le u z ∧ First i b u
  have d : Definable P := by
    unfold Definable P
    apply dp_imp (app₁ (hit_def _ _) (dt_var 0))
    apply dp_ex
    exact dp_and (dp_le (dt_var 0) (dt_var 1)) (app₁ (first_def _ _) (dt_var 0))
  suffices P z from this h
  apply strong_induction_on z d
  intro t ih hit
  by_cases e : ∃ u, lt u t ∧ Hit i b u
  · obtain ⟨u,ut,g⟩ := e
    obtain ⟨v,l,k⟩ := ih u ut g
    exact ⟨_,le_trans l (le_of_lt ut),k⟩
  obtain ⟨c,q,v⟩ := hit
  refine ⟨t,le_refl _,⟨lt_succ.mp q.out.1,?_⟩,c,q,v⟩
  intro u bu ut
  obtain ⟨v,r,_,p⟩ := query_total i bu
  rcases p with l|l
  · exact (e ⟨u,ut,v,r,l⟩).elim
  subst v; exact r

theorem First.smaller (h : First i b z) (l : le a b) :
    ∃ u, le u z ∧ First i a u := by
  obtain ⟨c,q,v⟩ := h.2
  exact Hit.first (i:=i) (b:=a) (z:=z) (lower_hit q v l)

theorem add_two (y : M) : add y (num 2) = S (S y) := by rw [numeral 1,add_succ]; rfl

theorem First.counter (h : First i b z) (p : lt (num 0) b) :
    ∃ t, z = add t (num 2) := by
  obtain ⟨u,rfl⟩ := pos_is_succ (lt_trans p h.higher)
  have l := lt_of_lt_of_le p (lt_succ.mp h.higher)
  obtain ⟨t,rfl⟩ := pos_is_succ l
  exact ⟨_,(add_two t).symm⟩

theorem restart (s : Stops i b) (lo : le i t) (hi : le (add t a) (add i b)) :
    Stops t a := by
  suffices Restart (tag 4 [i,b]) from this _ _ rfl t a lo hi
  apply trace_induction restart_def _ s
  intro r stepR i b e t a li budget
  subst r
  have st : checkStop (fun v => Prov step v ∧ Restart v) i b := by
    simpa [step,tag,Internal.pair_eq,num_inj,and_assoc] using stepR
  rcases zero_le a with pa|e
  · rcases st with e|⟨pb,z,c,y,skip,q,u,eq,tail⟩
    · subst b
      rw [add_zero] at budget
      exact (not_lt_of_le budget (lt_of_le_of_lt li (lt_add_of_pos_right _ pa))).elim
    subst z
    have g : First i b (add y (num 2)) := ⟨(skipped ..).mp skip.1,c,q.1,u⟩
    have bound : le (add i b) (add (S i) y) := by
      have l := g.higher
      rw [add_two] at l
      rw [succ_add,← add_succ]
      exact add_le_add_left (lt_succ.mp l) i
    rcases li with it|e
    · exact tail.2 _ _ rfl _ _ (succ_le_of_lt it) (le_trans budget bound)
    · subst t
      have ab := le_of_not_lt (fun ba => not_lt_of_le budget (add_lt_add_left ba i))
      obtain ⟨u,h,k⟩ := g.smaller ab
      obtain ⟨v,rfl⟩ := k.counter pa
      have vy := le_of_not_lt (fun yv => not_lt_of_le h (add_lt_add_right yv (num 2)))
      exact (run_step pa k).mpr (tail.2 _ _ rfl _ _ (le_refl _) (add_le_add_left vy (S i)))
  exact Stops.make (.inl e.symm)

theorem all_starts (h : sat (Internal.empty (M:=M)) Tot) (i b : M) : Stops i b := by
  have z := total.mp h (add i b)
  exact restart z (zero_le i) (.inr (zero_add _).symm)

open Laver.Arith (Form PA)
open LaverReflection (each)
def allStarts : Form 0 := (each fun i => each fun b => stop i b) 0

theorem restart_pa : PA (Form.iff Tot allStarts) := by
  apply completeness
  intro A _ _
  apply (sat_iff ..).mpr
  change _ ↔ E (Internal.empty (M:=A)) (each fun i => each fun b => stop i b)
  simp (disch := decide) only [e_each,stop,e_has,v_tag,List.map,v_top,v_old]
  exact ⟨all_starts,fun h => total.mpr (h (num 0))⟩

end
end F1PA.Machine
