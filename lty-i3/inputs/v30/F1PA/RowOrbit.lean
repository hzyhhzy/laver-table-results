import F1PA.Projection

/-! Include the zeroth column with value d, solely to state the
period arguments. The arithmetic program still uses positive columns. -/
namespace F1PA.Machine
open LTF.A.Model hiding slot
open LTF.A.Model.Sequence
open F1PA.Internal (dt_tag2 dt_tag4)
open F1PA.Reading (dt_tag3)
noncomputable section
set_option maxHeartbeats 1300000
variable {M : Type} [Ops M] {d i b a c y t z j u v w f q l : M} {n : Nat}
variable {m n' r s p o k : M}

def Cell (d a b c : M) := (b = num 0 ∧ c = d) ∨ Look d a b c

theorem cell_def (d a : M) : Definable₂ (Cell d a) := by
  unfold Definable₂ Cell
  apply dp_or
  · exact dp_and (dp_eq (dt_var 0) (dt_const _)) (dp_eq (dt_var 1) (dt_const _))
  exact app₁ prov_def (dt_tag4 0 (dt_const _) (dt_const _) (dt_var 0) (dt_var 1))

variable [IsPA M]
omit [IsPA M] in
theorem Cell.zero (d a : M) : Cell d a (num 0) d := .inl ⟨rfl,rfl⟩
theorem Cell.positive (h : Cell d a b c) (p : lt (num 0) b) : Look d a b c := by
  rcases h with ⟨rfl,_⟩|h
  · exact (lt_irrefl _ p).elim
  exact h

theorem Cell.unique (h : Cell d a b c) (q : Cell d a b t) : c = t := by
  rcases h with ⟨rfl,rfl⟩|h
  · rcases q with ⟨_,rfl⟩|q
    · rfl
    · exact (lt_irrefl _ q.right.1).elim
  exact h.unique (q.positive h.right.1)

theorem Cell.bounded (h : Cell d a b c) (p : lt (num 0) d) : Valid d c := by
  rcases h with ⟨_,rfl⟩|h
  · exact Valid.top p
  exact h.bounds

theorem Cell.step (h : Cell d a b c) (pa : lt (num 0) a) (ad : lt a d)
    (bd : lt b d) (n : Look d c (S a) t) : Cell d a (S b) t := by
  right
  rcases h with ⟨rfl,rfl⟩|h
  · rw [n.unique (look_top (Valid.succ ad)),← numeral]
    exact look_one pa ad
  exact look_step ad bd h n

/-- Equal values remain synchronized up to the ends of both rows. -/
theorem synchronized (pa : lt (num 0) a) (ad : lt a d) (x : Cell d a b c) (y : Cell d a u c)
    (n : M) (h : le (add b n) d) (k : le (add u n) d) :
    ∃ t, Cell d a (add b n) t ∧ Cell d a (add u n) t := by
  let P (n : M) := le (add b n) d → le (add u n) d →
    ∃ t, Cell d a (add b n) t ∧ Cell d a (add u n) t
  have D : Definable P := by
    unfold Definable P
    apply dp_imp (dp_le (dt_add (dt_const _) (dt_var 0)) (dt_const _))
    apply dp_imp (dp_le (dt_add (dt_const _) (dt_var 0)) (dt_const _))
    apply dp_ex
    exact dp_and (app₂ (cell_def _ _) (dt_add (dt_const _) (dt_var 1)) (dt_var 0))
      (app₂ (cell_def _ _) (dt_add (dt_const _) (dt_var 1)) (dt_var 0))
  suffices P n from this h k
  apply induction_on n D
  · unfold P
    rw [add_zero,add_zero]
    exact fun _ _ => ⟨_,x,y⟩
  · intro i ih h k
    rw [add_succ] at h k
    have l := lt_of_lt_of_le (lt_succ_self _) h
    have m := lt_of_lt_of_le (lt_succ_self _) k
    obtain ⟨v,r,s⟩ := ih (le_of_lt l) (le_of_lt m)
    obtain ⟨p,q⟩ := r.bounded (lt_trans pa ad)
    obtain ⟨t,f,_⟩ := look_total p q (zero_lt_succ _) (succ_le_of_lt ad)
    rw [add_succ,add_succ]
    exact ⟨_,r.step pa ad l f,s.step pa ad m f⟩

theorem repeat_cell (ad : lt a d) (p : Look d a b d) (q : Cell d a u t)
    (l : le (add b u) d) : Cell d a (add b u) t := by
  obtain ⟨v,g,h⟩ := synchronized p.left.1 ad (.inr p) (Cell.zero d a) u l
    (by rw [zero_add]; exact le_trans (le_add_left _ _) l)
  rw [zero_add] at h
  exact h.unique q ▸ g

/-- If the row is at value d halfway across a table of size d+d,
then it must hit the top between the halfway point and the end. -/
theorem must_return (pd : lt (num 0) d) (ad : lt a (add d d))
    (m : Look (add d d) a d d) :
    ∃ t, lt (num 0) t ∧ le t d ∧ Look (add d d) a (add d t) (add d d) := by
  let D := add d d
  let P (n : M) := le n d → (∃ t, lt (num 0) t ∧ le t d ∧ Look D a (add d t) D) ∨
    ∃ c, Look D a (add d n) c ∧ le (add d n) c ∧ lt c D
  have g : Definable P := by
    unfold Definable P
    apply dp_imp (dp_le (dt_var 0) (dt_const _))
    apply dp_or
    · apply dp_ex; apply dp_and (dp_lt (dt_const _) (dt_var 0))
      apply dp_and (dp_le (dt_var 0) (dt_const _))
      exact app₁ prov_def (dt_tag4 0 (dt_const _) (dt_const _)
        (dt_add (dt_const _) (dt_var 0)) (dt_const _))
    apply dp_ex
    apply dp_and (app₁ prov_def (dt_tag4 0 (dt_const _) (dt_const _)
      (dt_add (dt_const _) (dt_var 1)) (dt_var 0)))
    exact dp_and (dp_le (dt_add (dt_const _) (dt_var 1)) (dt_var 0)) (dp_lt (dt_var 0) (dt_const _))
  suffices P d by
    rcases this (le_refl _) with h|⟨_,_,l,q⟩
    · exact h
    exact (not_lt_of_le l q).elim
  apply induction_on d g
  · intro _; right; rw [add_zero]; exact ⟨_,m,le_refl _,lt_add_of_pos_right _ pd⟩
  · intro i ih h
    have l := lt_of_lt_of_le (lt_succ_self i) h
    rcases ih (le_of_lt l) with p|⟨c,ac,lo,hi⟩
    · exact .inl p
    obtain ⟨t,k,b⟩ := look_total ac.bounds.1 ac.bounds.2 (zero_lt_succ _) (succ_le_of_lt ad)
    have step := look_step ad (add_lt_add_left l d) ac k
    rcases k.bounds.2 with s|e
    · right; rw [add_succ]; exact ⟨_,step,succ_le_of_lt (lt_of_le_of_lt lo (b hi)),s⟩
    · left; refine ⟨S i,zero_lt_succ _,h,?_⟩; rw [add_succ]; subst t; exact step

end
end F1PA.Machine
