import F1PA.TableTotal

/-! The row and column recurrences needed for projection.
All representatives are in 1,...,d. -/
namespace F1PA.Machine
open LTF.A.Model hiding slot
open LTF.A.Model.Sequence
open F1PA.Internal (dt_tag2 dt_tag4)
open F1PA.Reading (dt_tag3)
noncomputable section
set_option maxHeartbeats 1300000
variable {M : Type} [Ops M] {d i b a c y t z j u v w f q l : M} {n : Nat}
variable {m n' r s p o k : M}

def Valid (d a : M) := lt (num 0) a ∧ le a d
def Last (d : M) := ∀ a, Valid d a → Look d a d d
def Next (d a b : M) := (lt a d ∧ b = S a) ∨ (a = d ∧ b = num 1)
def Red (d a x : M) := Valid d x ∧ (a = x ∨ a = add d x)

variable {L R : (Fin n → M) → M}
theorem dp_le (x : DT L) (y : DT R) : DP (fun e => le (L e) (R e)) :=
  dp_or (dp_lt x y) (dp_eq x y)
theorem dp_valid (x : DT L) (y : DT R) : DP (fun e => Valid (L e) (R e)) :=
  dp_and (dp_lt (dt_const _) y) (dp_le y x)
theorem dp_red (d : M) (x : DT L) (y : DT R) : DP (fun e => Red d (L e) (R e)) :=
  dp_and (dp_valid (dt_const d) y) (dp_or (dp_eq x y) (dp_eq x (dt_add (dt_const d) y)))
theorem last_def : Definable (Last (M:=M)) := by
  unfold Definable Last
  apply dp_all; apply dp_imp (dp_valid (dt_var 1) (dt_var 0))
  exact app₁ prov_def (dt_tag4 0 (dt_var 1) (dt_var 0) (dt_var 1) (dt_var 1))

variable [IsPA M]
theorem one_le (h : lt (num 0) a) : le (num 1) a := by
  rw [numeral 0]; exact succ_le_of_lt h
theorem Valid.pos (h : Valid d a) : lt (num 0) d := lt_of_lt_of_le h.1 h.2
omit [IsPA M] in
theorem Valid.top (h : lt (num 0) d) : Valid d d := ⟨h,le_refl _⟩
theorem Valid.one (h : lt (num 0) d) : Valid d (num 1) := ⟨zero_lt_one,one_le h⟩
theorem Valid.succ (h : lt a d) : Valid d (S a) := ⟨zero_lt_succ _,succ_le_of_lt h⟩
theorem Look.left (h : Look d a b c) : Valid d a := ⟨h.out.1,lt_succ.mp h.out.2.1⟩
theorem Look.right (h : Look d a b c) : Valid d b := ⟨h.out.2.2.1,lt_succ.mp h.out.2.2.2.1⟩
theorem Look.grow (q : Look d a b c) (p : lt a d) : lt a c := by
  obtain ⟨x,h,g⟩ := look_total q.left.1 q.left.2 q.right.1 q.right.2
  exact h.unique q ▸ g p
theorem look_top (h : Valid d b) : Look d d b b :=
  Look.make ⟨h.pos,lt_succ_self _,h.1,lt_succ.mpr h.2,h.1,lt_succ.mpr h.2,.inl ⟨rfl,rfl⟩⟩

theorem look_one (pa : lt (num 0) a) (l : lt a d) : Look d a (num 1) (S a) :=
  Look.make ⟨pa,lt_succ.mpr (.inl l),zero_lt_one,lt_succ.mpr (one_le (lt_trans pa l)),
    zero_lt_succ _,succ_lt_succ l,.inr ⟨l,.inl ⟨rfl,rfl⟩⟩⟩
theorem first_col (pa : lt (num 0) a) (h : Next d a b) : Look d a (num 1) b := by
  rcases h with ⟨l,rfl⟩|⟨rfl,rfl⟩
  · exact look_one pa l
  exact look_top (Valid.one pa)
theorem look_step (ad : lt a d) (bd : lt b d) (h : Look d a b t) (v : Look d t (S a) c) :
    Look d a (S b) c :=
  Look.make ⟨h.left.1,lt_succ.mpr h.left.2,zero_lt_succ _,succ_lt_succ bd,v.bounds.1,
    lt_succ.mpr v.bounds.2,.inr ⟨ad,.inr ⟨_,_,h.right.1,rfl,h,v⟩⟩⟩

theorem cyclic (L : Last d) (na : Next d a u) (nb : Next d b v)
    (h : Look d a b t) (g : Look d t u c) : Look d a v c := by
  rcases na with ⟨ad,rfl⟩|⟨e,rfl⟩
  · rcases nb with ⟨bd,rfl⟩|⟨e,rfl⟩
    · exact look_step ad bd h g
    · subst b
      have eq := h.unique (L _ h.left); subst t
      rw [g.unique (look_top (Valid.succ ad))]
      exact look_one h.left.1 ad
  · subst a
    have eq := h.unique (look_top h.right); subst t
    have e := g.unique (first_col h.right.1 nb)
    rw [e]
    exact look_top ⟨e ▸ g.bounds.1,e ▸ g.bounds.2⟩

omit [IsPA M] in
theorem red_small (h : Valid d a) : Red d a a := ⟨h,.inl rfl⟩
omit [IsPA M] in
theorem red_top (h : lt (num 0) d) : Red d (add d d) d := ⟨Valid.top h,.inr rfl⟩
theorem reduce (h : Valid (add d d) a) : ∃ u, Red d a u := by
  rcases lt_trichotomy d a with l|e|l
  · obtain ⟨k,rfl⟩ := lt_iff_add.mp l
    refine ⟨S k,⟨zero_lt_succ _,le_of_not_lt (fun e => not_lt_of_le h.2
      (add_lt_add_left e d))⟩,.inr rfl⟩
  · subst a; exact ⟨_,red_small (Valid.top h.1)⟩
  · exact ⟨_,red_small ⟨h.1,.inl l⟩⟩
theorem Red.unique (p : Red d a u) (q : Red d a v) : u = v := by
  rcases p.2 with rfl|rfl <;> rcases q.2 with e|e
  · exact e
  · exact (not_lt_of_le p.1.2 (e.symm ▸ lt_add_of_pos_right d q.1.1)).elim
  · exact (not_lt_of_le q.1.2 (e ▸ lt_add_of_pos_right d p.1.1)).elim
  · exact add_left_cancel e

theorem red_step (h : Red d a u) (ad : lt a (add d d)) :
    ∃ v, Red d (S a) v ∧ Next d u v := by
  rcases h.2 with rfl|rfl
  · rcases h.1.2 with l|e
    · exact ⟨_,red_small (Valid.succ l),.inl ⟨l,rfl⟩⟩
    · subst a
      exact ⟨_,⟨Valid.one h.1.1,.inr (by rw [numeral 0,add_succ,add_zero])⟩,.inr ⟨rfl,rfl⟩⟩
  · have l : lt u d := by
      rcases h.1.2 with l|e
      · exact l
      · subst u; exact (lt_irrefl _ ad).elim
    exact ⟨_,⟨Valid.succ l,.inr (add_succ _ _).symm⟩,.inl ⟨l,rfl⟩⟩

end
end F1PA.Machine
