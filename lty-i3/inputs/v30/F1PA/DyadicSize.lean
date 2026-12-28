import F1PA.LastSize

/-! If m has a nontrivial odd part, put d = 2^v(m) and a = m - 2d.
Projection forces all rows a ≤ y < m to return at d. Their recurrence
then forces a ⋆ d = a+d, contradicting the return at d. -/
namespace F1PA.Machine
open LTF.A.Model hiding slot
open LTF.A.Model.Sequence
open F1PA.Internal (dt_tag2 dt_tag4)
open F1PA.Reading (dt_tag3)
noncomputable section
set_option maxHeartbeats 1300000
variable {M : Type} [Ops M] {d i b a c y t z j u v w f q l : M} {n : Nat}
variable {m n' r s p o k : M}

variable [IsPA M]

theorem multiples_return (q : Look m y d m) (u : Residue d t d) (b : le t m) :
    Look m y t m := by
  obtain ⟨_,i,rfl⟩ := u
  let P := fun i => le (add (mul d i) d) m → Look m y (add (mul d i) d) m
  have D : Definable P := by
    unfold Definable P
    apply dp_imp (dp_le (dt_add (dt_mul (dt_const _) (dt_var 0)) (dt_const _)) (dt_const _))
    exact app₁ prov_def (dt_tag4 0 (dt_const _) (dt_const _)
      (dt_add (dt_mul (dt_const _) (dt_var 0)) (dt_const _)) (dt_const _))
  suffices P i from this b
  apply induction_on i D
  · unfold P; rw [mul_zero,zero_add]; exact fun _ => q
  intro k ih l
  rw [mul_succ] at l ⊢
  have t := ih (le_trans (le_add_right _ _) l)
  have pd := q.right.1
  have lt := lt_of_lt_of_le (lt_add_of_pos_right _ pd) l
  have py := q.left.1
  rcases q.left.2 with e|e
  · exact (repeat_cell e t (.inr q) l).positive (lt_trans t.right.1
      (lt_add_of_pos_right _ pd))
  subst y
  have e := (look_top t.right).unique t
  rw [e] at lt; exact (lt_irrefl _ lt).elim

theorem high_return {a d : M} (L : Last d) (h : Residue d a d)
    (md : Last (add (add a d) d)) (z : M) (e : d = size z)
    (no : ¬ Multiple (S z) (add (add a d) d))
    (pa : lt (num 0) a) (l : le a y) (yd : lt y (add (add a d) d)) :
    Look (add (add a d) d) y d (add (add a d) d) := by
  have pd := h.1.1
  obtain ⟨c,q,_⟩ := look_total (lt_of_lt_of_le pa l) (.inl yd) pd (le_add_left (add a d) d)
  rcases high_result L h l q (Residue.start h.1) yd with eq|eq
  · subst c; exact short_period (high_double L h l md yd q) (md _ q.left) z e no
  · exact eq ▸ q

theorem forced_prefix (pa : lt (num 0) a) (pd : lt (num 0) d)
    (am : lt (add a d) m) (row : ∀ y, le a y → lt y m → Look m y a m)
    (pb : lt (num 0) b) (bd : le b d) : Look m a b (add a b) := by
  let P := fun b => lt (num 0) b → le b d → Look m a b (add a b)
  have D : Definable P := by
    unfold Definable P
    apply dp_imp (dp_lt (dt_const _) (dt_var 0))
    apply dp_imp (dp_le (dt_var 0) (dt_const _))
    exact app₁ prov_def (dt_tag4 0 (dt_const _) (dt_const _) (dt_var 0)
      (dt_add (dt_const _) (dt_var 0)))
  have a' := lt_trans (lt_add_of_pos_right _ pd) am
  suffices P b from this pb bd
  apply induction_on b D
  · exact fun p => (lt_irrefl _ p).elim
  intro j ih _ l
  rcases zero_le j with pj|e
  · have jd := lt_of_lt_of_le (lt_succ_self _) l
    have jm := lt_trans (lt_of_lt_of_le jd (le_add_left _ _)) am
    have ym := lt_trans (add_lt_add_left jd a) am
    have q := row _ (le_add_right a j) ym
    have s := look_step ym a' q (look_top (Valid.succ ym))
    rw [add_succ]
    exact look_step a' jm (ih pj (.inl jd)) s
  · subst j
    rw [add_succ,add_zero,←numeral 0]
    exact look_one pa a'

theorem exclude_odd {a d : M} (pa : lt (num 0) a) (h : Residue d a d)
    (md : Last (add (add a d) d)) (z : M) (e : d = size z)
    (no : ¬ Multiple (S z) (add (add a d) d)) : False := by
  have L : Last d := by rw [e]; exact last _
  have pd := h.1.1
  have am := lt_add_of_pos_right (add a d) pd
  have ad := lt_trans (lt_add_of_pos_right a pd) am
  have g := fun y (l : le a y) (k : lt y (add (add a d) d)) =>
    high_return L h md z e no pa l k
  have f := forced_prefix pa pd am (fun y l k =>
    multiples_return (g y l k) h (le_of_lt ad)) pd (le_refl _)
  have eq := f.unique (g a (le_refl _) ad)
  conv at am => rhs; rw [←eq]
  exact lt_irrefl _ am

theorem last_size (p : lt (num 0) m) (L : Last m) : ∃ z, m = size z := by
  obtain ⟨z,u,rfl⟩ := factors p
  rcases zero_or_succ u with e|⟨i,e⟩
  · subst u; exact ⟨_,pair_power _⟩
  subst u
  let k := S (mul (num 2) i)
  let a := mul (size z) k
  have eq : pair z (S i) = add (add a (size z)) (size z) := by
    unfold pair a k size
    rw [←mul_succ,←mul_succ,two_mul,two_mul,succ_add,add_succ]
  have pd : lt (num 0) (size z) := two_pow_pos _
  have pa : lt (num 0) a := mul_pos pd (zero_lt_succ _)
  have h : Residue (size z) a (size z) := Residue.mult pd pa ⟨k,rfl⟩
  have no := (pair_exact z (S i)).2
  rw [eq] at no L
  exact (exclude_odd pa h L z rfl no).elim

theorem last_iff (p : lt (num 0) m) : Last m ↔ ∃ z, m = size z :=
  ⟨last_size p,fun ⟨z,e⟩ => e.symm ▸ last z⟩

end
end F1PA.Machine

