import F1PA.Join

/-! Totality of legal single queries. Induct on the unused rows d-a,
then on the column in the fixed row. All quantifiers range over the
given model of PA. No termination hypothesis for the yarn is used. -/
namespace F1PA.Machine
open LTF.A.Model hiding slot
open LTF.A.Model.Sequence
open F1PA.Internal (dt_tag2 dt_tag4)
open F1PA.Reading (dt_tag3)
noncomputable section
set_option maxHeartbeats 1300000
variable {M : Type} [Ops M] {d i b a c y t z j u v w f q l : M} {n : Nat}

def Entry (d a b : M) := ∃ c, Look d a b c ∧ (lt a d → lt a c)

def RowReady (d a : M) :=
  lt (num 0) a → lt a (S d) → ∀ b, lt (num 0) b → lt b (S d) → Entry d a b
def Rows (d n : M) :=
  ∀ a, (∃ t, add a t = d ∧ lt t (S n)) → RowReady d a

theorem entry_def (d : M) : Definable₂ (Entry d) := by
  unfold Definable₂ Entry
  apply dp_ex; apply dp_and
  · exact app₁ prov_def (dt_tag4 0 (dt_const _) (dt_var 1) (dt_var 2) (dt_var 0))
  exact dp_imp (dp_lt (dt_var 1) (dt_const _)) (dp_lt (dt_var 1) (dt_var 0))

theorem rows_def (d : M) : Definable (Rows d) := by
  unfold Definable Rows RowReady
  apply dp_all; apply dp_imp
  · apply dp_ex
    exact dp_and (dp_eq (dt_add (dt_var 1) (dt_var 0)) (dt_const d))
      (dp_lt (dt_var 0) (dt_add (dt_var 2) (dt_const _)))
  apply dp_imp (dp_lt (dt_const _) (dt_var 0))
  apply dp_imp (dp_lt (dt_var 0) (dt_const _))
  apply dp_all
  apply dp_imp (dp_lt (dt_const _) (dt_var 0))
  apply dp_imp (dp_lt (dt_var 0) (dt_const _))
  exact app₂ (entry_def d) (dt_var 1) (dt_var 0)

variable [IsPA M]

theorem top_ready (d : M) : RowReady d d := by
  intro hd e b pb db
  exact ⟨b,Look.make ⟨hd,e,pb,db,pb,db,.inl ⟨rfl,rfl⟩⟩,fun q => (lt_irrefl _ q).elim⟩

theorem row_ready (ad : lt a d) (above : ∀ t, lt a t → le t d → RowReady d t) : RowReady d a := by
  intro pa ha b pb db
  obtain ⟨y,rfl⟩ := pos_is_succ pb
  let P (y : M) := lt (S y) (S d) → Entry d a (S y)
  have dd : Definable P :=
    dp_imp (dp_lt (dt_add (dt_var 0) (dt_const _)) (dt_const _))
      (app₂ (entry_def d) (dt_const a) (dt_add (dt_var 0) (dt_const _)))
  suffices P y from this db
  have s := succ_lt_succ ad
  apply induction_on y dd
  · intro h
    exact ⟨S a,Look.make ⟨pa,ha,zero_lt_succ _,h,zero_lt_succ _,s,.inr ⟨ad,
      .inl ⟨(numeral 0).symm,rfl⟩⟩⟩,fun _ => lt_succ_self _⟩
  · intro v ih h
    obtain ⟨t,l,g⟩ := ih (lt_trans (lt_succ_self _) h)
    obtain ⟨pt,td⟩ := l.bounds
    obtain ⟨c,r,k⟩ := above t (g ad) td pt (lt_succ.mpr td) (S a) (zero_lt_succ _) s
    have bounds := r.bounds
    refine ⟨c,Look.make ⟨pa,ha,zero_lt_succ _,h,bounds.1,lt_succ.mpr bounds.2,
      .inr ⟨ad,.inr ⟨S v,t,zero_lt_succ _,rfl,l,r⟩⟩⟩,?_⟩
    intro _
    rcases td with td|rfl
    · exact lt_trans (g ad) (k td)
    rcases r.out.2.2.2.2.2.2 with ⟨_,rfl⟩|⟨e,_⟩
    · exact lt_succ_self _
    · exact (lt_irrefl _ e).elim

theorem add_repr (h : le a d) : ∃ k, add a k = d := by
  rcases h with h|rfl
  · obtain ⟨x,g⟩ := lt_iff_add.mp h
    exact ⟨_,g.symm⟩
  exact ⟨_,add_zero a⟩

theorem rows (d n : M) : Rows d n := by
  apply induction_on n (rows_def d)
  · rintro a ⟨u,eq,ltu⟩
    rcases lt_succ.mp ltu with p|rfl
    · exact (not_lt_zero _ p).elim
    rw [add_zero] at eq; subst a; exact top_ready _
  · rintro k ih a ⟨u,eq,ltu⟩
    have ad : le a d := eq ▸ le_add_right a u
    rcases ad with ad|rfl
    · apply row_ready ad
      intro t at' td
      obtain ⟨v,hv⟩ := add_repr td
      have vu : lt v u := by
        apply Classical.byContradiction
        intro no
        have bad := lt_of_lt_of_le (add_lt_add_right at' u) (add_le_add_left (le_of_not_lt no) t)
        rw [eq,hv] at bad
        exact lt_irrefl _ bad
      exact ih t ⟨v,hv,lt_of_lt_of_le vu (lt_succ.mp ltu)⟩
    · exact top_ready _

theorem look_total (pa : lt (num 0) a) (ad : le a d) (pb : lt (num 0) b)
    (bd : le b d) : Entry d a b := by
  obtain ⟨u,k⟩ := add_repr ad
  exact rows d u a ⟨u,k,lt_succ_self _⟩ pa (lt_succ.mpr ad) b pb (lt_succ.mpr bd)

theorem power_total (d i : M) (pd : lt (num 0) d) :
    ∃ a, Power d i a ∧ lt (num 0) a ∧ lt a (S d) := by
  let P := fun i => ∃ a, Power d i a ∧ lt (num 0) a ∧ lt a (S d)
  have dp : Definable P := by
    unfold Definable P
    apply dp_ex; apply dp_and
    · exact app₁ prov_def (dt_tag3 1 (dt_const _) (dt_var 1) (dt_var 0))
    exact dp_and (dp_lt (dt_const _) (dt_var 0)) (dp_lt (dt_var 0) (dt_const _))
  have one : le (num 1) d := by rw [numeral 0]; exact succ_le_of_lt pd
  apply induction_on i dp
  · exact ⟨_,Power.make (.inl ⟨rfl,rfl⟩),zero_lt_one,lt_succ.mpr one⟩
  · rintro i ⟨a,k,pa,ad⟩
    obtain ⟨c,r,_⟩ := look_total zero_lt_one one pa (lt_succ.mp ad)
    exact ⟨c,Power.make (.inr ⟨_,_,rfl,k,r⟩),r.bounds.1,lt_succ.mpr r.bounds.2⟩

theorem query_total (i : M) (h : le b z) :
    ∃ c, Query i b z c ∧ lt (num 0) c ∧ le c (size z) := by
  obtain ⟨a,p,pa,d⟩ := power_total (size z) i (two_pow_pos _)
  obtain ⟨c,l,_⟩ := look_total pa (lt_succ.mp d) (two_pow_pos b) (pow_le_pow_two h)
  exact ⟨c,Query.make ⟨lt_succ.mpr h,a,p,l⟩,l.bounds⟩

open Laver.Arith (PA Form)
open LaverReflection (each arr someF less inc)
def queryExists : Form 0 := (each fun i => each fun b => each fun z =>
  arr (less b (inc z)) (someF fun c => test i b z c)) 0

theorem query_exists_pa : PA queryExists := by
  apply completeness
  intro A _ _
  change E (Internal.empty (M:=A)) (each fun i => each fun b => each fun z =>
    arr (less b (inc z)) (someF fun c => test i b z c))
  simp (disch := decide) only [e_each,e_imp,e_lt,e_some,test,e_has,v_tag,List.map,
    v_inc,v_top,v_old]
  intro i b z l
  obtain ⟨c,t,_⟩ := query_total i (lt_succ.mp l)
  exact ⟨c,t⟩

end
end F1PA.Machine
