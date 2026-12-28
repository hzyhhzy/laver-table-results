import F1PA.Heights

/-! One high table suffices to read a first-hit index. The test uses
binary divisibility and is independent of the witness height. -/
namespace F1PA.Machine
open LTF.A.Model hiding slot
open LTF.A.Model.Sequence
open F1PA.Internal (dt_tag2 dt_tag4)
open F1PA.Reading (dt_tag3)
noncomputable section
set_option maxHeartbeats 1300000
variable {M : Type} [Ops M] {d i b a c y t z j u v w f q l : M} {n : Nat}
variable {m n' r s p o k : M}

def Valuation (i b t : M) :=
  ∃ z c, lt t z ∧ Query i b z c ∧ Multiple t c ∧ ¬ Multiple (S t) c

variable [IsPA M]

theorem Multiple.down (q : Multiple t c) (l : le b t) : Multiple b c := by
  obtain ⟨v,h⟩ := Multiple.size_mul l
  obtain ⟨w,rfl⟩ := q
  rw [h]; exact ⟨_,mul_assoc _ _ _⟩

theorem Valuation.hits (v : Valuation i b t) (q : Query i b z c) :
    lt c (size z) ↔ lt t z := by
  obtain ⟨m,a,tm,p,d,nd⟩ := v
  constructor
  · intro e
    apply Classical.byContradiction; intro no
    have zt := le_of_not_lt no
    have h := (project_many (le_trans zt (le_of_lt tm)) p q).mp (d.down zt)
    subst c; exact lt_irrefl _ e
  intro e
  rcases lt_trichotomy z m with l|l|l
  · rcases q.bound.2 with r|r
    · exact r
    · exact (nd (((project_many (le_of_lt l) p q).mpr r).down (succ_le_of_lt e))).elim
  · subst z
    rw [q.unique p]
    rcases p.bound.2 with d|d
    · exact d
    · subst a; exact (nd (Multiple.size_mul (succ_le_of_lt tm))).elim
  apply hit_later p _ (le_of_lt l) q
  rcases p.bound.2 with d|d
  · exact d
  · subst a; exact (nd (Multiple.size_mul (succ_le_of_lt tm))).elim

theorem first_iff_valuation : First i b (S t) ↔ Valuation i b t := by
  constructor
  · intro h
    refine ⟨_,_,lt_succ_self _,h.value,Multiple.size_mul (le_refl _),?_⟩
    intro p
    have e := (at_top h.value.bound).mp p
    have l : lt (size t) (size (S t)) := pow_lt_pow_two (lt_succ_self t)
    rw [e] at l; exact lt_irrefl _ l
  · intro v
    have bt : le b t := le_of_not_lt (fun l => lt_irrefl _ ((v.hits (query_top i b)).mpr l))
    have bs := le_of_lt (lt_succ.mpr bt)
    obtain ⟨c,q,_⟩ := query_total i bs
    refine ⟨⟨bs,?_⟩,c,q,(v.hits q).mpr (lt_succ_self t)⟩
    intro z bz zs
    obtain ⟨c,q,_,h⟩ := query_total i bz
    rcases h with p|p
    · exact (not_lt_of_le (lt_succ.mp zs) ((v.hits q).mp p)).elim
    · subst c; exact q

theorem Valuation.unique (v : Valuation i b t) (g : Valuation i b u) : t = u :=
  succ_inj ((first_iff_valuation.mpr v).unique (first_iff_valuation.mpr g))

theorem valuation_total (H : sat (Internal.empty (M:=M)) Tot) (i b : M) (p : lt (num 0) b) :
    ∃ t, Valuation i b t := by
  rcases (unfold_stop ..).mp (all_starts H i b) with h|⟨_,y,k,_⟩
  · exact (lt_irrefl _ (h ▸ p : lt (num 0) (num 0 : M))).elim
  rw [add_two] at k
  exact ⟨_,first_iff_valuation.mp k⟩

theorem valuation_step (p : lt (num 0) b) (h : Valuation i b (S y)) :
    Stops i b ↔ Stops (S i) y := by
  apply run_step p
  rw [add_two]; exact first_iff_valuation.mpr h

end
end F1PA.Machine
