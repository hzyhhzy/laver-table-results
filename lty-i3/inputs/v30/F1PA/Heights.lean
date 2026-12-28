import F1PA.RestartPA

/-! Projection commutes with right powers and with queries. For a high
query, divisibility by 2^z is equivalent to saturation at height z. -/
namespace F1PA.Machine
open LTF.A.Model hiding slot
open LTF.A.Model.Sequence
open F1PA.Internal (dt_tag2 dt_tag4)
open F1PA.Reading (dt_tag3)
noncomputable section
set_option maxHeartbeats 1300000
variable {M : Type} [Ops M] {d i b a c y t z j u v w f q l : M} {n : Nat}
variable {m n' r s p o k : M}

def Multiple (t c : M) := ∃ y, c = mul (size t) y
theorem multiple_def (t : M) : Definable (Multiple t) := by
  unfold Definable Multiple
  apply dp_ex; exact dp_eq (dt_var 1) (dt_mul (dt_const _) (dt_var 0))

variable [IsPA M]

theorem power_reduce (pd : lt (num 0) d) (L : Last d)
    (h : Power (add d d) i a) (q : Power d i b) : Red d a b := by
  let P := fun i => ∀ u v, Power (add d d) i u → Power d i v → Red d u v
  have D : Definable P := by
    unfold Definable P
    apply dp_all; apply dp_all
    apply dp_imp (app₁ prov_def (dt_tag3 1 (dt_const _) (dt_var 2) (dt_var 1)))
    apply dp_imp (app₁ prov_def (dt_tag3 1 (dt_const _) (dt_var 2) (dt_var 0)))
    exact dp_red d (dt_var 1) (dt_var 0)
  suffices P i from this _ _ h q
  apply induction_on i D
  · intro u v p r
    rw [p.unique (Power.make (.inl ⟨rfl,rfl⟩)),r.unique (Power.make (.inl ⟨rfl,rfl⟩))]
    exact red_small (Valid.one pd)
  · intro k ih u v p r
    rcases p.out with ⟨e,_⟩|⟨j,t,e,pt,lt'⟩
    · exact (succ_ne_zero _ e).elim
    rcases r.out with ⟨e,_⟩|⟨j',s,e',ps,ls⟩
    · exact (succ_ne_zero _ e).elim
    have l := succ_inj e
    have m := succ_inj e'
    subst j; subst j'
    obtain ⟨x,xu,mx⟩ := projection pd L lt' _ _ (red_small (Valid.one pd)) (ih _ _ pt ps)
    exact mx.unique ls ▸ xu

theorem query_reduce (h : le b z) (u : Query i b (S z) a) (v : Query i b z c) :
    Red (size z) a c := by
  obtain ⟨x,q,t⟩ := u.out.2
  obtain ⟨y,g,l⟩ := v.out.2
  have e : size (S z) = add (size z) (size z) := two_pow_succ _
  rw [e] at q t
  have pd := two_pow_pos z
  have xy := power_reduce pd (last z) q g
  obtain ⟨w,hc,hw⟩ := projection pd (last z) t _ _ xy
    (red_small ⟨two_pow_pos _,pow_le_pow_two h⟩)
  exact hw.unique l ▸ hc

theorem Multiple.size_mul (h : le t z) : Multiple t (size z) := by
  obtain ⟨n,e⟩ := add_repr h
  subst z; exact ⟨_,pow_add _ _ _⟩
theorem Multiple.plus (p : Multiple t a) (q : Multiple t b) : Multiple t (add a b) := by
  obtain ⟨u,rfl⟩ := p; obtain ⟨v,rfl⟩ := q
  exact ⟨add u v,(mul_add _ _ _).symm⟩
theorem Multiple.cancel (p : Multiple t a) (q : Multiple t (add a b)) : Multiple t b := by
  obtain ⟨u,rfl⟩ := p
  obtain ⟨v,e⟩ := q
  have l : le u v := le_of_not_lt (fun h => not_lt_of_le (le_add_right (mul (size t) u) b)
    (by rw [e]; exact mul_lt_mul_of_pos_left h (two_pow_pos _)))
  obtain ⟨w,k⟩ := add_repr l
  subst v
  rw [mul_add] at e
  exact ⟨_,add_left_cancel e⟩

theorem Red.divides (h : Red (size z) a b) (l : le t z) :
    Multiple t a ↔ Multiple t b := by
  rcases h.2 with e|e
  · rw [e]
  rw [e]
  have p := Multiple.size_mul l
  exact ⟨p.cancel,p.plus⟩

theorem Query.bound (h : Query i b z c) : Valid (size z) c := by
  obtain ⟨a,_,q⟩ := h.out.2
  exact Look.bounds q

theorem at_top (d : Valid (size z) c) : Multiple z c ↔ c = size z := by
  constructor
  · rintro ⟨y,rfl⟩
    have p : lt (num 0) y := by
      rcases zero_le y with l|e
      · exact l
      · subst y; have e := d.1; rw [mul_zero] at e; exact (lt_irrefl _ e).elim
    exact le_antisymm d.2 (le_mul_of_pos_right _ p)
  · rintro rfl; exact Multiple.size_mul (le_refl _)

theorem project_many (h : le z t) (u : Query i b t a) (v : Query i b z c) :
    Multiple z a ↔ c = size z := by
  obtain ⟨m,e⟩ := add_repr h
  subst t
  let P := fun m => ∀ a, Query i b (add z m) a → (Multiple z a ↔ c = size z)
  have dp : Definable P := by
    unfold Definable P
    apply dp_all
    apply dp_imp (app₁ prov_def (dt_tag4 2 (dt_const i) (dt_const b)
      (dt_add (dt_const z) (dt_var 1)) (dt_var 0)))
    exact dp_iff (app₁ (multiple_def z) (dt_var 0)) (dp_eq (dt_const _) (dt_const _))
  suffices P m from this a u
  apply induction_on m dp
  · intro y q; rw [add_zero] at q
    rw [q.unique v]; exact at_top v.bound
  · intro n ih y q
    rw [add_succ] at q
    have l := le_add_right z n
    have low := le_trans (lt_succ.mp v.out.1) l
    obtain ⟨x,p,_⟩ := query_total i low
    exact ((query_reduce low q p).divides l).trans (ih x p)

theorem hit_later (h : Query i b z a) (ha : lt a (size z)) (l : le z t)
    (q : Query i b t c) : lt c (size t) := by
  rcases q.bound.2 with p|e
  · exact p
  subst c
  have eq := (project_many l q h).mp (Multiple.size_mul l)
  exact (lt_irrefl _ (eq ▸ ha : lt (size z) (size z))).elim

theorem First.value (h : First i b (S z)) : Query i b (S z) (size z) := by
  have bz := lt_succ.mp h.higher
  have q := h.1.2 z bz (lt_succ_self _)
  obtain ⟨c,g,l⟩ := h.2
  rcases (query_reduce bz g q).2 with e|e
  · exact e ▸ g
  have u : size (S z) = add (size z) (size z) := two_pow_succ _
  rw [e,u] at l
  exact (lt_irrefl _ l).elim

end
end F1PA.Machine
