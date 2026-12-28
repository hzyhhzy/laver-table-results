import F1Segments.Concrete

/-! The period exponent of every finite row, directly from iteration. -/
namespace F1.Finite

theorem iter_mul (f : Nat → Nat) (a b x : Nat) :
    iter (iter f a) b x = iter f (a*b) x := by
  induction b with
  | zero => rfl
  | succ b ih => rw [Nat.mul_succ,iter_add f,iter,ih]

theorem iter_repeat (f : Nat → Nat) {a b x : Nat} (h : iter f a x = x) (d : a ∣ b) :
    iter f b x = x := by
  obtain ⟨n,rfl⟩ := d
  induction n with
  | zero => rfl
  | succ n ih => rw [Nat.mul_succ,iter_add,ih,h]

theorem iter_binary (f : Nat → Nat) (x s : Nat) (h : iter f (2^s) x = x) :
    ∃ d, d ≤ s ∧ ∀ n, iter f n x = x ↔ 2^d ∣ n := by
  induction s generalizing f with
  | zero =>
    exact ⟨0,by omega,fun _ => ⟨fun _ => Nat.one_dvd _,iter_repeat f h⟩⟩
  | succ s ih =>
    have h' : iter (iter f 2) (2^s) x = x := by
      rw [iter_mul,Nat.mul_comm,← Nat.pow_succ]; exact h
    obtain ⟨d,p,q⟩ := ih _ h'
    have a (n) (e : iter f n x = x) : 2^d ∣ n := by
      apply (q _).mp
      rw [iter_mul, Nat.two_mul, iter_add,e,e]
    by_cases b : iter f (2^d) x = x
    · exact ⟨d,by omega,fun n => ⟨a n,iter_repeat f b⟩⟩
    have c := (q (2^d)).mpr (Nat.dvd_refl _)
    rw [iter_mul,Nat.mul_comm,← Nat.pow_succ] at c
    refine ⟨d+1,by omega,fun n => ⟨?_,iter_repeat f c⟩⟩
    intro e
    obtain ⟨k,rfl⟩ := a n e
    rcases Nat.mod_two_eq_zero_or_one k with w|w
    · obtain ⟨j,rfl⟩ := Nat.dvd_of_mod_eq_zero w
      rw [Nat.pow_succ,← Nat.mul_assoc]; exact Nat.dvd_mul_right _ _
    · have z : k = 2*(k/2)+1 := by omega
      rw [z,Nat.mul_succ,← Nat.mul_assoc,← Nat.pow_succ,iter_add,
        iter_repeat f c (Nat.dvd_mul_right _ _)] at e
      contradiction

theorem divisor_top {n y : Nat} (p : 0 < y) (q : y ≤ n) :
    n ∣ y ↔ y = n := by
  constructor
  · exact fun h => Nat.le_antisymm q (Nat.le_of_dvd p h)
  · rintro rfl; exact Nat.dvd_refl _

/-- A row vanishes precisely at the positive multiples of its period. -/
theorem period {s a : Nat} (p : 0 < a) (q : a ≤ 2^s) :
    ∃ d, d ≤ s ∧ ∀ b, 0 < b → b ≤ 2^s → (table (2^s) a b = 2^s ↔ 2^d ∣ b) := by
  rcases Nat.lt_or_eq_of_le q with l|rfl
  · let f := fun c => table (2^s) c (a+1)
    have e : iter f (2^s) (2^s) = 2^s :=
      (iterate_row l (Nat.two_pow_pos _) (Nat.le_refl _)).trans (last s a p q)
    obtain ⟨d,r,g⟩ := iter_binary f _ _ e
    refine ⟨d,r,fun b hb ub => ?_⟩
    rw [← iterate_row l hb ub]
    exact g _
  · refine ⟨s,Nat.le_refl _,fun b hb ub => ?_⟩
    rw [table_top]; exact (divisor_top hb ub).symm

/-- Two columns with the same binary divisibility profile saturate together. -/
theorem same_zero {s a b c} (p : 0 < a) (q : a ≤ 2^s)
    (r : 0 < b) (v : b ≤ 2^s) (t : 0 < c) (w : c ≤ 2^s)
    (e : ∀ d, d ≤ s → (2^d ∣ b ↔ 2^d ∣ c)) :
    table (2^s) a b = 2^s ↔ table (2^s) a c = 2^s := by
  obtain ⟨d,k,g⟩ := period p q
  rw [g b r v,g c t w,e d k]

end F1.Finite
