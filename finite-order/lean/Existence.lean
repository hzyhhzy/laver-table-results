import LaverLowerBounds.FinitePeriods

/-! Existence of a classical Laver table at *every* binary size.
The proof uses the row recurrence in descending order. It does not assume
anything about unboundedness, even in the standard model. -/
set_option autoImplicit false
namespace LaverConstruction
open LaverLowerBounds
variable {d : Nat} {T : FiniteTable d} {l a : Nat}

abbrev Rows := Nat → Nat → Nat

/-- Row 0 and all rows strictly above l are in place. -/
structure Segment (T : FiniteTable d) (l : Nat) (f : Rows) : Prop where
  identity : ∀ b, f 0 b = b % (d*2)
  small : ∀ x, x < d*2 → (x = 0 ∨ l < x) → ∀ b, f x b < d*2
  grow : ∀ x, x < d*2 → (x = 0 ∨ l < x) → ∀ b, f x b = 0 ∨ x < f x b
  proj : ∀ x, x < d*2 → (x = 0 ∨ l < x) → ∀ b, f x b % d = T.mul x b
  initial : ∀ x, x < d*2 → (x = 0 ∨ l < x) → f x 0 = 0
  rule : ∀ x, x < d*2 → l < x → ∀ b, f x (b+1) = f (f x b) (x+1)

theorem start (T : FiniteTable d) (top : d*2 ≤ l+1) :
    ∃ f, Segment T l f := by
  have pos := T.positive
  refine ⟨fun _ b => b % (d*2),fun _ => rfl,fun _ _ _ _ => Nat.mod_lt _ (by omega),
    ?_,?_,fun _ _ _ => Nat.zero_mod _,?_⟩
  · intro x hx v b; omega
  · intro x hx v b
    have e : x = 0 := by omega
    rw [e,T.zero_mul,Nat.mod_mod_of_dvd _ (Nat.dvd_mul_right _ _)]
  · intro x hx h; omega

def loop (f : Rows) (a : Nat) : Nat → Nat
  | 0 => 0
  | b+1 => f (loop f a b) (a+1)

theorem next {f : Rows} (s : Segment T a f) (ha : a < d*2) (b : Nat) :
    loop f a b < d*2 ∧ (loop f a b = 0 ∨ a < loop f a b) ∧
      loop f a b % d = T.mul a b := by
  induction b with
  | zero =>
    exact ⟨by rw [loop];omega, Or.inl rfl,by rw [loop,Nat.zero_mod,T.mul_zero]⟩
  | succ b ih =>
    rw [loop]
    refine ⟨s.small _ ih.1 ih.2.1 _,?_,?_⟩
    · rcases ih.2.1 with e|h
      · rw [e,s.identity]
        by_cases last : a+1 = d*2
        · exact .inl (by rw [last,Nat.mod_self])
        exact .inr (by rw [Nat.mod_eq_of_lt (show a+1<d*2 by omega)];omega)
      · rcases s.grow _ ih.1 ih.2.1 (a+1) with e|u
        · exact .inl e
        exact .inr (Nat.lt_trans h u)
    rw [s.proj _ ih.1 ih.2.1,T.row_recurrence a b,←T.mul_mod_left (loop f a b),ih.2.2]

theorem step {f : Rows} (s : Segment T (l+1) f) (ha : l+1 < d*2) :
    ∃ F, Segment T l F := by
  let a := l+1
  let F : Rows := fun x => if x = a then loop f a else f x
  have e (x) (v : x = 0 ∨ a < x) : F x = f x := if_neg (by omega)
  have eq : F a = loop f a := if_pos rfl
  refine ⟨F,?_,?_,?_,?_,?_,?_⟩
  · intro b;rw [e _ (.inl rfl),s.identity]
  · intro x hx v b
    by_cases t : x = a
    · rw [t,eq];exact (next s ha _).1
    have u : x = 0 ∨ a < x := by omega
    rw [e _ u];exact s.small _ hx u _
  · intro x hx v b
    by_cases t : x = a
    · rw [t,eq];exact (next s ha _).2.1
    have u : x = 0 ∨ a < x := by omega
    rw [e _ u];exact s.grow _ hx u _
  · intro x hx v b
    by_cases t : x = a
    · rw [t,eq];exact (next s ha _).2.2
    have u : x = 0 ∨ a < x := by omega
    rw [e _ u];exact s.proj _ hx u _
  · intro x hx v
    by_cases t : x = a
    · rw [t,eq];rfl
    have u : x = 0 ∨ a < x := by omega
    rw [e _ u];exact s.initial _ hx u
  · intro x hx v b
    by_cases t : x = a
    · rw [t,eq,e _ (next s ha b).2.1];rfl
    have u : a < x := by omega
    have w : f x b = 0 ∨ a < f x b := by
      have := s.grow _ hx (.inr u) b
      omega
    rw [e _ (.inr u),e _ w,s.rule _ hx u]

theorem fill (T : FiniteTable d) (l : Nat) : ∃ f, Segment T l f := by
  suffices h : ∀ k u, d*2-u = k → ∃ f, Segment T u f from h _ _ rfl
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro u h
    by_cases v : d*2 ≤ u+1
    · exact start T v
    obtain ⟨_,s⟩ := ih (d*2-(u+1)) (by omega) (u+1) rfl
    exact step s (by omega)

variable {f : Rows}
namespace Segment
variable (s : Segment T 0 f)
include s
theorem lt (ha : a < d*2) (b) : f a b < d*2 := s.small _ ha (by omega) b
theorem grow' (ha : a < d*2) (b) : f a b = 0 ∨ a < f a b :=
  s.grow _ ha (by omega) b
theorem zero (ha : a < d*2) : f a 0 = 0 := s.initial _ ha (by omega)

theorem one (ha : a < d*2) : f a 1 = (a+1) % (d*2) := by
  by_cases h : a = 0
  · rw [h,s.identity]
  rw [s.rule _ ha (by omega) 0,s.zero ha,s.identity]

theorem succ (ha : a < d*2) (b) : f a (b+1) = f (f a b) (a+1) := by
  by_cases h : a = 0
  · rw [h,s.identity,s.identity,s.one (Nat.mod_lt b (by omega)),Nat.mod_add_mod]
  exact s.rule _ ha (by omega) _

theorem periodic (ha : a < d*2) {p : Nat} (h : f a p = 0) (b) :
    f a (p+b) = f a b := by
  induction b with
  | zero => rw [Nat.add_zero,h,s.zero ha]
  | succ b ih => rw [Nat.add_succ,s.succ ha (p+b),s.succ ha b,ih]

/-- At the first projected zero the new row has reached either 0 or d.
In the second case it is forced to reach zero after one more old period. -/
theorem twice (ha : a < d*2) {p} (h : T.FirstZero a p) : f a (p+p) = 0 := by
  have proj (b) : f a b % d = T.mul a b := s.proj _ ha (by omega) b
  have lim (b) (e : T.mul a b = 0) : f a b = 0 ∨ f a b = d :=
    FiniteTable.multiple_below_twice (s.lt ha b) ((proj b).trans e)
  rcases lim p h.2.1 with z|hi
  · rw [s.periodic ha z,z]
  rcases lim (p+p) ((T.periodic_of_zero h.2.1 p).trans h.2.1) with z|last
  · exact z
  have pos := T.positive
  have inc : ∀ i, i ≤ p → d+i ≤ f a (p+i) := by
    intro i
    induction i with
    | zero => intro _;rw [Nat.add_zero,Nat.add_zero,hi];exact Nat.le_refl _
    | succ i ih =>
      intro le
      have nz : f a (p+(i+1)) ≠ 0 := by
        intro eq
        by_cases lt : i+1 < p
        · have bad := proj (p+(i+1))
          rw [eq,Nat.zero_mod,T.periodic_of_zero h.2.1] at bad
          exact h.2.2 _ (by omega) lt bad.symm
        rw [show i+1 = p by omega,last] at eq
        omega
      rw [Nat.add_succ p,s.succ ha (p+i)] at nz ⊢
      have rise := (s.grow' (s.lt ha (p+i)) (a+1)).resolve_left nz
      have low := ih (by omega)
      omega
  have bad := inc p (Nat.le_refl _)
  have := h.1
  omega

theorem wrap (ha : a < d*2) (b) : f a (b%(d*2)) = f a b := by
  obtain ⟨p,h⟩ := T.exists_firstZero a
  obtain ⟨k,e⟩ := T.firstZero_dvd_size h
  have mult (u v) : f a ((p+p)*u+v) = f a v := by
    induction u with
    | zero => simp
    | succ u ih =>
      rw [Nat.mul_succ,show (p+p)*u+(p+p)+v = p+p+((p+p)*u+v) by omega,
        s.periodic ha (s.twice ha h),ih]
  have eq : d*2 = (p+p)*k := by rw [Nat.add_mul,←e]; omega
  have eq' : d*2*(b/(d*2)) + b%(d*2) = b := Nat.div_add_mod b (d*2)
  rw [show d*2*(b/(d*2)) = (p+p)*(k*(b/(d*2))) by rw [←Nat.mul_assoc,←eq]] at eq'
  exact (mult _ _).symm.trans (congrArg (f a) eq')

omit s in
private theorem descend {P : Nat → Prop} (z : P 0)
    (step : ∀ a, 0 < a → a < d → (∀ b, b < d → (b = 0 ∨ a < b) → P b) → P a) :
    ∀ a, a < d → P a := by
  suffices h : ∀ k a, d - a = k → a < d → P a from fun a ha => h _ _ rfl ha
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro a e ha
    by_cases t : a = 0
    · exact t.symm ▸ z
    apply step a (by omega) ha
    rintro b hb (rfl|g)
    · exact z
    exact ih (d-b) (by omega) b rfl hb

/-- Descend in each of the first two arguments, ascend in the last. -/
theorem ld : ∀ a, a < d*2 → ∀ b, b < d*2 → ∀ c,
    f a (f b c) = f (f a b) (f a c) := by
  apply descend
  · intro b hb c
    rw [s.identity,s.identity,s.identity,Nat.mod_eq_of_lt hb,s.wrap hb,
      Nat.mod_eq_of_lt (s.lt hb c)]
  intro a _ ha ia
  apply descend
  · intro c
    rw [s.identity,s.wrap ha,s.zero ha,s.identity,Nat.mod_eq_of_lt (s.lt ha c)]
  intro b _ hb ib c
  induction c with
  | zero => rw [s.zero hb,s.zero ha,s.zero (s.lt ha b)]
  | succ c ih =>
    rw [s.succ hb c,ib _ (s.lt hb c) (s.grow' hb c),ih,s.succ ha b,
      ←ia _ (s.lt ha b) (s.grow' ha b) _ (s.lt ha c),←s.succ ha c]

def finish : FiniteTable (d*2) where
  positive := by have := T.positive;omega
  op a b := ⟨f a.val b.val,s.lt a.isLt b.val⟩
  left_distrib a b c := Fin.ext (s.ld _ a.isLt _ b.isLt _)
  right_one a := Fin.ext ((s.wrap a.isLt 1).trans (s.one a.isLt))
end Segment

theorem exists_table (m : Nat) : Nonempty (FiniteTable (2^m)) := by
  induction m with
  | zero =>
    rw [Nat.pow_zero]
    exact ⟨{ positive := by decide
             op := fun _ _ => ⟨0,by decide⟩
             left_distrib := fun _ _ _ => rfl
             right_one := fun _ => Fin.ext (Nat.mod_one _).symm }⟩
  | succ m ih =>
    obtain ⟨T⟩ := ih
    obtain ⟨f,s⟩ := fill T 0
    rw [Nat.pow_succ]
    exact ⟨s.finish⟩

noncomputable def family : FiniteTable.BinaryFamily :=
  fun m => Classical.choice (exists_table m)

#print axioms exists_table
end LaverConstruction
