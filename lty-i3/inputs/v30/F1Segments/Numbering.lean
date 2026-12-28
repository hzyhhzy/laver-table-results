import F1Segments.Trace

namespace F1
open Term
universe u

theorem steps_lt {X : Type u} [LT X] (L : Linear X) {a : Nat → X}
    (step : ∀ i, a i < a (i+1)) {i j : Nat} (h : i < j) : a i < a j := by
  induction j with
  | zero => omega
  | succ j ih =>
    rcases Nat.lt_or_eq_of_le (show i ≤ j by omega) with q | q
    · exact L.trans (ih q) (step j)
    · subst j; apply step

namespace Trace
variable {X : Type u} [LT X] (T : Trace X)

theorem strict {b c : Nat} (h : b < c) : T.gamma b < T.gamma c :=
  steps_lt (a := T.gamma) T.order (fun n => T.advance (T.layer n)) h

theorem reflect {b c : Nat} (h : T.gamma b < T.gamma c) : b < c := by
  rcases Nat.lt_trichotomy b c with p | p | p
  · exact p
  · subst c; exact (T.order.irrefl _ h).elim
  · exact (T.order.asymm h (T.strict p)).elim

theorem inj {b c : Nat} (e : T.gamma b = T.gamma c) : b = c := by
  rcases Nat.lt_trichotomy b c with p | p | p
  · have h := T.strict p; rw [e] at h; exact (T.order.irrefl _ h).elim
  · exact p
  · have h := T.strict p; rw [e] at h; exact (T.order.irrefl _ h).elim

/-- The only use of eventual identity at a fixed cut. -/
theorem unbounded (x : X) : ∃ n, x < T.gamma n := by
  obtain ⟨i,p,h⟩ := T.escape x
  exact ⟨i,T.order.trans h ((T.layer i).lower i p Nat.lt_two_pow_self)⟩

theorem numberAux (p : Term) (n : Nat) (h : ¬ T.gamma n < T.crit p) :
    ∃ b, T.gamma b = T.crit p := by
  induction n with
  | zero =>
    exact ⟨0,((T.order.tri _ _).resolve_left h).resolve_right (T.first_crit p)⟩
  | succ n ih =>
    by_cases h' : T.gamma n < T.crit p
    · exact ⟨n+1,((T.order.tri _ _).resolve_left h).resolve_right (T.gap (T.layer n) p h')⟩
    · exact ih h'

theorem number (p : Term) : ∃ b, T.gamma b = T.crit p := by
  obtain ⟨n,h⟩ := T.unbounded (T.crit p)
  exact T.numberAux p n (T.order.asymm h)

noncomputable def index (p : Term) := Classical.choose (T.number p)
theorem index_spec (p : Term) : T.gamma (T.index p) = T.crit p :=
  Classical.choose_spec (T.number p)

noncomputable def K (i b : Nat) := T.index (right i ◃ left (2^b))
noncomputable def c (n : Nat) := T.index (right n)
def kappa (n : Nat) := T.crit (right n)
def jmap (i : Nat) := T.act (right i)

theorem K_spec (i b : Nat) : T.gamma (T.K i b) = T.jmap i (T.gamma b) := by
  unfold K; rw [T.index_spec,T.appCrit]; rfl

theorem c_spec (i : Nat) : T.gamma (T.c i) = T.kappa i := T.index_spec _
theorem c_zero : T.c 0 = 0 := T.inj (T.c_spec 0)
theorem c_succ (i : Nat) : T.c (i+1) = T.K 0 (T.c i) := by
  apply T.inj; rw [T.c_spec,T.K_spec,T.c_spec]; exact T.appCrit _ _

theorem K_infl (i b : Nat) : b ≤ T.K i b := by
  apply Nat.le_of_not_lt; intro h
  have d := T.strict h
  rw [T.K_spec] at d
  exact T.infl _ _ d

theorem K_mono (i : Nat) {a b : Nat} (p : a < b) : T.K i a < T.K i b := by
  apply T.reflect; rw [T.K_spec,T.K_spec]; exact T.increasing _ (T.strict p)

theorem c_lt (n : Nat) : T.c n < T.c (n+1) := by
  induction n with
  | zero =>
    apply T.reflect; rw [T.c_spec,T.c_spec]
    change T.crit j < T.crit (j ◃ j)
    rw [T.appCrit]; exact T.moves _
  | succ n ih =>
    have := T.K_mono 0 ih
    rw [← T.c_succ, ← T.c_succ] at this
    exact this

theorem c_ge (n : Nat) : n ≤ T.c n := by
  induction n with
  | zero => omega
  | succ n ih => have := T.c_lt n; omega

theorem right_row {z : Nat} {x : X} (h : x < T.gamma z) (i : Nat) :
    T.same x (right i) (left (row z i)) := by
  induction i with
  | zero => exact (T.equiv x).refl _
  | succ i ih =>
    have v := row_bound z i
    exact (T.equiv x).trans (T.congr ((T.equiv x).refl j) ih)
      (T.mul h (by decide : 0 < 1) (Nat.two_pow_pos _) v.1 v.2)

theorem query {z b : Nat} {x : X} (h : x < T.gamma z) (hb : b ≤ z) (i : Nat) :
    T.same x (right i ◃ left (2^b)) (left (table (2^z) (row z i) (2^b))) := by
  have v := row_bound z i
  exact (T.equiv x).trans (T.congr (T.right_row h i) ((T.equiv x).refl _))
    (T.mul h v.1 v.2 (Nat.two_pow_pos _) (Nat.pow_le_pow_right (by decide) hb))

/-- Sharp threshold, including the saturated case z=b. -/
theorem hit_iff {b z : Nat} (hb : b ≤ z) (i : Nat) :
    hit i b z = true ↔ T.K i b < z := by
  let t := table (2^z) (row z i) (2^b)
  let p := right i ◃ left (2^b)
  have ep : T.gamma (T.K i b) = T.crit p := T.index_spec _
  have v := row_bound z i
  have d := table_bound v.2 (Nat.two_pow_pos b) (Nat.pow_le_pow_right (by decide) hb)
  change (t != 2^z) = true ↔ _
  rw [bne_iff_ne]
  constructor
  · intro h
    have l := (T.layer z).lower t d.1 (Nat.lt_of_le_of_ne d.2.1 h)
    have e : T.crit (left t) = T.crit p :=
      T.separate ((T.equiv _).symm (T.query l hb i)) (T.order.irrefl _)
    apply T.reflect
    rw [ep,← e]; exact l
  · intro h he
    have l := T.strict h
    rw [ep] at l
    have e : T.crit p = T.crit (left t) := T.separate (T.query l hb i) (T.order.irrefl _)
    rw [he] at e
    rw [e] at l; exact T.order.irrefl _ l

theorem first (i b : Nat) : First i b (T.K i b + 1) := by
  have p := T.K_infl i b
  refine ⟨by omega, (T.hit_iff (by omega) i).mpr (by omega), ?_⟩
  intro t ht hu
  cases e : hit i b t with
  | false => rfl
  | true => have := (T.hit_iff ht i).mp e; omega

theorem search_eq {i b z : Nat} (hz : First i b z) : z = T.K i b + 1 :=
  first_unique hz (T.first i b)

end Trace
end F1
