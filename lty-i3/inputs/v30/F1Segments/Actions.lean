import F1Segments.Limit
import F1Segments.Segment

/-! Unbounded first-row periods suffice to build the natural-number
action of EVERY application term, without assuming the critical points
of an embedding. The source of unboundedness is F₁ totality. -/
namespace F1.Finite.Family
open Index
variable {P Q : Family} {s b k : Nat}

/-- A second nontrivial return to the same point is impossible on the
periodic orbit of the last element. -/
theorem twice {f : Nat → Nat} {x a t : Nat} (h : iter f t x = x) (lt : a ≤ t)
    (g : iter f (a+a) x = iter f a x) : iter f a x = x := by
  have e := congrArg (iter f (t-a)) g
  rw [← iter_add,← iter_add,Nat.add_assoc,Nat.add_sub_of_le lt,iter_add,
      iter_comm,h] at e
  exact e

theorem half_double {a s b : Nat} (ha0 : 0 < a) (ha : a ≤ 2^(s+1)) (hb : b ≤ s)
    (e : table (2^(s+1)) a (2^b) = 2^s)
    (q : red (2^s) (table (2^(s+1)) a (2^(b+1))) = 2^s) :
    table (2^(s+1)) a (2^(b+1)) = 2^(s+1) := by
  have p := Nat.two_pow_pos s
  have v := Nat.pow_le_pow_right (n := 2) (by decide) hb
  have up : 2^b ≤ 2^(s+1) := by rw [Nat.pow_succ]; omega
  rcases Nat.lt_or_eq_of_le ha with l|rfl
  · unfold red at q
    split at q
    · let f := fun x => table (2^(s+1)) x (a+1)
      have top : iter f (2^(s+1)) (2^(s+1)) = 2^(s+1) :=
        (iterate_row l (Nat.two_pow_pos _) (Nat.le_refl _)).trans (last _ _ ha0 ha)
      have eq : iter f (2^b+2^b) (2^(s+1)) = iter f (2^b) (2^(s+1)) := by
        rw [← Nat.mul_two,← Nat.pow_succ]
        exact (iterate_row l (Nat.two_pow_pos _) (Nat.pow_le_pow_right (by decide)
          (Nat.succ_le_succ hb))).trans (q.trans ((iterate_row l (Nat.two_pow_pos _) up).trans e).symm)
      have w := (twice top up eq).symm.trans ((iterate_row l (Nat.two_pow_pos _) up).trans e)
      rw [Nat.pow_succ] at w; omega
    · rw [Nat.pow_succ] at q ⊢; omega
  · rw [table_top] at e
    rw [table_top,Nat.pow_succ,e,Nat.pow_succ]

theorem successor (e : (P ⊳ basis b).Exact s) : (P ⊳ basis (b+1)).Z (s+1) := by
  have bs : b ≤ s := by
    apply Classical.byContradiction; intro h
    exact e.2 (infl _ ((threshold (basis_exact b) _).mpr (by omega)))
  have x := half e
  rw [app_val,basis_val (by omega : b ≤ s+1)] at x
  have a : (P ⊳ basis (b+1)).Z s := by
    obtain ⟨d,_,g⟩ := zero_test P s
    have p := (threshold (basis_exact b) _).mp ((g _).mp e.1)
    exact (g _).mpr ((threshold (basis_exact _) _).mpr (by omega))
  have q := ((P ⊳ basis (b+1)).down_eq s).trans a
  unfold Z
  rw [app_val,basis_val (Nat.succ_le_succ bs)] at q ⊢
  exact half_double (P.get _).pos (P.get _).cap bs x q

/-- Supply of unsaturated queries, before defining any infinite action. -/
def Unbounded := ∀ b, ∃ s, b < s ∧ table (2^s) 1 (2^b) ≠ 2^s

theorem acts (U : Unbounded) (p : Term) (b) : ∃ s, (eval p ⊳ basis b).Exact s := by
  induction p generalizing b with
  | j =>
    obtain ⟨s,l,h⟩ := U b
    apply exact_of_nonzero (s := s)
    unfold Z; rw [app_val,basis_val (Nat.le_of_lt l)]
    exact h
  | app p q a c =>
    obtain ⟨d,qd⟩ := c b
    obtain ⟨t,pt⟩ := a d
    apply exact_of_nonzero (s := t+1)
    intro z
    have w : (eval p ⊳ (eval q ⊳ basis b)).Z (t+1) := by
      rw [Rows.ld]
      obtain ⟨n,_,g⟩ := zero_test (eval p ⊳ eval q) (t+1)
      exact (g _).mpr (infl _ ((g _).mp z))
    exact pt.2 ((level_iff _ qd _).mp w)

theorem sharp (U : Unbounded) (p : Term) : ∃ k, (eval p).Exact k := by
  cases p with
  | j => exact ⟨0,basis_exact 0⟩
  | app p q =>
    obtain ⟨d,h⟩ := sharp U q
    obtain ⟨t,g⟩ := acts U p d
    exact ⟨t,(level_iff _ h _).mpr g.1,fun e => g.2 ((level_iff _ h _).mp e)⟩

noncomputable def cp (U : Unbounded) (p : Term) := Classical.choose (sharp U p)
noncomputable def action (U : Unbounded) (p : Term) (b) := Classical.choose (acts U p b)
theorem cp_spec (U : Unbounded) (p : Term) : (eval p).Exact (cp U p) := Classical.choose_spec _
theorem act_spec (U : Unbounded) (p : Term) (b) : (eval p ⊳ basis b).Exact (action U p b) :=
  Classical.choose_spec _

theorem cp_app (U : Unbounded) (p q) : cp U (p ◃ q) = action U p (cp U q) := by
  have w := cp_spec U (p ◃ q)
  have h := cp_spec U q
  exact exact_unique ⟨(level_iff (eval p) h _).mp w.1,fun e => w.2 ((level_iff _ h _).mpr e)⟩
    (act_spec U p _)

theorem strict (U : Unbounded) (p : Term) {a b} (h : a < b) :
    action U p a < action U p b := by
  apply steps_lt (X := Nat) (a := action U p)
    ⟨Nat.lt_irrefl,fun x y => Nat.lt_trans x y,Nat.lt_trichotomy⟩ _ h
  intro k
  exact (threshold (act_spec U p (k+1)) _).mp (successor (act_spec U p k))

theorem up (U : Unbounded) (p : Term) (b) : b ≤ action U p b :=
  (threshold (act_spec U p b) _).mp (infl _ (basis_exact b).1)

theorem move (U : Unbounded) (p : Term) : cp U p < action U p (cp U p) := by
  let k := cp U p
  have hk : (eval p).Exact k := cp_spec U p
  have e := (threshold (act_spec U p k) (k+1)).mp
  apply e
  have t : (eval p ⊳ basis k).Z k := infl _ (basis_exact _).1
  have q := ((eval p ⊳ basis k).down_eq k).trans t
  have l : 2^k < 2^(k+1) := by have := Nat.two_pow_pos k; rw [Nat.pow_succ]; omega
  have w : 2^k < table (2^(k+1)) (2^k) (2^k) :=
    (table_bound (Nat.le_of_lt l) (Nat.two_pow_pos _) (Nat.le_of_lt l)).2.2 l
  change (eval p ⊳ basis k).Z (k+1)
  unfold Z
  rw [app_val,half hk,basis_val (Nat.le_succ _)] at q ⊢
  unfold red at q; rw [ite_eq_right (Nat.not_le.mpr w)] at q
  rw [Nat.pow_succ] at q ⊢; omega

theorem cut_test {x : Nat} {p q : Term} (U : Unbounded)
    (h : (eval p).get (x+1) = (eval q).get (x+1)) {y} (l : y ≤ x+1) :
    y ≤ cp U p ↔ y ≤ cp U q := by
  rw [← threshold (cp_spec U p),← threshold (cp_spec U q),z_iff,z_iff,down_same h l]

theorem separated {x : Nat} {p q : Term} (U : Unbounded)
    (h : (eval p).get (x+1) = (eval q).get (x+1)) (a : ¬ x < cp U p) :
    cp U p = cp U q := by
  have b := (cut_test U h (show cp U p ≤ x+1 by omega)).mp (Nat.le_refl _)
  have c : ¬ cp U p + 1 ≤ cp U q := fun w => Nat.lt_irrefl _ ((cut_test U h (by omega)).mpr w)
  omega

noncomputable def natural (U : Unbounded) : Trace Nat where
  order := ⟨Nat.lt_irrefl,fun x y => Nat.lt_trans x y,Nat.lt_trichotomy⟩
  crit := cp U
  act := action U
  appCrit := cp_app U
  increasing p _ _ l := strict U p l
  infl p x := Nat.not_lt.mpr (up U p x)
  moves := move U
  same x p q := (eval p).get (x+1) = (eval q).get (x+1)
  equiv _ := ⟨fun _ => rfl, Eq.symm, Eq.trans⟩
  congr := by
    intro x a b c d p q
    change Index.ap ((eval a).get _) ((eval c).get _) = Index.ap ((eval b).get _) ((eval d).get _)
    rw [p,q]
  dist := by
    intro x a b c
    exact Index.LD ((eval a).get _) ((eval b).get _) ((eval c).get _)
  unit := by
    intro x a h b
    change ap ((eval a).get (x+1)) ((eval b).get (x+1)) = _
    rw [z_iff.mp ((threshold (cp_spec U a) (x+1)).mpr h),Iap]
  detect h := cut_test U h (Nat.le_refl _)
  separate h l := separated U h l
  escape x := ⟨2^(x+1),Nat.two_pow_pos _,(threshold (cp_spec U _) _).mp (basis_exact (x+1)).1⟩

theorem gamma_value (U : Unbounded) (b) : (natural U).gamma b = b :=
  exact_unique (cp_spec U _) (basis_exact _)

theorem index_value (U : Unbounded) (p) : (natural U).index p = cp U p :=
  (gamma_value U _).symm.trans ((natural U).index_spec p)

theorem action_value (U : Unbounded) (i b) :
    (natural U).K i b = action U (right i) b := by
  have e := (natural U).K_spec i b
  rw [gamma_value,gamma_value] at e
  exact e

theorem first_value (U : Unbounded) (i b) :
    First i b (action U (right i) b + 1) := by
  rw [← action_value]; exact (natural U).first _ _

theorem zero_before (U : Unbounded) (p : Term) {b} (p0 : b < cp U p) :
    action U p b = b := by
  have q := z_iff.mp ((threshold (cp_spec U p) (b+1)).mpr p0)
  have e := act_spec U p b
  have lo := up U p b
  have hi : ¬ b+1 ≤ action U p b := by
    rw [← threshold e,z_iff]
    change ¬ ap ((eval p).get (b+1)) ((basis b).get (b+1)) = _
    rw [q,Iap,← z_iff]
    exact (basis_exact b).2
  omega

theorem commute (U : Unbounded) (p q : Term) (b : Nat) :
    action U (p ◃ q) (action U p b) = action U p (action U q b) := by
  let t := left (2^b)
  have eq : cp U t = b := exact_unique (cp_spec U t) (basis_exact _)
  have r := (natural U).ld_crit p q t
  change cp U (p ◃ (q ◃ t)) = cp U ((p ◃ q) ◃ (p ◃ t)) at r
  simp only [cp_app,eq] at r
  exact r.symm

/-- No infinite descent on the *numbered positions*. This property alone
does not quantify over the intervening ordinals in Seg(m). -/
theorem no_path (U : Unbounded) {i b v} (r : Run i b v) (ξ : Nat → Nat)
    (hi : 0 < i) (small : ξ i ≤ b) (falls : ∀ n, ξ (n+1) < action U (right n) (ξ n)) : False := by
  induction r with
  | done i =>
    have l : i ≤ cp U (right i) :=
      Nat.le_trans ((natural U).c_ge i) (Nat.le_of_eq (index_value U (right i)))
    have f := falls i
    rw [zero_before U _ (by omega : ξ i < cp U (right i))] at f
    omega
  | @step i b z out p q _ ih =>
    have h := first_unique q (first_value U i b)
    have a := falls i
    have e : action U (right i) (ξ i) ≤ action U (right i) b := by
      rcases Nat.lt_or_eq_of_le small with l|l
      · exact Nat.le_of_lt (strict _ _ l)
      · rw [l]; exact Nat.le_refl _
    exact ih (by omega) (by omega)

theorem no_descent (tot : Total) (m : Nat) :
    let T := natural (unbounded_first_row tot)
    NoDesc T.kappa T.jmap m := by
  intro T ξ h
  obtain ⟨v,r⟩ := arbitrary_start tot 1 (ξ 1)
  exact no_path (unbounded_first_row tot) r ξ (by decide) (Nat.le_refl _) (fun n => (h n).2)

theorem total_iff_numbered :
    Total ↔ ∃ T : Trace Nat, (∀ n, T.gamma n = n) ∧ ∀ m, NoDesc T.kappa T.jmap m := by
  constructor
  · intro f
    exact ⟨natural (unbounded_first_row f),gamma_value _,no_descent f⟩
  · rintro ⟨T,_,seg⟩ x
    exact T.segment_halts (seg (x+1)) (Nat.lt_succ_self x)

end F1.Finite.Family
