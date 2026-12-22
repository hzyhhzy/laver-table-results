import CertShared

/-! # One diagonal step pays for expanding a shared proof into a tree -/
set_option autoImplicit false
namespace Q5Bounds.Q5.Lower.Two
open Hierarchy
open private viable major profile stepOK iterViable repeated diagonal comp
  cascade_le reflMajor round_one round from Two.Tower

/-- Related inputs are compared even when they differ. The two functions
also have to be expansive on admissible arguments. -/
private def relates : (i : Nat) → Obj i → Obj i → Prop
  | 0, a, b => Nat.le a b
  | i+1, a, b => viable i a ∧ viable i b ∧
      ∀ x y : Obj i, relates i x y → relates i (a x) (b y)

private theorem upRight {i} {f g h : Obj (i+1)} (p : relates (i+1) f g)
    (r : viable i h) (q : major i g h) : relates (i+1) f h := by
  induction i with
  | zero =>
    exact ⟨p.1,r,fun x y e => Nat.le_trans (p.2.2 x y e) (q y)⟩
  | succ i ih =>
    refine ⟨p.1,r,?_⟩
    intro x y he
    exact ih (p.2.2 x y he) (r _ he.2.1).1 (q _ he.2.1)

private theorem related_iter {i} {f g : Obj (i+1)}
    (b : relates (i+1) f g) {k l : Nat} (lt : k ≤ l) :
    relates (i+1) ((f : Obj i → Obj i)^[k]) ((g : Obj i → Obj i)^[l]) := by
  have c (m : Nat) :
      relates (i+1) ((f : Obj i → Obj i)^[m]) ((g : Obj i → Obj i)^[m]) := by
    induction m with
    | zero => exact ⟨(iterViable b.1 0).1,(iterViable b.2.1 0).1,fun _ _ h => h⟩
    | succ m ih =>
      refine ⟨(iterViable b.1 _).1,(iterViable b.2.1 _).1,?_⟩
      intro x y e
      erw [Function.iterate_succ_apply',Function.iterate_succ_apply']
      exact b.2.2 _ _ (ih.2.2 x y e)
  induction l,lt using Nat.le_induction with
  | base => exact c k
  | succ l _ ih =>
    apply upRight ih (iterViable b.2.1 _).1
    cases i with
    | zero =>
      intro x
      erw [Function.iterate_succ_apply']
      exact b.2.1 _
    | succ i =>
      intro x hx
      erw [Function.iterate_succ_apply']
      exact (b.2.1 _ ((iterViable b.2.1 l).1 x hx).1).2

private theorem diagonal_rel {i} {u v : Nat → Obj (i+1)}
    (h : ∀ k l, k ≤ l → relates (i+1) (u k) (v l)) :
    relates (i+1) (diag i u) (diag i v) := by
  induction i with
  | zero =>
    exact ⟨diagonal fun k => (h k k le_rfl).1,diagonal fun k => (h k k le_rfl).2.1,
      fun x y p => (h x y p).2.2 _ _ p⟩
  | succ i ih =>
    refine ⟨diagonal fun k => (h k k le_rfl).1,diagonal fun k => (h k k le_rfl).2.1,?_⟩
    intro x y p
    exact ih (u:=fun k => u k x) (v:=fun k => v k y) fun k l b => (h k l b).2.2 _ _ p

private theorem step_rel (i : Nat) : relates (i+2) (step i) (step i) := by
  refine ⟨stepOK i,stepOK i,?_⟩
  intro f g e
  exact diagonal_rel (u:=fun k => (f : Obj i → Obj i)^[k+1])
    (v:=fun k => (g : Obj i → Obj i)^[k+1]) fun _ _ t => related_iter e (Nat.succ_le_succ t)

private theorem final_rel {i : Nat} {a b : Obj (i+2)} (r : relates (i+2) a b) :
    relates 1 (cascade i a) (cascade i b) := by
  induction i with
  | zero =>
    exact r.2.2 Nat.succ Nat.succ ⟨fun _ => Nat.le_succ _,fun _ => Nat.le_succ _,
      fun _ _ h => Nat.succ_le_succ h⟩
  | succ i ih => exact ih (r.2.2 _ _ (step_rel i))

theorem mono_level (i : Nat) : Monotone (level i) :=
  fun x y p => (final_rel (step_rel i)).2.2 x y p


private theorem cascade_diag (i x : Nat) (u : Nat → Obj (i+2)) :
    cascade i (diag (i+1) u) x = cascade i (u x) x := by
  induction i with
  | zero => rfl
  | succ i ih => exact ih (fun k => u k (step i))

private theorem many_steps {i : Nat} {g : Obj (i+2)} (hg : viable (i+1) g)
    (a : Obj (i+1)) (ha : viable i a) {k l : Nat} (e : k ≤ l) :
    major i ((g : Obj (i+1) → Obj (i+1))^[k] a) ((g : Obj (i+1) → Obj (i+1))^[l] a) := by
  induction l,e using Nat.le_induction with
  | base => exact reflMajor
  | succ l _ ih =>
    erw [Function.iterate_succ_apply']
    exact comp ih (hg _ (repeated hg ha l).1).2

private theorem single_round {g : Obj 2} (hg : viable 1 g) (s : major 1 (step 0) g)
    {x : Nat} (hx : 2 ≤ x) :
    2^(cascade 0 g x) ≤ cascade 0 ((g : Obj 1 → Obj 1)^[x+1]) x := by
  have base : viable 0 Nat.succ := fun _ => Nat.le_succ _
  let a : Nat → Nat := g Nat.succ
  let b : Nat → Nat := g a
  have va : viable 0 a := (hg _ base).1
  have vb : viable 0 b := (hg _ va).1
  have lower (y : Nat) : 2*y+1 ≤ a y := (round_one y).trans (s _ base y)
  have exp (y : Nat) : 2^y ≤ b y := by
    have u (k : Nat) : 2^k ≤ a^[k+1] y := by
      induction k with
      | zero => exact (show 1 ≤ 2*y+1 by omega).trans (lower y)
      | succ k ih =>
        rw [Nat.pow_succ,Function.iterate_succ_apply']
        exact le_trans (by omega) (lower (a^[k+1] y))
    exact (u y).trans (s _ va y)
  have later : Monotone (fun k => b^[k] x) := monotone_nat_of_le_succ fun k => by
    erw [Function.iterate_succ_apply']
    exact vb _
  have z : a x ≤ b^[x] x := Nat.le_trans ((hg _ va).2 x) (later (by omega : 1 ≤ x))
  have yw : Nat.le ((2:Nat)^(a x)) (g b x) := by
    have e := s _ vb x
    change Nat.le (b^[x+1] x) (g b x) at e
    rw [Function.iterate_succ_apply'] at e
    exact (Nat.pow_le_pow_right (by decide) z).trans ((exp _).trans e)
  exact Nat.le_trans yw (many_steps hg Nat.succ base (by omega : 3 ≤ x+1) x)

private theorem amplify {i x : Nat} (hx : 2 ≤ x) {g : Obj (i+2)}
    (hg : viable (i+1) g) (s : major (i+1) (step i) g) :
    2^(cascade i g x) ≤ cascade i ((g : Obj (i+1) → Obj (i+1))^[x+1]) x := by
  induction i with
  | zero => exact single_round hg s hx
  | succ i ih =>
    let z := step i
    let a := g z
    have hz : viable (i+1) z := stepOK _
    have ha : viable (i+1) a := (hg _ hz).1
    have more := ih (g:=a) ha (hg _ hz).2
    have cmp : major (i+1) (step (i+1) a)
        ((g : Obj (i+2) → Obj (i+2))^[x+1] z) :=
      comp (s a ha) (many_steps hg z hz (by omega : 2 ≤ x+1))
    have larger := cascade_le cmp x
    erw [step,cascade_diag] at larger
    exact more.trans larger

theorem exp_level {x : Nat} (hx : 2 ≤ x) (i : Nat) :
    2^(level i x) ≤ level (i+1) x := by
  have h := amplify hx (stepOK i) reflMajor
  change _ ≤ cascade i (step (i+1) (step i)) x
  erw [step,cascade_diag]
  exact h

theorem exp_fast {x : Nat} (hx : 2 ≤ x) :
    2^(fastEpsilon x) ≤ fastEpsilon (x+1) := by
  rw [← level_eq,← level_eq]
  exact (exp_level hx x).trans (mono_level _ (Nat.le_succ x))

#print axioms mono_level
#print axioms exp_fast
end Q5Bounds.Q5.Lower.Two

namespace Q5Bounds.Shared
open Q5 Q5.Lower LaverWA0.RawEndpoint

theorem fast_budget {x k : Nat} (h : 2 ≤ x) (a : Hierarchy.fastEpsilon (x+1) < 2^k) :
    Hierarchy.fastEpsilon x < k :=
  lt_of_not_ge fun b => a.not_ge ((Nat.pow_le_pow_right (by decide) b).trans (Two.exp_fast h))

theorem fast_length {p : Matrix} {goal : Nat → Prop} {k : Nat}
    (h : Cert.Obstruction p goal) (d : Proved ZFCthreeHuge p k) :
    Two.tower 10 1 < k ∧ Hierarchy.fastEpsilon 119 < k ∧ Hierarchy.fastEpsilon 120 < 2^k := by
  have ab := length h d
  exact ⟨ab.1,fast_budget (x:=119) (by decide) ab.2,ab.2⟩

theorem shared_witness {T} {m k : Nat} (h : WitnessBound T m symbolLimit)
    {p : Matrix} (b : Bounded p) (d : Proved T p k) (c : k ≤ Hierarchy.fastEpsilon 119) :
    ∃ n < m, witnessed p n := by
  obtain ⟨r,hr⟩ := to_request d
  have l : 2^k ≤ Hierarchy.fastEpsilon 120 :=
    le_of_not_gt (fun t => c.not_gt (fast_budget (x:=119) (by decide) t))
  exact h b r (hr.le.trans (l.trans epsilon_le_limit))

theorem shared_budget_large : Two.tower 10 1 < Hierarchy.fastEpsilon 119 := by
  have step (k : Nat) : Two.tower k 1 < Two.tower (k+1) 1 := by
    rw [Two.tower]
    exact Nat.lt_two_pow_self
  rw [← Hierarchy.level_eq]
  have m : Monotone (fun i => Hierarchy.level i 119) :=
    monotone_nat_of_le_succ (fun i => Two.level_le_next i 119)
  exact (step 10).trans_le ((Two.tower_le_level (n:=119) (by decide)).trans (m (by decide : 1 ≤ 119)))

#print axioms shared_budget_large
#print axioms fast_length
#print axioms shared_witness
end Q5Bounds.Shared
