import F1Segments.Program

/-! Finite trace algebra. Only congruence, threshold detection, eventual identity at every fixed cut
and the critical point rules are used. In particular no numbering of critical
points, table isomorphism, period theorem, or total search is assumed. -/
namespace F1
universe u
structure Linear (X : Type u) [LT X] : Prop where
  irrefl : ∀ a : X, ¬ a < a
  trans : ∀ {a b c : X}, a < b → b < c → a < c
  tri : ∀ a b : X, a < b ∨ a = b ∨ b < a

namespace Linear
variable {X : Type u} [LT X] (L : Linear X)
include L

theorem lt_of_lt_of_nlt {a b c : X} (h : a < b) (q : ¬ c < b) : a < c := by
  rcases L.tri b c with p | p | p
  · exact L.trans h p
  · exact p ▸ h
  · contradiction

theorem lt_of_nlt_of_lt {a b c : X} (h : ¬ b < a) (q : b < c) : a < c := by
  rcases L.tri a b with p | p | p
  · exact L.trans p q
  · exact p.symm ▸ q
  · contradiction

theorem asymm {a b : X} (h : a < b) : ¬ b < a :=
  fun k => L.irrefl a (L.trans h k)
end Linear

inductive Term where
  | j
  | app (p q : Term)
open Term
infixr:70 " ◃ " => Term.app

/-- The input zero is unused. -/
def left : Nat → Term
  | 0 => j
  | n+1 => if n = 0 then j else left n ◃ j

@[simp] theorem left_one : left 1 = j := rfl
theorem left_next {a : Nat} (ha : 0 < a) : left (a+1) = left a ◃ j := by
  rw [left, ite_eq_right (by omega)]

def right : Nat → Term
  | 0 => j
  | i+1 => j ◃ right i

/-- Inclusive cut x. A unit at this cut has critical point strictly above x.
The last field is discharged from target descent in Membership. -/
structure Trace (X : Type u) [LT X] where
  order : Linear X
  crit : Term → X
  act : Term → X → X
  appCrit : ∀ p q, crit (p ◃ q) = act p (crit q)
  increasing : ∀ p, ∀ {x y}, x < y → act p x < act p y
  infl : ∀ p x, ¬ act p x < x
  moves : ∀ p, crit p < act p (crit p)
  same : X → Term → Term → Prop
  equiv : ∀ x, Equivalence (same x)
  congr : ∀ {x a b c d}, same x a b → same x c d → same x (a ◃ c) (b ◃ d)
  dist : ∀ x a b c, same x (a ◃ (b ◃ c)) ((a ◃ b) ◃ (a ◃ c))
  unit : ∀ {x a}, x < crit a → ∀ b, same x (a ◃ b) b
  detect : ∀ {x p q}, same x p q → (x < crit p ↔ x < crit q)
  separate : ∀ {x p q}, same x p q → ¬ x < crit p → crit p = crit q
  escape : ∀ x, ∃ i, 0 < i ∧ x < crit (left i)

namespace Trace
variable {X : Type u} [LT X] (T : Trace X)

theorem mul {x : X} {N a b : Nat} (u : x < T.crit (left N))
    (p : 0 < a) (q : a ≤ N) (r : 0 < b) (s : b ≤ N) :
    T.same x (left a ◃ left b) (left (table N a b)) := by
  rcases Nat.lt_or_eq_of_le q with h | h
  · cases b with
    | zero => omega
    | succ t =>
      by_cases ht : t = 0
      · subst t
        rw [table_one h, left_next p, left_one]
        exact (T.equiv x).refl _
      · have pos : 0 < t := by omega
        have bound := table_bound q pos (by omega : t ≤ N)
        have big := bound.2.2 h
        have h₁ := mul u p q pos (by omega)
        have h₂ := mul u bound.1 bound.2.1 (by omega : 0 < a+1) h
        rw [table_succ h pos s, left_next pos]
        refine (T.equiv x).trans (T.dist x _ _ _) ((T.equiv x).trans ?_ h₂)
        apply T.congr h₁
        rw [left_next p]
        exact (T.equiv x).refl _
  · subst a
    rw [table_top]
    exact T.unit u _
termination_by (N-a,b)
decreasing_by all_goals decreasing_tactic

theorem represent {x : X} {N : Nat} (pn : 0 < N) (u : x < T.crit (left N))
    (p : Term) : ∃ a, 0 < a ∧ a ≤ N ∧ T.same x p (left a) := by
  induction p with
  | j => exact ⟨1,by omega,pn,(T.equiv x).refl _⟩
  | app p q ihp ihq =>
    obtain ⟨a,ap,au,ea⟩ := ihp
    obtain ⟨b,bp,bu,eb⟩ := ihq
    have v := table_bound au bp bu
    exact ⟨_,v.1,v.2.1,(T.equiv x).trans (T.congr ea eb) (T.mul u ap au bp bu)⟩

theorem wrap {x : X} {N : Nat} (u : x < T.crit (left N)) {a : Nat} (p : 0 < a) :
    T.same x (left (N+a)) (left a) := by
  induction a with
  | zero => omega
  | succ a ih =>
    by_cases h : a = 0
    · subst a
      by_cases ne : N = 0
      · subst N; exact (T.equiv x).refl _
      · rw [left_next (by omega : 0 < N), left_one]
        exact T.unit u _
    · rw [← Nat.add_assoc, left_next (by omega : 0 < N+a), left_next (by omega : 0 < a)]
      exact T.congr (ih (by omega)) ((T.equiv x).refl _)

def gamma (n : Nat) := T.crit (left (2^n))

structure Layer (n : Nat) : Prop where
  lower : ∀ a, 0 < a → a < 2^n → T.crit (left a) < T.gamma n
  shifts : ∀ p, ¬ T.gamma n < T.crit p → T.gamma n < T.act p (T.gamma n)

theorem first_crit (p : Term) : ¬ T.crit p < T.crit j := by
  induction p with
  | j => exact T.order.irrefl _
  | app a b _ ih =>
    rw [T.appCrit]
    intro h
    exact ih (T.order.lt_of_nlt_of_lt (T.infl a _) h)

theorem base : T.Layer 0 := by
  constructor
  · intro a h k; simp at k; omega
  · intro p hp
    change ¬ T.crit j < T.crit p at hp
    have e : T.crit p = T.crit j := ((T.order.tri _ _).resolve_left (T.first_crit p)).resolve_right hp
    change T.crit j < T.act p (T.crit j)
    rw [← e]; exact T.moves _

theorem middle {n : Nat} (H : T.Layer n) {a : Nat} (p : 0 < a) (q : a < 2^n) :
    T.crit (left (2^n+a)) < T.gamma n := by
  have small := H.lower a p q
  have e := T.separate ((T.equiv _).symm (T.wrap small p)) (T.order.irrefl _)
  exact e ▸ small

/-- The key doubling calculation. At the inclusive cut γₙ every intermediate
row moves γₙ. Left distributivity then makes the second input 2^n+1
indistinguishable from 1 in that row. -/
theorem double_mul {n : Nat} (H : T.Layer n) {a : Nat} (p : 0 < a) (q : a ≤ 2^n) :
    T.same (T.gamma n) (left (2^n) ◃ left a) (left (2^n+a)) := by
  have nn := Nat.two_pow_pos n
  induction a with
  | zero => omega
  | succ a ih =>
    by_cases h : a = 0
    · subst a; rw [left_one, left_next nn]
      exact (T.equiv _).refl _
    have pos : 0 < a := by omega
    have sm := T.middle H pos (by omega)
    have above : T.gamma n < T.crit (left (2^n+a) ◃ left (2^n)) := by
      rw [T.appCrit]; exact H.shifts _ (T.order.asymm sm)
    rw [← Nat.add_assoc, left_next (by omega : 0 < 2^n+a), left_next pos]
    have E := T.equiv (T.gamma n)
    refine E.trans (T.dist _ _ _ _) ?_
    refine E.trans (T.congr (ih pos (by omega)) (E.refl _)) ?_
    refine E.trans (T.dist _ _ _ _) ?_
    exact T.unit above _

theorem advance {n : Nat} (H : T.Layer n) : T.gamma n < T.gamma (n+1) := by
  have e := T.double_mul H (Nat.two_pow_pos n) (Nat.le_refl _)
  have h := (T.detect e).mp (by rw [T.appCrit]; exact T.moves _)
  unfold gamma at *
  rw [Nat.pow_succ, Nat.mul_two]
  exact h

theorem block {n : Nat} (H : T.Layer n) (a : Nat) (p : 0 < a) (q : a < 2^(n+1)) :
    ¬ T.gamma n < T.crit (left a) := by
  rw [Nat.pow_succ, Nat.mul_two] at q
  rcases Nat.lt_trichotomy a (2^n) with h | h | h
  · exact T.order.asymm (H.lower a p h)
  · subst a; exact T.order.irrefl _
  · have t := T.middle H (by omega : 0 < a-2^n) (by omega)
    rw [show 2^n+(a-2^n) = a by omega] at t
    exact T.order.asymm t

theorem gap {n : Nat} (H : T.Layer n) (p : Term) (h : T.gamma n < T.crit p) :
    ¬ T.crit p < T.gamma (n+1) := by
  intro u
  obtain ⟨a,ap,au,ea⟩ := T.represent (Nat.two_pow_pos (n+1)) u p
  have e := T.separate ea (T.order.irrefl _)
  rcases Nat.lt_or_eq_of_le au with ha | ha
  · exact T.block H a ap ha (e ▸ h)
  · subst a; exact (T.order.irrefl _) (show T.crit p < T.crit p from
      T.order.lt_of_lt_of_nlt u (by unfold gamma; rw [e]; exact T.order.irrefl _))

theorem layer (n : Nat) : T.Layer n := by
  induction n with
  | zero => exact T.base
  | succ n ih =>
    have step := T.advance ih
    constructor
    · intro a p q
      exact T.order.lt_of_nlt_of_lt (T.block ih a p q) step
    · intro p hp
      rcases T.order.tri (T.crit p) (T.gamma (n+1)) with h | h | h
      · have l : ¬ T.gamma n < T.crit p := fun t => T.gap ih p t h
        have d : T.gamma n < T.crit (p ◃ left (2^n)) := by
          rw [T.appCrit]; exact ih.shifts p l
        have g := T.gap ih _ d
        rw [T.appCrit] at g
        exact T.order.lt_of_nlt_of_lt g (T.increasing p step)
      · rw [← h]; exact T.moves _
      · contradiction

end Trace
end F1
