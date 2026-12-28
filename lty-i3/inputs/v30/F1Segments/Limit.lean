import F1Segments.Period
import F1Segments.Numbering

/-! Inverse system of the ACTUAL finite Laver tables. The critical
valuation of a coherent row is the first projection where it is nonzero,
minus one. There is no assumption of freeness or of a rank embedding. -/
namespace F1.Finite
open Index
structure Family where
  get (s : Nat) : Index s
  down (s : Nat) : project1 (get (s+1)) = get s

namespace Family
def app (P Q : Family) : Family where
  get s := ap (P.get s) (Q.get s)
  down s := by rw [project_ap,P.down,Q.down]

def prod (P Q : Family) : Family where
  get s := mul (P.get s) (Q.get s)
  down s := by rw [project_mul,P.down,Q.down]

@[ext] theorem ext {P Q : Family} (h : ∀ s, P.get s = Q.get s) : P = Q := by
  cases P; cases Q; congr; funext; apply h

def unit : Family where
  get := I
  down s := by
    apply Index.ext
    change red (2^s) (2^(s+1)) = 2^s
    rw [Nat.pow_succ]; unfold red; split <;> omega

instance : Rows Family where
  mul := prod
  ofNat := unit
  app := app
  assoc a b c := ext fun s => Index.mul_assoc (a.get s) (b.get s) (c.get s)
  unitL a := ext fun s => unit_left (a.get s)
  unitR a := ext fun s => unit_right (a.get s)
  idApp a := ext fun s => Iap (a.get s)
  appId a := ext fun s => apI (a.get s)
  comp a b c := ext fun s => ap_mul (a.get s) (b.get s) (c.get s)
  map a b c := ext fun s => distrib (a.get s) (b.get s) (c.get s)
  ld a b c := ext fun s => LD (a.get s) (b.get s) (c.get s)
  swap a b := ext fun s => interchange (a.get s) (b.get s)

def J : Family where
  get := gen
  down s := by apply Index.ext; exact ite_eq_left (Nat.two_pow_pos _)

def eval : Term → Family
  | .j => J
  | .app p q => eval p ⊳ eval q

theorem left_eval {n s : Nat} (p : 0 < n) (q : n ≤ 2^s) :
    ((eval (left n)).get s).val = n := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases e : n = 0
    · subst n; rfl
    rw [left_next (by omega : 0 < n)]
    change table (2^s) ((eval (left n)).get s).val 1 = n+1
    rw [ih (by omega) (by omega),table_one q]

def Z (P : Family) (s : Nat) := (P.get s).val = 2^s
def Exact (P : Family) (k : Nat) := P.Z k ∧ ¬ P.Z (k+1)
def basis (k) := eval (left (2^k))

variable {P Q D : Family} {s k n : Nat}

theorem z_iff : P.Z s ↔ P.get s = I s :=
  ⟨fun h => Index.ext h,fun e => congrArg Index.val e⟩

theorem at_zero (P : Family) : P.Z 0 :=
  Nat.le_antisymm (P.get 0).cap (P.get 0).pos

theorem down_eq (P : Family) (s) : red (2^s) (P.get (s+1)).val = (P.get s).val :=
  congrArg Index.val (P.down s)

theorem down_same (h : P.get s = Q.get s) (l : n ≤ s) : P.get n = Q.get n := by
  induction s with
  | zero => cases l; exact h
  | succ s ih =>
    rcases Nat.lt_or_eq_of_le l with p|rfl
    · apply ih _ (Nat.le_of_lt_succ p); rw [← P.down,← Q.down,h]
    · exact h

theorem z_down (h : P.Z s) (l : n ≤ s) : P.Z n :=
  z_iff.mpr (down_same (Q := unit) (z_iff.mp h) l)

theorem threshold (h : P.Exact k) (s) : P.Z s ↔ s ≤ k := by
  constructor
  · intro a; exact Nat.le_of_not_gt (fun l => h.2 (z_down a l))
  · exact z_down h.1

theorem exact_unique (h : P.Exact k) (e : P.Exact n) : k = n :=
  Nat.le_antisymm ((threshold e _).mp h.1) ((threshold h _).mp e.1)

theorem half (h : P.Exact k) : (P.get (k+1)).val = 2^k := by
  have e := (P.down_eq k).trans h.1
  have a := h.2
  unfold Z at a; rw [Nat.pow_succ] at a
  unfold red at e; split at e <;> omega

theorem basis_val (h : k ≤ s) : ((basis k).get s).val = 2^k :=
  left_eval (Nat.two_pow_pos _) (Nat.pow_le_pow_right (by decide) h)

theorem basis_exact (k) : (basis k).Exact k := by
  refine ⟨basis_val (Nat.le_refl _),?_⟩
  unfold Z; rw [basis_val (Nat.le_succ _),Nat.pow_succ]
  have := Nat.two_pow_pos k; omega

theorem z_div (P : Family) {k s} (h : k ≤ s) : P.Z k ↔ 2^k ∣ (P.get s).val := by
  induction s with
  | zero => cases h; exact (divisor_top (P.get 0).pos (P.get 0).cap).symm
  | succ s ih =>
    rcases Nat.lt_or_eq_of_le h with l|rfl
    · have l : k ≤ s := Nat.le_of_lt_succ l
      rw [ih l,← P.down_eq]
      unfold red
      split
      · rfl
      · have a := Nat.dvd_add_iff_right (n := (P.get (s+1)).val - 2^s)
          (Nat.pow_dvd_pow 2 (show k ≤ s from l))
        rw [Nat.add_sub_of_le (by omega)] at a
        exact a
    · exact (divisor_top (P.get _).pos (P.get _).cap).symm

theorem app_val (P Q : Family) (s) :
    ((P ⊳ Q).get s).val = table (2^s) (P.get s).val (Q.get s).val := rfl

theorem zero_test (P : Family) (s) :
    ∃ d, d ≤ s ∧ ∀ R : Family, (P ⊳ R).Z s ↔ R.Z d := by
  obtain ⟨d,h,g⟩ := period (P.get s).pos (P.get s).cap
  exact ⟨d,h,fun R => (g _ (R.get s).pos (R.get s).cap).trans (R.z_div h).symm⟩

theorem congr_level (P : Family) (h : ∀ d, Q.Z d ↔ D.Z d) (s) :
    (P ⊳ Q).Z s ↔ (P ⊳ D).Z s := by
  obtain ⟨d,_,g⟩ := zero_test P s
  rw [g,g,h]

theorem infl (P : Family) (h : Q.Z s) : (P ⊳ Q).Z s := by
  obtain ⟨_,k,g⟩ := zero_test P s
  exact (g _).mpr (z_down h k)

theorem level_iff (P : Family) (h : Q.Exact k) (s) :
    (P ⊳ Q).Z s ↔ (P ⊳ basis k).Z s :=
  congr_level P (fun d => (threshold h d).trans (threshold (basis_exact k) d).symm) s

theorem exact_of_nonzero (h : ¬ P.Z s) : ∃ k, P.Exact k := by
  induction s with
  | zero => exact False.elim (h P.at_zero)
  | succ s ih =>
    by_cases p : P.Z s
    · exact ⟨s,p,h⟩
    · exact ih p

end Family
end F1.Finite
