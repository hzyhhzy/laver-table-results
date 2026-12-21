import Two.A17Data
import Q5Bounds.Tables.Finite

/-!
A certificate for A₁₇(13,4). Only the entries of nonzero rows are stored.
The data can be arbitrary. The proof verifies the first column, row
recurrence, index bounds and return to zero, then uses strong induction
in descending row order. All checks are by the kernel.
-/
set_option autoImplicit false
set_option maxHeartbeats 4000000
noncomputable section
namespace Q5Bounds.FiniteTable.A17

def N : Nat := 131072
def strict {α : Type} (n : Nat) (k : Nat → α) : α :=
  Nat.casesOn n (k 0) (fun i => k (Nat.succ i))

theorem strict_eq {α : Type} (n : Nat) (k : Nat → α) : strict n k = k n := by
  cases n <;> rfl

def directory (i : Nat) : Nat :=
  strict i fun w => strict (Nat.div w 384) fun h =>
    Nat.mod (Nat.shiftRight (dirBlock h) (Nat.mul 40 (Nat.mod w 384))) 1099511627776

def values (i : Nat) : Nat :=
  strict i fun w => strict (Nat.div w 1024) fun h =>
    Nat.mod (Nat.shiftRight (cellBlock h) (Nat.mul 17 (Nat.mod w 1024))) 131072

def width (a : Nat) := Nat.mod (directory a) N
def entry (a b : Nat) :=
  strict (directory a) fun t => values (Nat.add (Nat.div t N) (Nat.mod b (Nat.mod t N)))

theorem entry_eq (a b : Nat) : entry a b = values (directory a / N + b % width a) :=
  strict_eq (directory a) _

def check (p : Nat → Bool) (n : Nat) : Bool :=
  Nat.rec true (fun i ih => cond (p i) ih false) n

theorem casesTrue (x y : Bool) : (cond x y false = true) ↔ x = true ∧ y = true := by
  cases x <;> cases y <;> decide

theorem get {p : Nat → Bool} {n : Nat} (v : check p n = true) {i : Nat} (hi : i < n) :
    p i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    change cond (p n) (check p n) false = true at v
    obtain ⟨h,q⟩ := (casesTrue ..).mp v
    by_cases he : i = n
    · exact he.symm ▸ h
    · exact ih q (by omega)

def step (a k : Nat) : Bool :=
  strict (entry a k) fun r =>
  cond (Nat.beq k 0) (Nat.beq (entry a 1) (Nat.mod (Nat.add a 1) N))
    (cond (Nat.ble (Nat.add a 1) r)
        (Nat.beq (entry a (Nat.add k 1)) (entry r (Nat.add a 1))) false)

def base (a : Nat) : Bool :=
  cond (Nat.beq (entry a 0) 0) (Nat.ble 1 (width a)) false

def row (x : Nat) : Bool :=
  strict x fun a => cond (base a) (check (step a) (width a)) false

def Span (p : Nat → Prop) (i j : Nat) := ∀ x : Nat, i ≤ x → x < j → p x

def Row (a : Nat) := base a = true ∧ Span (fun k => step a k = true) 0 (width a)

def Rows := Span Row

theorem join {p : Nat → Prop} {i j k : Nat}
    (a : Span p i j) (b : Span p j k) : Span p i k := by
  intro x lo hi
  rcases Nat.lt_or_ge x j with h | h
  · exact a x lo h
  · exact b x h hi

theorem checked {p : Nat → Bool} {i j : Nat}
    (v : check (fun k => p (Nat.add i k)) (j - i) = true) :
    Span (fun k => p k = true) i j := by
  intro x lo hi
  have h := get v (i:=x-i) (by omega)
  change p (i + (x-i)) = true at h
  rwa [Nat.add_sub_of_le lo] at h

theorem rowSpan {i j : Nat} (v : check (fun k => row (Nat.add i k)) (j - i) = true) :
    Rows i j := by
  intro x lo hi
  have h := checked (p:=row) (i:=i) (j:=j) v x lo hi
  change row x = true at h
  rw [row,strict_eq,casesTrue] at h
  exact ⟨h.1,fun k _ hk => get h.2 hk⟩

theorem big {a l : Nat} (b : base a = true) (sz : width a = l)
    (v : Span (fun k => step a k = true) 0 l) : Rows a (a+1) := by
  intro x lo hi
  obtain rfl : x = a := by omega
  exact ⟨b, sz.symm ▸ v⟩

private theorem first {a : Nat} (h : step a 0 = true) : entry a 1 = (a+1) % N :=
  Nat.eq_of_beq_eq_true (by rw [step, strict_eq] at h; exact h)

private theorem grow {a k : Nat} (nz : k ≠ 0) (h : step a k = true) :
    a < entry a k ∧ entry a (k+1) = entry (entry a k) (a+1) := by
  have u : Nat.beq k 0 = false := by
    cases e : Nat.beq k 0
    · rfl
    · exact False.elim (nz (Nat.eq_of_beq_eq_true e))
  rw [step, strict_eq,u] at h
  have z := (casesTrue _ _).mp h
  exact ⟨Nat.le_of_ble_eq_true z.1, Nat.eq_of_beq_eq_true z.2⟩

theorem correct (T : FiniteTable N) (v : Rows 1 N) (a : Nat) (ha : 0 < a) (lt : a < N) :
    ∀ b, T.mul a b = entry a b := by
  obtain ⟨st,all⟩ := v a ha lt
  rw [base,casesTrue] at st
  have pos : 0 < width a := Nat.le_of_ble_eq_true st.2
  have zero : entry a 0 = 0 := Nat.eq_of_beq_eq_true st.1
  have hs (k : Nat) (hk : k ≤ width a) : T.mul a k = entry a k := by
    induction k with
    | zero => rw [T.mul_zero,zero]
    | succ k ih =>
      have he := all k (Nat.zero_le _) hk
      by_cases hk0 : k = 0
      · subst k; rw [T.mul_one,first he]
      · obtain ⟨gt,eq⟩ := grow hk0 he
        have hlt : entry a k < N := by rw [←ih (by omega)]; exact T.mul_lt _ _
        rw [T.row_recurrence,ih (by omega), correct T v (entry a k) (by omega) hlt,eq]
  have hz : T.mul a (width a) = 0 := by
    rw [hs _ (Nat.le_refl _),←zero,entry_eq,entry_eq,Nat.mod_self,Nat.zero_mod]
  intro b
  rw [T.reduce_period hz b,hs _ (Nat.le_of_lt (Nat.mod_lt b pos)),entry_eq,entry_eq,Nat.mod_mod]
termination_by N - a
decreasing_by omega

theorem cell : entry 13 4 = 65536 := by decide +kernel

#print axioms correct
#print axioms cell
end Q5Bounds.FiniteTable.A17
end
