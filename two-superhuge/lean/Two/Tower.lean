import Q5Bounds.Q5.Lower.Epsilon

/-!
## A numerical lower bound for the original symbol budget

The diagonal fast-growing budget already exceeds a tower of height ten.
This proof does not unfold the value of the diagonal at 120. It works at
finite types with a logical relation of pointwise majorization.
-/

namespace Q5Bounds.Q5.Lower.Two
open Hierarchy


def tower : Nat → Nat → Nat
  | 0, x => x
  | k+1, x => 2 ^ tower k x

private def shape (i : Nat) := (Obj (i+1) → Prop) × (Obj (i+1) → Obj (i+1) → Prop)

private def profile : (i : Nat) → shape i
  | 0 => (fun f => ∀ x : Nat, x ≤ f x, fun f g => ∀ x : Nat, Nat.le (f x) (g x))
  | i+1 =>
    (fun F => ∀ a : Obj (i+1), (profile i).1 a →
          (profile i).1 (F a) ∧ (profile i).2 a (F a),
     fun F G => ∀ a : Obj (i+1), (profile i).1 a → (profile i).2 (F a) (G a))

private abbrev viable (i : Nat) := (profile i).1
private abbrev major (i : Nat) := (profile i).2

private theorem comp {i : Nat} {a b c : Obj (i+1)}
    (h : major i a b) (g : major i b c) : major i a c := by
  induction i with
  | zero => exact fun x => Nat.le_trans (h x) (g x)
  | succ i ih => exact fun x hx => ih (h x hx) (g x hx)

private theorem reflMajor {i : Nat} {a : Obj (i+1)} : major i a a := by
  induction i with
  | zero => exact fun _ => Nat.le_refl _
  | succ i ih => exact fun x _ => ih (a := a x)

private theorem underDiag {i : Nat} {a : Obj (i+1)} {u : Nat → Obj (i+1)}
    (h : ∀ n, major i a (u n)) : major i a (diag i u) := by
  induction i with
  | zero => exact fun x => h x x
  | succ i ih =>
    exact fun x hx => ih (a := a x) (u := fun n => u n x) (fun n => h n x hx)

private theorem diagonal {i : Nat} {u : Nat → Obj (i+1)}
    (h : ∀ n, viable i (u n)) : viable i (diag i u) := by
  induction i with
  | zero => exact fun x => h x x
  | succ i ih =>
    intro x hx
    exact ⟨ih (u := fun n => u n x) (fun n => (h n x hx).1),
      underDiag (u := fun n => u n x) (fun n => (h n x hx).2)⟩

private theorem repeated {i : Nat} {f : Obj (i+2)} {x : Obj (i+1)}
    (hf : viable (i+1) f) (hx : viable i x) (k : Nat) :
    viable i ((f : Obj (i+1) → Obj (i+1))^[k] x) ∧
    major i x ((f : Obj (i+1) → Obj (i+1))^[k] x) := by
  induction k with
  | zero => exact ⟨hx,reflMajor⟩
  | succ k ih =>
    erw [Function.iterate_succ_apply']
    have p := hf _ ih.1
    exact ⟨p.1,comp ih.2 p.2⟩

private theorem iterViable {i : Nat} {f : Obj (i+1)} (h : viable i f) (k : Nat) :
    viable i ((f : Obj i → Obj i)^[k]) ∧ major i f ((f : Obj i → Obj i)^[k+1]) := by
  cases i with
  | zero =>
    have a (x : Nat) : x ≤ (f : Nat → Nat)^[k] x := by
      induction k with
      | zero => exact Nat.le_refl _
      | succ k ih =>
        erw [Function.iterate_succ_apply']
        exact Nat.le_trans ih (h _)
    exact ⟨a,fun x => a (f x)⟩
  | succ i =>
    exact ⟨fun x hx => repeated h hx k, fun x hx => (repeated h (h x hx).1 k).2⟩

private theorem stepOK (i : Nat) : viable (i+1) (step i) := by
  intro f h
  let u := fun n : Nat => ((f : Obj i → Obj i)^[n+1] : Obj (i+1))
  exact ⟨diagonal (u := u) (fun n => (iterViable h (n+1)).1),
    underDiag (u := u) (fun n => (iterViable h n).2)⟩

private theorem cascade_le {i : Nat} {a b : Obj (i+2)}
    (h : major (i+1) a b) (x : Nat) : cascade i a x ≤ cascade i b x := by
  induction i with
  | zero => exact h Nat.succ (fun _ => Nat.le_succ _) x
  | succ i ih => exact ih (h (step i) (stepOK i))

theorem level_le_next (i x : Nat) : level i x ≤ level (i+1) x :=
  cascade_le ((stepOK (i+1) (step i) (stepOK i)).2) x

private def round (n : Nat) : Nat → Nat :=
  ((step 0 : (Nat → Nat) → Nat → Nat)^[n]) Nat.succ

private theorem roundGrows (n x : Nat) : round n x ≤ round (n+1) x := by
  have h := repeated (i:=0) (stepOK 0) (x:=Nat.succ) (fun y => Nat.le_succ y) n
  have h' := (stepOK 0 _ h.1).2 x
  unfold round
  erw [Function.iterate_succ_apply']
  exact h'

private theorem roundValue (n x : Nat) :
    round (n+1) x = (round n)^[x+1] x := by
  unfold round
  erw [Function.iterate_succ_apply']
  rfl

private theorem round_one (x : Nat) : 2*x + 1 ≤ round 1 x := by
  have h (k : Nat) : x+k ≤ (round 0)^[k] x := by
    induction k with
    | zero => exact Nat.le_refl _
    | succ k ih =>
      erw [Function.iterate_succ_apply']
      exact Nat.succ_le_succ ih
  rw [roundValue]
  exact Nat.le_trans (by omega) (h (x+1))

private theorem round_two (x : Nat) : 2^x ≤ round 2 x := by
  have h (k : Nat) : 2^k ≤ (round 1)^[k+1] x := by
    induction k with
    | zero => exact (show 1 ≤ 2*x+1 by omega).trans (round_one x)
    | succ k ih =>
      rw [Nat.pow_succ,Function.iterate_succ_apply']
      exact Nat.le_trans (by omega) (round_one ((round 1)^[k+1] x))
  rw [roundValue]
  exact h x

theorem tower_le_level {n : Nat} (h : 10 ≤ n) : tower 11 1 ≤ level 1 n := by
  have b (k : Nat) : tower k 1 ≤ (round 2)^[k] n := by
    induction k with
    | zero => exact (show 1 ≤ n by omega)
    | succ k ih =>
      rw [tower,Function.iterate_succ_apply']
      exact Nat.le_trans (Nat.pow_le_pow_right (by decide) ih) (round_two _)
  have a : tower 11 1 ≤ round 3 n := by
    rw [roundValue]
    have mono : Monotone (fun k => (round 2)^[k] n) := monotone_nat_of_le_succ (fun k => by
      erw [Function.iterate_succ_apply']
      exact Nat.le_trans (Nat.le_of_lt Nat.lt_two_pow_self) (round_two _))
    exact (b 11).trans (mono (by omega : 11 ≤ n+1))
  have mono : Monotone (fun k => round k n) := monotone_nat_of_le_succ (fun k => roundGrows k n)
  exact a.trans (mono (by omega : 3 ≤ n+1))

theorem aboveTower : tower 10 1 < symbolLimit := by
  have stepTower (n : Nat) : tower n 1 < tower (n+1) 1 := by
    rw [tower]
    exact Nat.lt_two_pow_self
  have h (n : Nat) (hn : 10 ≤ n) : tower 11 1 ≤ fastEpsilon n := by
    rw [← level_eq]
    have mono : Monotone (fun i => level i n) := monotone_nat_of_le_succ (fun i => level_le_next i n)
    exact (tower_le_level hn).trans (mono (by omega : 1 ≤ n))
  exact Nat.lt_of_lt_of_le (stepTower 10) (Nat.le_trans (h 120 (by decide)) epsilon_le_limit)

#print axioms aboveTower

end Q5Bounds.Q5.Lower.Two

