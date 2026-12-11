import Hops
set_option autoImplicit false
namespace LaverCPS
open InnerInduction
variable {s : System} {j : s.M} {H : Nat}
def prod (j : s.M) (H : Nat) : Nat → s.M
  | 0 => s.e
  | i+1 => s.mul (prod j H i) (powM (bump j i) (H+1-i))
def weight (H : Nat) : Nat → Nat
  | 0 => 0
  | i+1 => H+1-i + weight H i

theorem prodLarge (j : s.M) (H k i : Nat) (l : i ≤ k+1) :
    s.pt (prod j H i) (orbit j k) = orbit j (k+weight H i) := by
  induction i generalizing k with
  | zero => exact s.pt_e _
  | succ i ih =>
    rw [prod,s.pt_mul,bumpPow j (by omega : i ≤ k),ih _ (by omega),weight,Nat.add_assoc]

theorem prodSmall (j0 : 0 < s.pt j 0) {k i : Nat} (h : k < i) (l : k ≤ H) :
    s.pt (prod j H i) (orbit j k) = s.pt (prod j H k) (orbit j (H+1)) := by
  induction i with
  | zero => omega
  | succ i ih =>
    rw [prod,s.pt_mul]
    by_cases e : k = i
    · subst i
      rw [bumpPow j (Nat.le_refl _),show k+(H+1-k)=H+1 by omega]
    have lk : k < i := by omega
    rw [fixedPow (bumpFix j i _ (orbAsc j0 lk)),ih lk]

def colShift (j : s.M) (H) := prod j H (H+1)
def grid (j : s.M) (H : Nat) (n : Nat) := onSeq (powM (colShift j H) n) (orbit j)
theorem grid0 (j : s.M) (H) : grid j H 0 = orbit j := eqOn _
theorem firstShift (j0 : 0 < s.pt j 0) (H) :
    Hop s H (orbit j) (onSeq (colShift j H) (orbit j)) := by
  have e0 : onSeq (colShift j H) (orbit j) 0 = orbit j (H+1) :=
    (prodSmall (H:=H) j0 (Nat.zero_lt_succ H) (Nat.zero_le _)).trans (s.pt_e _)
  constructor
  · intro k h;rw [e0];exact orbAsc j0 (by omega)
  intro r hr l
  refine ⟨prod j H r,by rw [orb0];unfold Fix;omega,?_,?_⟩
  · intro k hk
    exact (prodSmall j0 hk (by omega : k ≤ H)).trans
      (prodSmall j0 (by omega : k < H+1) (by omega : k ≤ H)).symm
  rw [e0]
  exact Nat.le_of_eq (prodSmall j0 (by omega : r < H+1) l).symm

theorem gridAsc (j0 : 0 < s.pt j 0) (H n) : Asc H (grid j H n) :=
  fun _ _ l _ => s.strict _ (orbAsc j0 l)
theorem gridStep (j0 : 0 < s.pt j 0) (H n) :
    Hop s H (grid j H n) (grid j H (n+1)) := by
  induction n with
  | zero =>
    have eq : powM (colShift j H) 1 = colShift j H := s.mul_e _
    rw [grid0,grid,eq]
    exact firstShift j0 H
  | succ n ih =>
    have eq (m) : onSeq (colShift j H) (grid j H m) = grid j H (m+1) :=
      funext fun _ => (s.pt_mul ..).symm
    have r := ih.map (colShift j H)
    rw [eq,eq] at r
    exact r
theorem gridHop (j0 : 0 < s.pt j 0) (H) {i n} (l : i < n) :
    Hop s H (grid j H i) (grid j H n) := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h : i = n
    · subst i;exact gridStep j0 H n
    exact (ih (by omega)).trans (gridStep j0 H n)
theorem gridTop (j : s.M) (H n) :
    grid j H n H = orbit j (H+n*weight H (H+1)) := by
  induction n with
  | zero => rw [grid0,Nat.zero_mul,Nat.add_zero]
  | succ n ih =>
    change s.pt (s.mul (colShift j H) (powM (colShift j H) n)) _ = _
    rw [s.pt_mul]
    change s.pt (prod j H (H+1)) (grid j H n H) = _
    rw [ih,prodLarge j _ _ _ (by omega),Nat.succ_mul,Nat.add_assoc]

/-- Minimum of a nonempty set of natural numbers. -/
theorem hasLeast {D : Nat → Prop} (a : ∃ x, D x) : ∃ x, D x ∧ ∀ z, D z → x ≤ z := by
  obtain ⟨x,hx⟩ := a
  induction x using Nat.strongRecOn with
  | ind x ih =>
    by_cases k : ∃ z, z < x ∧ D z
    · obtain ⟨z,l,d⟩ := k;exact ih z l d
    exact ⟨x,hx,fun z d => Classical.byContradiction fun h => k ⟨z,by omega,d⟩⟩

structure Trail (s : System) (d n : Nat) (base : SeqN) where
  y : Nat → SeqN
  start : y 0 = base
  asc : ∀ i, i ≤ n → Asc d (y i)
  hop : ∀ i, i < n → Hop s d (y i) (y (i+1))

variable {d n : Nat} {B : SeqN}
def Trail.push (U : Trail s d n B) {b : SeqN} (a : Asc d b) (h : Hop s d b B) :
    Trail s d (n+1) b where
  y i := match i with | 0 => b | i+1 => U.y i
  start := rfl
  asc := by
    intro i hi; cases i with
    | zero => exact a
    | succ i => exact U.asc i (by omega)
  hop := by
    intro i hi; cases i with
    | zero => change Hop s d b (U.y 0);rw [U.start];exact h
    | succ i => exact U.hop i (by omega)
def Trail.cut (U : Trail s d (n+1) B) : Trail s d n B :=
  ⟨U.y,U.start,fun i hi => U.asc i (by omega),fun i hi => U.hop i (by omega)⟩
def Trail.lift (U : Trail s d n B) {b : SeqN} (q : s.M)
    (eq : ∀ i, i ≤ d → s.pt q (B i) = b i) : Trail s d n b where
  y i := match i with | 0 => b | i+1 => onSeq q (U.y (i+1))
  start := rfl
  asc := by
    intro i hi k l h hl
    have u := s.strict q (U.asc i hi _ _ h hl)
    cases i with
    | zero =>
      rw [U.start,eq _ (by omega),eq _ hl] at u
      exact u
    | succ => exact u
  hop := by
    intro i hi
    have u := (U.hop i hi).map q
    cases i with
    | zero =>
      rw [U.start] at u
      exact u.replace eq
    | succ => exact u
end LaverCPS
