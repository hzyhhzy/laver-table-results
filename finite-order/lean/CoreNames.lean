import Std

/-! Actions, slices, wide hops, and the inner induction on a compressed path. -/

set_option autoImplicit false
namespace LaverCPS

structure System where
  M : Type
  e : M
  mul : M → M → M
  app : M → M → M
  pt : M → Nat → Nat
  mul_e (j) : mul j e = j
  e_mul (j) : mul e j = j
  assoc (a b c) : mul (mul a b) c = mul a (mul b c)
  pt_e (i) : pt e i = i
  pt_mul (a b i) : pt (mul a b) i = pt a (pt b i)
  strict (a) {i k} : i < k → pt a i < pt a k
  square (j w) : mul (app j w) j = mul j w
  transport (j w c) : (∀ i, i < c → pt w i = i) →
    ∀ i, i < pt j c → pt (app j w) i = i

variable {s : System}

def Fix (s : System) (j : s.M) (c : Nat) := ∀ i, i < c → s.pt j i = i

theorem ptMono (j : s.M) {a b : Nat} (h : a ≤ b) : s.pt j a ≤ s.pt j b := by
  rcases Nat.eq_or_lt_of_le h with h | h
  · exact h ▸ Nat.le_refl _
  · exact Nat.le_of_lt (s.strict j h)

structure Space (s : System) where
  Obj : Type
  supp : Obj → Nat
  go : s.M → Obj → Obj
  unit (p) : go s.e p = p
  comp (j w p) : go (s.mul j w) p = go j (go w p)
  bound (j p) : supp (go j p) ≤ s.pt j (supp p)
  fix (j c p) : Fix s j c → supp p < c → go j p = p

/-- The slice contains the first d+1 entries of the column. -/
structure Slice (d : Nat) where
  val : Fin (d+1) → Nat
  asc : ∀ i k, i.val < k.val → val i < val k

variable {d : Nat}

def Slice.lo (o : Slice d) := o.val ⟨0, Nat.zero_lt_succ _⟩
def Slice.hi (o : Slice d) := o.val ⟨d, Nat.lt_succ_self _⟩

theorem Slice.le_hi (o : Slice d) (i : Fin (d+1)) : o.val i ≤ o.hi := by
  unfold Slice.hi
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ i.isLt) with h | h
  · exact Nat.le_of_eq (congrArg o.val (Fin.ext h))
  · exact Nat.le_of_lt (o.asc _ _ h)

def mv (j : s.M) (o : Slice d) : Slice d :=
  ⟨fun i => s.pt j (o.val i), fun i k h => s.strict j (o.asc i k h)⟩

theorem Slice.ext {o v : Slice d} (h : ∀ i, o.val i = v.val i) : o = v := by
  cases o; cases v; congr; exact funext h

@[simp] theorem mv_e (s : System) (o : Slice d) : mv s.e o = o :=
  Slice.ext fun _ => s.pt_e _

theorem mv_mul (j w : s.M) (o : Slice d) : mv (s.mul j w) o = mv j (mv w o) :=
  Slice.ext fun _ => s.pt_mul _ _ _

theorem mv_sq (j w : s.M) (o : Slice d) : mv (s.app j w) (mv j o) = mv j (mv w o) := by
  rw [← mv_mul, s.square, mv_mul]

theorem mv_fix (j : s.M) (o : Slice d) (h : Fix s j (o.hi+1)) : mv j o = o :=
  Slice.ext fun i => h _ (Nat.lt_succ_of_le (o.le_hi i))

def AnswerUp (C : Nat → Prop) := ∀ a b, a ≤ b → C a → C b

abbrev SeqN := Nat → Nat
def onSeq (j : s.M) (t : SeqN) : SeqN := fun k => s.pt j (t k)

end LaverCPS

namespace LaverCPS.InnerInduction

/- The inner induction is stated for arbitrary formula values A(i), with
   all fixed parameters collected in one space P. Sequences can be prolonged
   arbitrarily beyond the ranks that are read. -/
variable {s : System} {P : Space s}
abbrev Predicate (P : Space s) := P.Obj → SeqN → Prop
def Before (t u : SeqN) (r : Nat) := ∀ k, k < r → t k = u k

structure Regular (P : Space s) (r : Nat) (A : Predicate P) : Prop where
  cov (p t j) : A p t → A (P.go j p) (onSeq j t)
  more (p t u) : Before t u r → t r ≤ u r → A p t → A p u

def Hop (s : System) (b : Nat) (t u : SeqN) :=
  (∀ i, i ≤ b → t i < u 0) ∧
  (∀ k, 1 ≤ k → k ≤ b → ∃ q, Fix s q (t 0) ∧
    Before (onSeq q t) u k ∧ ∀ i, i < k → s.pt q (u i) ≤ u k)

variable {r : Nat} {A : Predicate P} {C : Nat → Prop} {t u : SeqN}

theorem prefix_eq {j : s.M} {r k : Nat} (h : Before t u r) (hk : k ≤ r) :
    Before (onSeq j t) (onSeq j u) k :=
  fun i hi => congrArg (s.pt j) (h i (Nat.lt_of_lt_of_le hi hk))

theorem earlier (ha : Regular P r A) (p : P.Obj) {k : Nat}
    (h : Before t u k) (hk : r < k) (hu : A p u) : A p t := by
  apply ha.more p u t _ _ hu
  · exact fun i hi => (h i (Nat.lt_trans hi hk)).symm
  · exact Nat.le_of_eq (h _ hk).symm

theorem carry {b : Nat} (ha : Regular P r A) (hr : r = 0 ∨ 1 ≤ r) (hb : r ≤ b)
    (p : P.Obj) (hp : P.supp p < t 0) (h : Hop s b t u) (ht : A p t) : A p u := by
  rcases hr with rfl | hr
  · exact ha.more _ _ _ (fun _ hi => False.elim (Nat.not_lt_zero _ hi))
      (Nat.le_of_lt (h.1 _ hb)) ht
  · obtain ⟨q, hf, he, hq⟩ := h.2 r hr hb
    have hh := ha.cov _ _ q ht
    rw [P.fix q _ p hf hp] at hh
    exact ha.more _ _ _ he (Nat.le_trans (Nat.le_of_lt (s.strict q (h.1 _ hb))) (hq 0 hr)) hh

/-- Different output coordinates can be charged without changing the prefix. -/
def RejectAt (P : Space s) (C : Nat → Prop) (k : Nat) (A : Predicate P) : Predicate P :=
  fun p t => ∀ j, A (P.go j p) (onSeq j t) → C (s.pt j (t k))

theorem reject_regular {k : Nat} (up : AnswerUp C) (ha : Regular P r A)
    (hk : r < k) : Regular P k (RejectAt P C k A) := by
  constructor
  · intro p t j h m
    have h0 := h (s.mul m j)
    have ht : onSeq (s.mul m j) t = onSeq m (onSeq j t) :=
      funext fun _ => s.pt_mul _ _ _
    rw [P.comp, ht, s.pt_mul] at h0
    exact h0
  · intro p t u he hle h j hu
    exact up _ _ (ptMono j hle) (h j (earlier ha _ (prefix_eq he (Nat.le_refl _)) hk hu))

theorem shorten {b k : Nat} (up : AnswerUp C) (ha : Regular P r A)
    (hr : r < k) (hk : 2 ≤ k) (hb : k ≤ b)
    (p : P.Obj) (hp : P.supp p < t 0) (h : Hop s b t u)
    (ht : RejectAt P C b A p t) : RejectAt P C k A p u := by
  obtain ⟨q, hf, he, hq⟩ := h.2 k (by omega) hb
  have h1 := (reject_regular up ha (Nat.lt_of_lt_of_le hr hb)).cov p t q ht
  rw [P.fix q _ p hf hp] at h1
  intro j hu
  have h2 := h1 j (earlier ha _ (prefix_eq he (Nat.le_refl _)) hr hu)
  exact up _ _ (ptMono j (Nat.le_trans
    (Nat.le_of_lt (s.strict q (h.1 _ (Nat.le_refl _)))) (hq 0 (by omega)))) h2

variable {F : Nat → Predicate P} {e : Nat → Nat}

def Step (P : Space s) (C : Nat → Prop) (e : Nat → Nat) (r : Nat)
    (F : Nat → Predicate P) : Predicate P :=
  fun p t => ∀ j i, e i < s.pt j (t 0) →
    F i (P.go j p) (onSeq j t) →
    RejectAt P C (r+2) (F (i+1)) (P.go j p) (onSeq j t) →
    C (s.pt j (t (r+4)))

theorem step_regular (up : AnswerUp C) (hF : ∀ i, Regular P r (F i)) :
    Regular P (r+4) (Step P C e r F) := by
  constructor
  · intro p t j h m
    have h0 := h (s.mul m j)
    have ht : onSeq (s.mul m j) t = onSeq m (onSeq j t) :=
      funext fun _ => s.pt_mul _ _ _
    simp only [P.comp, ht, s.pt_mul] at h0
    exact h0
  · intro p t u he hle h j i hi hA hK
    rw [← he 0 (by omega)] at hi
    have eq : Before (onSeq j t) (onSeq j u) (r+4) := prefix_eq he (Nat.le_refl _)
    have a := earlier (hF i) _ eq (by omega) hA
    have k := earlier (reject_regular up (hF (i+1)) (k := r+2) (by omega)) _ eq (by omega) hK
    exact up _ _ (ptMono j hle) (h j i hi a k)

theorem ptInfl (j : s.M) (x : Nat) : x ≤ s.pt j x := by
  induction x with
  | zero => exact Nat.zero_le _
  | succ i ih => exact Nat.lt_of_le_of_lt ih (s.strict j (Nat.lt_succ_self _))

/-- The caller supplies the short path from the numerical budget.
    There is no iteration of a metatheoretic proof cost in this conclusion. -/
theorem inner_chain (up : AnswerUp C) (hF : ∀ i, Regular P r (F i))
    (hr : r = 0 ∨ 1 ≤ r) (he : ∀ i, e i ≤ e (i+1)) (p : P.Obj) (n : Nat)
    (Y : Nat → SeqN) (hy : ∀ i, i < n → Hop s (r+4) (Y i) (Y (i+1)))
    (hp : P.supp p < Y 0 0) (hn : e n < Y 0 0)
    (h0 : F 0 p (Y 0)) (hd : Step P C e r F p (Y 0))
    (hk : RejectAt P C (r+2) (F n) p (Y 0)) : C (Y n (r+2)) := by
  induction n generalizing Y with
  | zero =>
    have h := hk s.e
    have hi : onSeq s.e (Y 0) = Y 0 := funext fun _ => s.pt_e _
    rw [P.unit, hi, s.pt_e] at h
    exact h h0
  | succ n ih =>
    have hop := hy 0 (Nat.zero_lt_succ _)
    have h01 := hop.1 0 (Nat.zero_le _)
    have hnew : RejectAt P C (r+4) (F n) p (Y 0) := by
      intro j ha
      have hi : e n < s.pt j (Y 0 0) :=
        Nat.lt_of_lt_of_le (Nat.lt_of_le_of_lt (he n) hn) (ptInfl j _)
      have hnext := (reject_regular up (hF (n+1)) (k := r+2) (by omega)).cov _ _ j hk
      exact hd j n hi ha hnext
    have kn := shorten up (hF n) (k := r+2) (by omega) (by omega)
      (by omega) p hp hop hnew
    have h0' := carry (hF 0) hr (by omega) p hp hop h0
    have hd' := carry (step_regular (e := e) up hF) (Or.inr (by omega))
      (Nat.le_refl _) p hp hop hd
    exact ih (fun i => Y (i+1)) (fun i hi => hy (i+1) (Nat.succ_lt_succ hi))
      (Nat.lt_trans hp h01) (Nat.lt_trans (Nat.lt_of_le_of_lt (he n) hn) h01)
      h0' hd' kn


end LaverCPS.InnerInduction
