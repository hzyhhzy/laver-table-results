import Std

/-! Actions, supported names, and the inner induction on a compressed path. -/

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

structure Name (s : System) (α : Type) where
  supp : Nat
  rd : s.M → Bool → α → Nat → Prop

variable {α : Type}
def shift (j : s.M) (x : Name s α) : Name s α :=
  ⟨s.pt j x.supp, fun k => x.rd (s.mul k j)⟩

theorem Name.ext {x y : Name s α} (hc : x.supp = y.supp) (hr : ∀ j, x.rd j = y.rd j) :
    x = y := by
  cases x; cases y; congr; exact funext hr

@[simp] theorem shift_e (x : Name s α) : shift s.e x = x :=
  Name.ext (s.pt_e _) fun j => congrArg x.rd (s.mul_e j)

theorem shift_mul (j w : s.M) (x : Name s α) :
    shift (s.mul j w) x = shift j (shift w x) :=
  Name.ext (s.pt_mul _ _ _) fun i => congrArg x.rd (s.assoc i j w).symm

def Supported (x : Name s α) :=
  ∀ j h, Fix s h ((shift j x).supp + 1) → shift h (shift j x) = shift j x

def Up (x : Name s α) :=
  ∀ j b a z z', x.rd j b a z → z ≤ z' → x.rd j b a z'

structure SetOK (x : Name s Nat) : Prop where
  supported : Supported x
  up : Up x
  push (j h b n z) : x.rd j b n z → x.rd (s.mul h j) b n (s.pt h z)
  back (j h b n z) : x.rd (s.mul h j) b n z → x.rd j b n z

def SetName (s : System) := {x : Name s Nat // SetOK x}

def move (j : s.M) (x : SetName s) : SetName s := by
  refine ⟨shift j x.val, ?_, ?_, ?_, ?_⟩
  · intro k h hfix
    rw [← shift_mul k j x.val] at hfix ⊢
    exact x.property.supported _ _ hfix
  · exact fun k => x.property.up (s.mul k j)
  · intro k h b n z hx
    change x.val.rd (s.mul (s.mul h k) j) b n (s.pt h z)
    rw [s.assoc]
    exact x.property.push _ _ _ _ _ hx
  · intro k h b n z hx
    change x.val.rd (s.mul (s.mul h k) j) b n z at hx
    rw [s.assoc] at hx
    exact x.property.back _ _ _ _ _ hx

def Below (x y : SetName s) :=
  ∀ j b n z, x.val.rd j b n z → y.val.rd j b n z

theorem move_below (j : s.M) (x : SetName s) : Below (move j x) x := by
  intro k b n z h
  change x.val.rd (s.mul k j) b n z at h
  rw [← s.square] at h
  exact x.property.back _ _ _ _ _ h

theorem below_move (j : s.M) (x y : SetName s) (h : Below x y) :
    Below (move j x) (move j y) := fun k => h (s.mul k j)

def sets (s : System) : Space s where
  Obj := SetName s
  supp x := x.val.supp
  go := move
  unit x := Subtype.ext (shift_e x.val)
  comp j w x := Subtype.ext (shift_mul j w x.val)
  bound j x := Nat.le_refl _
  fix j c x h hxc := by
    apply Subtype.ext
    change shift j x.val = x.val
    have hs := x.property.supported s.e j
    rw [shift_e] at hs
    exact hs fun i hi => h i (Nat.lt_of_lt_of_le hi hxc)

structure FamilyOK (f : Name s (SetName s)) : Prop where
  supported : Supported f
  up : Up f
  push (j h b x z) : f.rd j b x z → f.rd (s.mul h j) b (move h x) (s.pt h z)
  mono (j b x y z) : Below x y → f.rd j b x z → f.rd j b y z

variable {P : Space s}
abbrev Formula (P : Space s) (α : Type) (d : Nat) :=
  Bool → P.Obj → α → Slice d → Prop

def Cov (P : Space s) (D : Formula P α d) (act : s.M → α → α) :=
  ∀ b p x o j, D b p x o → D b (P.go j p) (act j x) (mv j o)

def Increasing (P : Space s) (D : Formula P (SetName s) d) :=
  ∀ b p x y o, Below x y → D b p x o → D b p y o

def num (_ : s.M) (n : Nat) := n

def formSet (P : Space s) (D : Formula P Nat d) (p : P.Obj) (o : Slice d) : Name s Nat :=
  ⟨o.hi, fun j b n z => ∃ w, s.pt w (s.pt j o.hi) < z ∧
    D b (P.go w (P.go j p)) n (mv w (mv j o))⟩

def formFam (P : Space s) (D : Formula P (SetName s) d) (p : P.Obj) (o : Slice d) :
    Name s (SetName s) :=
  ⟨o.hi, fun j b x z => ∃ w, Fix s w (s.pt j o.lo) ∧ s.pt w (s.pt j o.hi) < z ∧
    D b (P.go j p) x (mv w (mv j o))⟩

theorem formSet_shift (D : Formula P Nat d) (p : P.Obj) (o : Slice d) (j : s.M) :
    shift j (formSet P D p o) = formSet P D (P.go j p) (mv j o) := by
  refine Name.ext ?_ ?_
  · rfl
  intro k
  change (formSet P D p o).rd (s.mul k j) = _
  simp only [formSet, s.pt_mul, P.comp, mv_mul]
  rfl

theorem formFam_shift (D : Formula P (SetName s) d) (p : P.Obj) (o : Slice d) (j : s.M) :
    shift j (formFam P D p o) = formFam P D (P.go j p) (mv j o) := by
  refine Name.ext ?_ ?_
  · rfl
  intro k
  change (formFam P D p o).rd (s.mul k j) = _
  simp only [formFam, s.pt_mul, P.comp, mv_mul]
  rfl

theorem supp_common (B : P.Obj → Slice d → Name s α)
    (cap : ∀ p o, (B p o).supp = o.hi)
    (equiv : ∀ p o j, shift j (B p o) = B (P.go j p) (mv j o))
    (p : P.Obj) (o : Slice d) (hp : P.supp p < o.lo) : Supported (B p o) := by
  intro j h hf
  rw [equiv, cap] at hf
  rw [equiv p o j, equiv, mv_fix h _ hf]
  have hlt : P.supp (P.go j p) < (mv j o).hi + 1 := by
    have h1 : P.supp (P.go j p) < (mv j o).lo :=
      Nat.lt_of_le_of_lt (P.bound _ _) (s.strict j hp)
    exact Nat.lt_succ_of_le (Nat.le_trans (Nat.le_of_lt h1) ((mv j o).le_hi _))
  rw [P.fix h _ _ hf hlt]

theorem set_valid (D : Formula P Nat d) (cov : Cov P D num)
    (p : P.Obj) (o : Slice d) (hp : P.supp p < o.lo) :
    SetOK (formSet P D p o) := by
  constructor
  · exact supp_common (formSet P D) (fun _ _ => rfl) (formSet_shift D) p o hp
  · rintro j b n z z' ⟨w, hw, hd⟩ h
    exact ⟨w, Nat.lt_of_lt_of_le hw h, hd⟩
  · rintro j h b n z ⟨w, hw, hd⟩
    refine ⟨s.app h w, ?_, ?_⟩
    · rw [s.pt_mul h j, ← s.pt_mul, s.square, s.pt_mul]
      exact s.strict h hw
    · rw [P.comp h j, ← P.comp, s.square, P.comp, mv_mul h j, mv_sq]
      exact cov _ _ _ _ h hd
  · rintro j h b n z ⟨w, hw, hd⟩
    refine ⟨s.mul w h, ?_, ?_⟩
    · rw [s.pt_mul h j] at hw
      rw [s.pt_mul w h]
      exact hw
    · rw [P.comp h j, mv_mul h j] at hd
      rw [P.comp w h, mv_mul w h]
      exact hd

theorem family_valid (D : Formula P (SetName s) d)
    (cov : Cov P D move) (inc : Increasing P D)
    (p : P.Obj) (o : Slice d) (hp : P.supp p < o.lo) :
    FamilyOK (formFam P D p o) := by
  constructor
  · exact supp_common (formFam P D) (fun _ _ => rfl) (formFam_shift D) p o hp
  · rintro j b x z z' ⟨w, hf, hw, hd⟩ h
    exact ⟨w, hf, Nat.lt_of_lt_of_le hw h, hd⟩
  · rintro j h b x z ⟨w, hf, hw, hd⟩
    refine ⟨s.app h w, ?_, ?_, ?_⟩
    · rw [s.pt_mul h j]
      exact s.transport h w _ hf
    · rw [s.pt_mul h j, ← s.pt_mul, s.square, s.pt_mul]
      exact s.strict h hw
    · rw [P.comp h j, mv_mul h j, mv_sq]
      exact cov _ _ _ _ h hd
  · rintro j b x y z hxy ⟨w, hf, hw, hd⟩
    exact ⟨w, hf, hw, inc _ _ _ _ _ hxy hd⟩

/-- A continuation tested at any further action, with output charged at position k.
    D uses only the coordinates before k. The lemma also works without this restriction. -/
def K (P : Space s) (act : s.M → α → α) (C : Nat → Prop)
    (D : Formula P α d) (b : Bool) (p : P.Obj) (x : α)
    (t : Slice d) (k : Fin (d+1)) :=
  ∀ i, D b (P.go i p) (act i x) (mv i t) → C (s.pt i (t.val k))

def AnswerUp (C : Nat → Prop) := ∀ a b, a ≤ b → C a → C b

theorem set_pack (D : Formula P Nat d) (p : P.Obj) (o : Slice d)
    (hp : P.supp p < o.lo) (q : s.M) (hq : Fix s q o.lo)
    (b : Bool) (n z : Nat) (hz : (mv q o).hi < z)
    (hd : D b p n (mv q o)) : (formSet P D p o).rd s.e b n z := by
  refine ⟨q, ?_, ?_⟩
  · rw [s.pt_e]
    exact hz
  · rw [P.unit, P.fix q _ p hq hp, mv_e]
    exact hd

theorem family_pack (D : Formula P (SetName s) d) (p : P.Obj) (o : Slice d)
    (q : s.M) (hq : Fix s q o.lo)
    (b : Bool) (x : SetName s) (z : Nat) (hz : (mv q o).hi < z)
    (hd : D b p x (mv q o)) : (formFam P D p o).rd s.e b x z := by
  refine ⟨q, ?_, ?_, ?_⟩
  · rw [s.pt_e]
    exact hq
  · rw [s.pt_e]
    exact hz
  · rw [P.unit, mv_e]
    exact hd

theorem close_pack {C : Nat → Prop} (up : AnswerUp C)
    (x : Name s α) (hs : Supported x) (act : s.M → α → α)
    (b : Bool) (a : α) (t : Slice d) (k : Fin (d+1))
    (hx : x.supp < t.lo)
    (litK : ∀ i, x.rd i b (act i a) (s.pt i t.lo) → C (s.pt i (t.val k)))
    (h : s.M) (hf : Fix s h t.lo) (ha : act h a = a)
    (bound : Nat) (hcap : s.pt h (t.val k) ≤ bound)
    (hread : x.rd s.e b a (s.pt h t.lo)) : C bound := by
  have hfix := hs s.e h
  rw [shift_e] at hfix
  have heq := hfix (fun i hi => hf i (Nat.lt_of_lt_of_le hi hx))
  have hr := congrArg (fun y => Name.rd y s.e) heq
  change x.rd (s.mul s.e h) = x.rd s.e at hr
  rw [s.e_mul] at hr
  apply up _ _ hcap (litK h ?_)
  rw [ha, hr]
  exact hread

theorem close_bound {C : Nat → Prop} (up : AnswerUp C)
    (o : Slice d) (q w : s.M) (k : Fin (d+1))
    (hw : s.pt w o.hi < (mv q o).lo)
    (h : C (s.pt (s.app q w) ((mv q o).val k))) :
    C (s.pt q (mv q o).lo) := by
  change C (s.pt (s.app q w) (s.pt q (o.val k))) at h
  rw [← s.pt_mul, s.square, s.pt_mul] at h
  exact up _ _ (ptMono q (Nat.le_trans (ptMono w (o.le_hi k)) (Nat.le_of_lt hw))) h

theorem set_unpack (D : Formula P Nat d) (cov : Cov P D num)
    (p : P.Obj) (o : Slice d) (hp : P.supp p < o.lo)
    (q : s.M) (hq : Fix s q o.lo)
    (b : Bool) (n : Nat) (k : Fin (d+1))
    {C : Nat → Prop} (up : AnswerUp C)
    (hn : (formSet P D p o).rd s.e b n (mv q o).lo)
    (hk : K P num C D b p n (mv q o) k) :
    C (s.pt q (mv q o).lo) := by
  obtain ⟨w, hw, hd⟩ := hn
  rw [s.pt_e] at hw
  rw [P.unit, mv_e] at hd
  have e : P.go (s.app q w) p = P.go q (P.go w p) := by
    rw [← P.comp, ← s.square, P.comp, P.fix q _ p hq hp]
  apply close_bound up o q w k hw
  apply hk (s.app q w)
  rw [e, mv_sq]
  exact cov _ _ _ _ q hd

/-- The input set x can have been created after o. No assumption that q fixes x. -/
theorem family_unpack (D : Formula P (SetName s) d)
    (cov : Cov P D move) (inc : Increasing P D)
    (p : P.Obj) (o : Slice d) (hp : P.supp p < o.lo)
    (q : s.M) (hq : Fix s q o.lo)
    (b : Bool) (x : SetName s) (hx : x.val.supp < (mv q o).lo)
    (k : Fin (d+1)) {C : Nat → Prop} (up : AnswerUp C)
    (hn : (formFam P D p o).rd s.e b x (mv q o).lo)
    (hk : K P move C D b p x (mv q o) k) :
    C (s.pt q (mv q o).lo) := by
  obtain ⟨w, hf, hw, hd⟩ := hn
  rw [s.pt_e] at hf hw
  rw [P.unit, mv_e] at hd
  have hfix : Fix s (s.app q w) (mv q o).lo := s.transport q w _ hf
  have hp' := s.strict q hp
  rw [hq _ hp] at hp'
  have hx' : move (s.app q w) x = x := (sets s).fix _ _ x hfix hx
  have hdx := cov _ _ _ _ q hd
  rw [P.fix q _ p hq hp] at hdx
  apply close_bound up o q w k hw
  apply hk (s.app q w)
  rw [P.fix _ _ _ hfix hp', hx', mv_sq]
  exact inc _ _ _ _ _ (move_below q x) hdx


end LaverCPS

namespace LaverCPS
variable {s : System}

/-- A family has all future readings, including at arguments which are not
    themselves images of earlier sets. -/
def FamName (s : System) := {x : Name s (SetName s) // FamilyOK x}

def famMove (j : s.M) (f : FamName s) : FamName s := by
  refine ⟨shift j f.val, ?_, ?_, ?_, ?_⟩
  · intro k h hfix
    rw [← shift_mul k j f.val] at hfix ⊢
    exact f.property.supported _ _ hfix
  · exact fun k => f.property.up (s.mul k j)
  · intro k h b x z hx
    change f.val.rd (s.mul (s.mul h k) j) b (move h x) (s.pt h z)
    rw [s.assoc]
    exact f.property.push _ _ _ _ _ hx
  · exact fun k => f.property.mono (s.mul k j)

def families (s : System) : Space s where
  Obj := FamName s
  supp f := f.val.supp
  go := famMove
  unit f := Subtype.ext (shift_e f.val)
  comp j w f := Subtype.ext (shift_mul j w f.val)
  bound _ _ := Nat.le_refl _
  fix j c f h hfc := by
    apply Subtype.ext
    change shift j f.val = f.val
    have hs := f.property.supported s.e j
    rw [shift_e] at hs
    exact hs fun i hi => h i (Nat.lt_of_lt_of_le hi hfc)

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
  (∀ k, 2 ≤ k → k ≤ b → ∃ q, Fix s q (t 0) ∧
    Before (onSeq q t) u k ∧ s.pt q (u 0) ≤ u k)

variable {r : Nat} {A : Predicate P} {C : Nat → Prop} {t u : SeqN}

theorem prefix_eq {j : s.M} {r k : Nat} (h : Before t u r) (hk : k ≤ r) :
    Before (onSeq j t) (onSeq j u) k :=
  fun i hi => congrArg (s.pt j) (h i (Nat.lt_of_lt_of_le hi hk))

theorem earlier (ha : Regular P r A) (p : P.Obj) {k : Nat}
    (h : Before t u k) (hk : r < k) (hu : A p u) : A p t := by
  apply ha.more p u t _ _ hu
  · exact fun i hi => (h i (Nat.lt_trans hi hk)).symm
  · exact Nat.le_of_eq (h _ hk).symm

theorem carry {b : Nat} (ha : Regular P r A) (hr : r = 0 ∨ 2 ≤ r) (hb : r ≤ b)
    (p : P.Obj) (hp : P.supp p < t 0) (h : Hop s b t u) (ht : A p t) : A p u := by
  rcases hr with rfl | hr
  · exact ha.more _ _ _ (fun _ hi => False.elim (Nat.not_lt_zero _ hi))
      (Nat.le_of_lt (h.1 _ hb)) ht
  · obtain ⟨q, hf, he, hq⟩ := h.2 r hr hb
    have hh := ha.cov _ _ q ht
    rw [P.fix q _ p hf hp] at hh
    exact ha.more _ _ _ he (Nat.le_trans (Nat.le_of_lt (s.strict q (h.1 _ hb))) hq) hh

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
  obtain ⟨q, hf, he, hq⟩ := h.2 k hk hb
  have h1 := (reject_regular up ha (Nat.lt_of_lt_of_le hr hb)).cov p t q ht
  rw [P.fix q _ p hf hp] at h1
  intro j hu
  have h2 := h1 j (earlier ha _ (prefix_eq he (Nat.le_refl _)) hr hu)
  exact up _ _ (ptMono j (Nat.le_trans
    (Nat.le_of_lt (s.strict q (h.1 _ (Nat.le_refl _)))) hq)) h2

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
    (hr : r = 0 ∨ 2 ≤ r) (he : ∀ i, e i ≤ e (i+1)) (p : P.Obj) (n : Nat)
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
