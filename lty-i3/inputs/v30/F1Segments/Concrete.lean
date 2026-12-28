import F1Segments.Rows
import F1Segments.Restart

/-! Instantiate the row algebra at *every* height directly from the recursive
table. Equality in this type means equality of row numbers. -/
namespace F1.Finite
structure Index (s : Nat) where
  val : Nat
  pos : 0 < val
  cap : val ≤ 2^s

namespace Index
variable {s : Nat}

theorem ext {a b : Index s} (e : a.val = b.val) : a = b := by
  cases a; cases b; cases e; rfl

def I (s : Nat) : Index s := ⟨2^s,Nat.two_pow_pos _,Nat.le_refl _⟩
def gen (s : Nat) : Index s := ⟨1,by decide,Nat.two_pow_pos _⟩
def ap (a b : Index s) : Index s :=
  ⟨_,(table_bound a.cap b.pos b.cap).1,(table_bound a.cap b.pos b.cap).2.1⟩
def nxt (a : Index s) := ap a (gen s)
def prev (a : Index s) : Index s :=
  if p : a.val = 1 then I s else
    ⟨a.val-1,by have := a.pos; omega,by have := a.cap; omega⟩
def mul (a b : Index s) := prev (ap a (nxt b))

theorem next_val (a : Index s) : (nxt a).val = inc (2^s) a.val := first_col a.cap

theorem next_prev (a : Index s) : nxt (prev a) = a := by
  apply ext; rw [next_val]
  have q := a.cap
  have p := a.pos
  unfold prev inc; split
  · simp only [I,ite_false,Nat.lt_irrefl]; omega
  · dsimp only; split <;> omega

theorem next_inj {a b : Index s} (p : nxt a = nxt b) : a = b := by
  have h := congrArg Index.val p
  rw [next_val,next_val] at h
  have := a.cap; have := b.cap; have := a.pos; have := b.pos
  apply ext; unfold inc at h; split at h <;> split at h <;> omega

theorem next_mul (a b : Index s) : nxt (mul a b) = ap a (nxt b) := next_prev _

theorem Iap (a : Index s) : ap (I s) a = a := ext table_top
theorem apI (a : Index s) : ap a (I s) = I s := ext (last s _ a.pos a.cap)
theorem LD (a b c : Index s) : ap a (ap b c) = ap (ap a b) (ap a c) :=
  ext (ld (last s) a.pos a.cap b.pos b.cap c.pos c.cap)

theorem ap_mul (a b c : Index s) : ap (mul a b) c = ap a (ap b c) := by
  have h (n : Nat) : ∀ d : Index s, d.val = n → ap (mul a b) d = ap a (ap b d) := by
    induction n with
    | zero => intro d hd; have := d.pos; omega
    | succ n ih =>
      intro d hd
      by_cases e : n = 0
      · have eq : d = gen s := ext (by change d.val = 1; omega)
        rw [eq]; exact next_mul a b
      · let c' : Index s := ⟨n,by omega,by have := d.cap; omega⟩
        have eq : d = ap c' (gen s) := by
          apply ext
          change d.val = table (2^s) n 1
          rw [table_one (by have := d.cap; omega : n < 2^s)]; exact hd
        rw [eq,LD,ih c' rfl, LD b c', LD a (ap b c')]
        exact congrArg (ap (ap a (ap b c'))) (next_mul a b)
  exact h c.val c rfl

theorem mul_assoc (a b c : Index s) : mul (mul a b) c = mul a (mul b c) := by
  apply next_inj; rw [next_mul,ap_mul,next_mul,next_mul]

theorem unit_left (a : Index s) : mul (I s) a = a := by
  apply next_inj; rw [next_mul,Iap]

theorem unit_right (a : Index s) : mul a (I s) = a := by
  apply next_inj; rw [next_mul]
  have h : nxt (I s) = gen s := Iap _
  rw [h]; rfl

theorem interchange (a b : Index s) : mul (ap a b) a = mul a b := by
  apply next_inj; rw [next_mul,next_mul]
  exact (LD a b (gen s)).symm

theorem distrib (a b c : Index s) : ap a (mul b c) = mul (ap a b) (ap a c) := by
  rcases Nat.lt_or_eq_of_le b.cap with h|h
  · have big : b.val < (ap b c).val := (table_bound b.cap c.pos c.cap).2.2 h
    have high := (ap b c).cap
    have e := distrib a (ap b c) b
    rw [interchange,LD,interchange] at e
    exact e
  · have e : b = I s := ext h
    rw [e,unit_left,apI,unit_left]
termination_by 2^s-b.val
decreasing_by omega

instance rowAlgebra (s : Nat) : Rows (Index s) where
  mul := mul
  ofNat := I s
  app := ap
  assoc := mul_assoc
  unitL := unit_left
  unitR := unit_right
  idApp := Iap
  appId := apI
  comp := ap_mul
  map := distrib
  ld := LD
  swap := interchange

theorem K_row (z i : Nat) : (Rows.K (gen z) i).val = row z i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    change table (2^z) 1 (Rows.K (gen z) i).val = _
    rw [ih]; rfl

def project1 (a : Index (s+1)) : Index s := by
  have p := a.cap
  rw [Nat.pow_succ] at p
  exact ⟨red (2^s) a.val,(red_bound a.pos p).1,(red_bound a.pos p).2⟩

theorem project_ap (a b : Index (s+1)) : project1 (ap a b) = ap (project1 a) (project1 b) := by
  have p := a.cap; have q := b.cap
  rw [Nat.pow_succ] at p q
  apply ext
  change red (2^s) (table (2^(s+1)) a.val b.val) = table (2^s) (red (2^s) a.val) (red (2^s) b.val)
  rw [Nat.pow_succ]; exact project (last s) a.pos p b.pos q

theorem project_next (a : Index (s+1)) : project1 (nxt a) = nxt (project1 a) := by
  have e : project1 (gen (s+1)) = gen s := by
    apply ext
    change red (2^s) 1 = 1; exact ite_eq_left (Nat.two_pow_pos s)
  unfold nxt; rw [project_ap,e]

theorem project_mul (a b : Index (s+1)) : project1 (mul a b) = mul (project1 a) (project1 b) := by
  apply next_inj; rw [← project_next,next_mul,project_ap,project_next,next_mul]

end Index
end F1.Finite
