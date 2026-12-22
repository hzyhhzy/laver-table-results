import CertCheck

/-!
# The two bounded arithmetic matrices

Each condition is checked on the same table certificate. The external
natural witness bounds the table size and the Gödel parameters. It need
not be the order. An accepted certificate always gives an order no
larger than the witness, in the other direction every example can be coded.
-/
set_option autoImplicit false
namespace Q5Bounds.Cert
open Q5 Q5.Lower E

structure Specifies (p : Matrix) (target : Nat → Prop) : Prop where
  sound : ∀ w, witnessed p w → ∃ d ≤ w, target d
  complete : ∀ d, target d → ∃ w, witnessed p w

theorem Specifies.iff {p : Matrix} {Q : Nat → Prop} (h : Specifies p Q) :
    (∃ w, witnessed p w) ↔ ∃ d, Q d := by
  constructor
  · rintro ⟨w,u⟩
    obtain ⟨d,_,hd⟩ := h.sound w u
    exact ⟨d,hd⟩
  · rintro ⟨d,hd⟩
    exact h.complete d hd

theorem assemble (p : P) (Q : Nat → Prop)
    (large : ∀ d, Q d → 1 < 2^d)
    (h : ∀ d b t w, Good (2^d) (cell (2^d) b t) →
      (p.holds (assign w (2^d) b t) ↔ Q d)) : Specifies (matrix (check p)) Q := by
  constructor
  · intro w a
    obtain ⟨m,hm,b,_,t,_,bin,g,u⟩ := (readCheck p w).mp a
    obtain ⟨d,rfl⟩ := bin.power_of_two
    exact ⟨d,Nat.le_trans Nat.lt_two_pow_self.le (Nat.le_of_lt_succ hm),
      (h d b t w g).mp u⟩
  · intro d a
    obtain ⟨b,t,g⟩ := available (large d a)
    let w := 2^d + b + t
    have all (x y z : Nat) : x < x+y+z+1 ∧ y < x+y+z+1 ∧ z < x+y+z+1 := by omega
    obtain ⟨l,r,f⟩ := all (2^d) b t
    exact ⟨w,(readCheck p w).mpr ⟨2^d,l,b,r,t,f,binary_pow d,g,(h d b t w g).mpr a⟩⟩

def powTerm : Nat → E
  | 0 => lit 1
  | k+1 => mul (powTerm k) (lit 2)

theorem readPower (k : Nat) (s : Store) : (powTerm k).val s = 2^k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [powTerm,E.val,ih,E.val,Nat.pow_succ]

def crossing (a k : Nat) : P :=
  .and (.lt (lit a) size) (.and (.lt (powTerm k) (add size (lit 1)))
    (.all 4 (powTerm k) (.imp (.lt (lit 0) (reg 4))
      (.neg (atCell (lit a) (reg 4) (lit 0))))))

theorem readCrossing (a k : Nat) (s : Store) :
    (crossing a k).holds s ↔
      a < s 1 ∧ 2^k < s 1 + 1 ∧ ∀ j < 2^k, 0 < j → grid s a j ≠ 0 := by
  simp only [crossing,P.holds,E.val,size,readPower,readCell]
  rfl

theorem period_size (d a : Nat) : period d a ≤ 2^d := by
  apply (tables d).firstZero_le_of_zero (period_spec d a) (Nat.pow_pos (by decide))
  rw [← (tables d).mul_mod_right a (2^d),Nat.mod_self,(tables d).mul_zero]

theorem crossing_spec (a k : Nat) (lo : 1 < 2^k) (row : a < 2^k) :
    Specifies (matrix (check (crossing a k))) (fun d => 2^k ≤ period d a) := by
  apply assemble
  · intro d v
    exact lo.trans_le (v.trans (period_size d a))
  intro d b t w g
  rw [readCrossing]
  change (a < 2^d ∧ 2^k < 2^d+1 ∧ ∀ j < 2^k, 0 < j → cell (2^d) b t a j ≠ 0) ↔ _
  constructor
  · rintro ⟨ha,_,nz⟩
    by_contra! low
    have per := period_spec d a
    exact nz (period d a) low per.1
      ((g.read a ha _ (by omega)).trans per.2.1)
  · intro v
    have h := v.trans (period_size d a)
    have ha := row.trans_le h
    refine ⟨ha,Nat.lt_succ_of_le h,?_⟩
    intro j hj pos
    rw [g.read a ha j (hj.trans_le h)]
    exact (period_spec d a).2.2 _ pos (hj.trans_le v)

def hit : P :=
  .and (.lt (lit 64) size)
    (.ex 4 size (.and (atCell (lit 8) (lit 64) (reg 4))
      (.ex 5 size (.and (atCell (lit 7) (reg 4) (reg 5))
        (.ex 6 size (.and (atCell (lit 7) (reg 5) (reg 6))
          (.neg (atCell (lit 7) (reg 6) (lit 0)))))))))

theorem readHit (s : Store) : hit.holds s ↔
    64 < s 1 ∧ ∃ x < s 1, grid s 8 64 = x ∧ ∃ y < s 1, grid s 7 x = y ∧
      ∃ z < s 1, grid s 7 y = z ∧ grid s 7 z ≠ 0 := by
  simp only [hit,P.holds,E.val,size,readCell]
  rfl

theorem word_size {d : Nat} (h : word d ≠ 0) : 64 < 2^d := by
  by_contra low
  have le : d ≤ 6 := by
    by_contra! big
    exact low (Nat.pow_lt_pow_right (by decide : 1 < 2) big)
  have dvd : 2^d ∣ 64 := Nat.pow_dvd_pow 2 le
  apply h
  unfold word
  dsimp only
  rw [← (tables d).mul_mod_right _ 64,Nat.mod_eq_zero_of_dvd dvd,(tables d).mul_zero,
    (tables d).mul_zero,(tables d).mul_zero,(tables d).mul_zero]

def seventeen : Matrix := matrix (check (crossing 1 17))
def closedWord : Matrix := matrix (check hit)

theorem seventeen_spec : Specifies seventeen (fun d => 2^17 ≤ period d 1) :=
  crossing_spec 1 17 (by decide) (by decide)

theorem word_spec : Specifies closedWord (fun d => word d ≠ 0) := by
  refine assemble hit _ (fun _ v => lt_trans (by decide : 1 < 64) (word_size v)) ?_
  intro d b t w g
  rw [readHit]
  let f := cell (2^d) b t
  change (64 < 2^d ∧ ∃ x < 2^d, f 8 64 = x ∧ ∃ y < 2^d, f 7 x = y ∧
      ∃ z < 2^d, f 7 y = z ∧ f 7 z ≠ 0) ↔ word d ≠ 0
  constructor
  · rintro ⟨hm,x,hx,ha,y,hy,hb,z,hz,hc,ne⟩
    intro zero
    apply ne
    unfold f at ha hb hc ⊢
    rw [g.read 7 (by omega) z hz,← hc,g.read 7 (by omega) y hy,← hb,g.read 7 (by omega) x hx,
      ← ha,g.read 8 (by omega) 64 hm]
    exact zero
  · intro ne
    have hm := word_size ne
    let T := tables d
    let x := T.mul 8 64
    let y := T.mul 7 x
    let z := T.mul 7 y
    refine ⟨hm,x,T.mul_lt _ _,g.read _ (by omega) _ (by omega),
      y,T.mul_lt _ _,g.read 7 (by omega) x (T.mul_lt _ _),
      z,T.mul_lt _ _,g.read 7 (by omega) y (T.mul_lt _ _),?_⟩
    change cell (2^d) b t 7 z ≠ 0
    rw [g.read 7 (by omega) z (T.mul_lt _ _)]
    exact ne

#print axioms seventeen_spec
#print axioms word_spec
end Q5Bounds.Cert
