import CertSyntax
import CertFinite

/-!
# The actual bounded table checks

Register 0 is the numerical witness. Registers 1,2,3 hold the size and the
two parameters of a Gödel sequence. Registers 4 and up are local to a test.
-/
set_option autoImplicit false
namespace Q5Bounds.Cert
open Q5
open E (reg lit add mul)
def size : E := reg 1
def limit : E := add (reg 0) (lit 1)

def binaryCheck : P :=
  .and (.lt (lit 0) size)
    (.all 4 (add size (lit 1)) (.imp (.lt (lit 1) (reg 4))
      (.all 5 (add size (lit 1)) (.imp (.eq (mul (reg 4) (reg 5)) size)
        (.ex 6 (reg 4) (.eq (reg 4) (mul (lit 2) (reg 6))))))))

theorem readBinary (s : Store) : binaryCheck.holds s ↔ Binary (s 1) := by
  simp only [binaryCheck,P.holds,E.val,size]
  rfl

def atCell (x y v : E) : P :=
  .rem (reg 2) (add (mul (add (add (mul size x) y) (lit 1)) (reg 3)) (lit 1)) v

theorem readCell (x y v : E) (s : Store) :
    (atCell x y v).holds s ↔ cell (s 1) (s 2) (s 3) (x.val s) (y.val s) = v.val s := by
  simp only [atCell,P.holds,E.val,size]
  exact ⟨fun a => a.2,fun a => ⟨a ▸ Nat.mod_lt _ (Nat.succ_pos _),a⟩⟩

def rangeCheck : P :=
  .all 4 size (.all 5 size (.ex 6 size (atCell (reg 4) (reg 5) (reg 6))))

def oneCheck : P :=
  .all 4 size (.all 5 size (.imp (atCell (reg 4) (lit 1) (reg 5))
    (.or (.and (.eq (add (reg 4) (lit 1)) size) (.eq (reg 5) (lit 0)))
         (.and (.lt (add (reg 4) (lit 1)) size) (.eq (reg 5) (add (reg 4) (lit 1)))))))

def ldCheck : P :=
  .all 4 size (.all 5 size (.all 6 size
    (.all 7 size (.imp (atCell (reg 5) (reg 6) (reg 7))
      (.all 8 size (.imp (atCell (reg 4) (reg 5) (reg 8))
        (.all 9 size (.imp (atCell (reg 4) (reg 6) (reg 9))
          (.all 10 size (.imp (atCell (reg 4) (reg 7) (reg 10))
                            (atCell (reg 8) (reg 9) (reg 10))))))))))))

def tableCheck : P :=
  .and (.lt (lit 1) size) (.and rangeCheck (.and oneCheck ldCheck))

def Tests (m : Nat) (f : Nat → Nat → Nat) : Prop :=
  1 < m ∧
  (∀ x < m, ∀ y < m, ∃ i < m, f x y = i) ∧
  (∀ x < m, ∀ i < m, f x 1 = i → RightOne m x i) ∧
  ∀ x < m, ∀ y < m, ∀ z < m,
    ∀ i < m, f y z = i → ∀ j < m, f x y = j → ∀ k < m, f x z = k →
      ∀ u < m, f x i = u → f j k = u

theorem tests_good {m : Nat} {f : Nat → Nat → Nat} : Tests m f ↔ Good m f := by
  constructor
  · rintro ⟨lo,all,one,ld⟩
    have room (x) (hx : x < m) (y) (hy : y < m) : f x y < m := by
      obtain ⟨i,hi,r⟩ := all x hx y hy
      exact r.trans_lt hi
    refine ⟨lo,room,fun x hx => one x hx _ (room x hx 1 lo) rfl,?_⟩
    intro x hx y hy z hz
    exact (ld x hx y hy z hz _ (room y hy z hz) rfl _ (room x hx y hy) rfl
      _ (room x hx z hz) rfl _ (room x hx _ (room y hy z hz)) rfl).symm
  · rintro ⟨lo,room,one,ld⟩
    refine ⟨lo,fun x hx y hy => ⟨_,room x hx y hy,rfl⟩,?_,?_⟩
    · rintro x hx _ _ rfl
      exact one x hx
    · rintro x hx y hy z hz _ _ rfl _ _ rfl _ _ rfl _ _ rfl
      exact (ld x hx y hy z hz).symm

def grid (s : Store) := cell (s 1) (s 2) (s 3)

theorem readTable (s : Store) : tableCheck.holds s ↔ Good (s 1) (grid s) := by
  rw [← tests_good]
  simp only [tableCheck,rangeCheck,oneCheck,ldCheck,P.holds,E.val,size,readCell]
  rfl

def check (condition : P) : P :=
  .ex 1 limit (.ex 2 limit (.ex 3 limit
    (.and binaryCheck (.and tableCheck condition))))

def assign (w m b t : Nat) := put (put (put (fun _ => w) 1 m) 2 b) 3 t

theorem readCheck (p : P) (w : Nat) :
    Q5.Lower.witnessed (matrix (check p)) w ↔
      ∃ m < w+1, ∃ b < w+1, ∃ t < w+1,
        Binary m ∧ Good m (cell m b t) ∧ p.holds (assign w m b t) := by
  rw [read]
  simp only [check,P.holds,E.val,limit,readBinary,readTable]
  rfl

#print axioms readCheck
end Q5Bounds.Cert
