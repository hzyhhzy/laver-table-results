import ZLoop
/-! Addition, multiplication and exponentiation as pure set formulas. -/
set_option autoImplicit false
namespace Zerm

namespace SF
variable {α : Type}
def inc : Step := fun {_} _ y z => next y z
def add (x y z : α) := loop inc x x y z
def incrementBy : Step := fun {_} x y z => add y x z
def mul (x y z : α) := ex ((zero none).conj
  (loop incrementBy (some x) none (some y) (some z)))
def scaleBy : Step := fun {_} x y z => mul y x z
def one (x : α) := ex ((zero none).conj (next none (some x)))
def pow (x y z : α) := ex ((one none).conj
  (loop scaleBy (some x) none (some y) (some z)))
end SF

namespace World
variable (W : World)
def Add (x y z : W.D) := W.Loop W.Next x y z
def Mul (x y z : W.D) := ∃ b, W.Zero b ∧ W.Loop (fun u v => W.Add u x v) b y z
def One (x : W.D) := ∃ b, W.Zero b ∧ W.Next b x
def Pow (x y z : W.D) := ∃ b, W.One b ∧ W.Loop (fun u v => W.Mul u x v) b y z

theorem readInc : W.Reads SF.inc (fun _ => W.Next) :=
  fun {_} _ y z e => W.sat_next y z e
theorem readAdd : W.Reads (@SF.add) W.Add :=
  fun {_} x y z e => W.sat_loop (s:=SF.inc) (S:=fun _ => W.Next) (fun {_} => W.readInc) x x y z e
theorem readIncrement : W.Reads SF.incrementBy (fun x y z => W.Add y x z) :=
  fun {_} x y z e => W.readAdd y x z e
theorem readMul : W.Reads (@SF.mul) W.Mul := by
  intro α x y z e
  simp only [SF.mul,sat,sat_zero,W.sat_loop (s:=SF.incrementBy) (S:=fun a u v => W.Add u a v) (fun {_} => W.readIncrement)];rfl
theorem readScale : W.Reads SF.scaleBy (fun x y z => W.Mul y x z) :=
  fun {_} x y z e => W.readMul y x z e
theorem sat_one {α : Type} (x : α) (e : α → W.D) :
    W.sat (SF.one x) e ↔ W.One (e x) := by
  simp only [SF.one,sat,sat_zero,sat_next];rfl
theorem readPow : W.Reads (@SF.pow) W.Pow := by
  intro α x y z e
  simp only [SF.pow,sat,sat_one,W.sat_loop (s:=SF.scaleBy) (S:=fun a u v => W.Mul u a v) (fun {_} => W.readScale)];rfl
end World

namespace Deck
variable (A : Deck)
theorem one_iff (X : A.Set) :
    A.world.One X ↔ X = A.nat (A.M.suc A.M.zero) := by
  constructor
  · rintro ⟨b,d,q⟩
    have t := (A.zero_iff _).mp d
    subst b
    exact (A.next_iff ..).mp q
  exact fun h => ⟨_,A.natZero,(A.next_iff ..).mpr h⟩

theorem addNat (x y z : A.M.Num) :
    A.world.Add (A.nat x) (A.nat y) (A.nat z) ↔ A.M.op .add x y = z := by
  have a := NumLaw.arith A.pi
  have e := A.iterate .add A.world.Next x y z (by
    intro i j;rw [a.addS];exact A.nextNat _ _)
  rw [a.addZ] at e
  exact e

theorem mulNat (x y z : A.M.Num) :
    A.world.Mul (A.nat x) (A.nat y) (A.nat z) ↔ A.M.op .mul x y = z := by
  have a := NumLaw.arith A.pi
  have e := A.iterate .mul (fun u v => A.world.Add u (A.nat x) v) x y z (by
    intro i j;rw [a.mulS];exact A.addNat _ _ _)
  rw [a.mulZ] at e
  constructor
  · rintro ⟨b,d,q⟩
    have t := (A.zero_iff _).mp d
    subst b;exact e.mp q
  exact fun h => ⟨_,A.natZero,e.mpr h⟩

theorem powNat (x y z : A.M.Num) :
    A.world.Pow (A.nat x) (A.nat y) (A.nat z) ↔ A.M.op .pow x y = z := by
  have a := NumLaw.arith A.pi
  have e := A.iterate .pow (fun u v => A.world.Mul u (A.nat x) v) x y z (by
    intro i j;rw [a.powS];exact A.mulNat _ _ _)
  rw [a.powZ] at e
  constructor
  · rintro ⟨b,d,q⟩
    have t := (A.one_iff _).mp d
    subst b;exact e.mp q
  exact fun h => ⟨_,(A.one_iff _).mpr rfl,e.mpr h⟩
end Deck
end Zerm
