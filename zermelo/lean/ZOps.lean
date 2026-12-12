import ZDivisionLaw
/-! The six arithmetical operations translated into pure formulas. -/
set_option autoImplicit false
namespace Zerm

namespace SF
variable {α : Type}

def minus (x y z : α) :=
  ((mem x y).conj (zero z)).disj (add z y x)
def division (x y q r : α) :=
  ((zero y).conj ((zero q).conj (eq x r))).disj
    ((mem r y).conj (exN ((mul (some y) (some q) none).conj (add (some r) none (some x)))))
def quotient (x y z : α) := exN (division (some x) (some y) (some z) none)
def modulo (x y z : α) := exN (division (some x) (some y) none (some z))
def operation (o : ZOmega.Op) (x y z : α) : SF α :=
  match o with
  | .add => add x y z
  | .mul => mul x y z
  | .pow => pow x y z
  | .sub => minus x y z
  | .div => quotient x y z
  | .mod => modulo x y z
end SF

namespace World
variable (W : World) {α : Type}

def Minus (x y z : W.D) :=
  W.mem x y ∧ W.Zero z ∨ W.Add z y x
def Division (x y q r : W.D) :=
  W.Zero y ∧ W.Zero q ∧ x = r ∨
  W.mem r y ∧ ∃ t, W.Natural t ∧ W.Mul y q t ∧ W.Add r t x
def Op (o : ZOmega.Op) (x y z : W.D) : Prop :=
  match o with
  | .add => W.Add x y z
  | .mul => W.Mul x y z
  | .pow => W.Pow x y z
  | .sub => W.Minus x y z
  | .div => ∃ r, W.Natural r ∧ W.Division x y z r
  | .mod => ∃ q, W.Natural q ∧ W.Division x y q z

theorem sat_division (x y q r : α) (v : α → W.D) :
    W.sat (SF.division x y q r) v ↔ W.Division (v x) (v y) (v q) (v r) := by
  simp only [SF.division,sat_disj,sat_zero,sat,sat_exN,W.readMul,W.readAdd];rfl
theorem sat_op (o : ZOmega.Op) (x y z : α) (v : α → W.D) :
    W.sat (SF.operation o x y z) v ↔ W.Op o (v x) (v y) (v z) := by
  cases o with
  | add => exact W.readAdd x y z v
  | mul => exact W.readMul x y z v
  | pow => exact W.readPow x y z v
  | sub =>
    rw [SF.operation,SF.minus,sat_disj,sat,sat,sat_zero,W.readAdd]
    rfl
  | div | mod =>
    simp only [SF.operation,SF.quotient,SF.modulo,sat_exN,sat_division];rfl
end World

namespace Deck
variable (A : Deck)

theorem zeroNat (x : A.M.Num) : A.world.Zero (A.nat x) ↔ x = A.M.zero :=
  (A.zero_iff _).trans ⟨fun h => A.natInj h,congrArg _⟩

theorem divisionNat (x y q r : A.M.Num) :
    A.world.Division (A.nat x) (A.nat y) (A.nat q) (A.nat r) ↔
      A.M.op .div x y = q ∧ A.M.op .mod x y = r := by
  have ar := NumLaw.arith A.pi
  constructor
  · rintro (⟨e,h,k⟩|⟨l,t,b,u,v⟩)
    · have g := (A.zeroNat y).mp e
      rw [g,ar.divZ,ar.modZ]
      exact ⟨((A.zeroNat q).mp h).symm,A.natInj k⟩
    obtain ⟨s,rfl⟩ := (A.natural t).mp b
    obtain rfl := (A.mulNat ..).mp u
    exact NumLaw.divide A.pi x y q r ((A.natLtIff ..).mp l) ((A.addNat ..).mp v)
  rintro ⟨rfl,rfl⟩
  by_cases e : y = A.M.zero
  · subst y
    rw [ar.divZ,ar.modZ]
    exact .inl ⟨A.natZero,A.natZero,rfl⟩
  exact .inr ⟨A.natLt (NumLaw.residSmall A.pi x y e),_,A.nn _,
    (A.mulNat ..).mpr rfl,(A.addNat ..).mpr (ar.division x y)⟩

theorem opNat (o : ZOmega.Op) (x y z : A.M.Num) :
    A.world.Op o (A.nat x) (A.nat y) (A.nat z) ↔ A.M.op o x y = z := by
  cases o with
  | add => exact A.addNat ..
  | mul => exact A.mulNat ..
  | pow => exact A.powNat ..
  | sub =>
    exact (or_congr (and_congr (A.natLtIff x y) (A.zeroNat z))
      (A.addNat z y x)).trans (NumLaw.subtract A.pi x y z).symm
  | div =>
    constructor
    · rintro ⟨r,h,p⟩
      obtain ⟨k,rfl⟩ := (A.natural r).mp h
      exact ((A.divisionNat ..).mp p).1
    exact fun h => ⟨_,A.nn _,(A.divisionNat ..).mpr ⟨h,rfl⟩⟩
  | mod =>
    constructor
    · rintro ⟨q,h,p⟩
      obtain ⟨k,rfl⟩ := (A.natural q).mp h
      exact ((A.divisionNat ..).mp p).2
    exact fun h => ⟨_,A.nn _,(A.divisionNat ..).mpr ⟨rfl,h⟩⟩
end Deck
end Zerm
