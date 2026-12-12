import ZRoad
import CommonShift
/-! Arithmetic of the named numbers. Only the numerical sort of
    ZOmega.Model will be used. -/
set_option autoImplicit false
namespace Zerm
open ZOmega

def Cls {α : Type} (r : α → α → Prop) := { p : α → Prop // ∃ x, r x = p }

namespace Cls
variable {α : Type} {r : α → α → Prop}

def put (r : α → α → Prop) (i : α) : Cls r := ⟨r i,i,rfl⟩
noncomputable def get (x : Cls r) : α := Classical.choose x.property
@[simp] theorem back (x : Cls r) : put r (get x) = x :=
  Subtype.ext (Classical.choose_spec x.property)

theorem eq (h : Equivalence r) (x y : α) : put r x = put r y ↔ r x y := by
  constructor
  · intro e
    have v : r x = r y := congrArg Subtype.val e
    rw [v]
    exact h.refl _
  · intro t
    apply Subtype.ext
    change r x = r y
    funext z
    exact propext ⟨h.trans (h.symm t),h.trans t⟩
end Cls

namespace Road
noncomputable section
variable (R : Road)

def atD (n i : Nat) := (R.stage n).digit i

theorem calculated (c : Calc) :
    ∃ k, R.Win (.rel .base k k) ∧ Ev fun n => R.atD n k = c.run (R.atD n) := by
  obtain ⟨m,g⟩ := R.meets (.compute c)
  obtain ⟨k,d,e⟩ := (show Room.Computed c _ from g)
  exact ⟨k,⟨m,d⟩,m,fun n h => e _ (R.goes h)⟩

def addr (c : Calc) := Classical.choose (R.calculated c)
theorem bottom (c : Calc) : R.Win (.rel .base (R.addr c) (R.addr c)) :=
  (Classical.choose_spec (R.calculated c)).1
theorem value (c : Calc) : Ev fun n => R.atD n (R.addr c) = c.run (R.atD n) :=
  (Classical.choose_spec (R.calculated c)).2

def sameNum (i j : Nat) := Ev fun n => R.atD n i = R.atD n j
theorem sameNumber : Equivalence R.sameNum where
  refl _ := Ev.all fun _ => rfl
  symm h := Ev.lift h fun _ e => e.symm
  trans h k := (Ev.both h k).lift fun _ e => e.1.trans e.2

abbrev Number := Cls R.sameNum
def num (i : Nat) : R.Number := Cls.put _ i
def cv (n : Nat) (x : R.Number) := R.atD n x.get
theorem backN (x : R.Number) : R.num x.get = x := Cls.back _
theorem numEq (i j : Nat) : R.num i = R.num j ↔ R.sameNum i j :=
  Cls.eq R.sameNumber _ _
theorem numStable (i j : Nat) :
    Ev fun n => R.num i = R.num j ↔ R.atD n i = R.atD n j := by
  have e : R.num i = R.num j ↔ R.Win (.rel .eqN i j) :=
    (R.numEq i j).trans (R.rel .eqN i j).symm
  exact (R.stable .eqN i j).lift fun _ u => e.trans u
theorem numAt (i : Nat) : Ev fun n => R.cv n (R.num i) = R.atD n i :=
  (R.numEq _ _).mp (R.backN (R.num i))
theorem eqStable (x y : R.Number) :
    Ev fun n => x = y ↔ R.cv n x = R.cv n y := by
  have s := R.numStable x.get y.get
  rw [R.backN,R.backN] at s
  exact s
theorem eqIff (x y : R.Number) : x = y ↔ Ev fun n => R.cv n x = R.cv n y :=
  ⟨fun h => Ev.all fun _ => congrArg _ h,
    fun h => ((R.eqStable x y).both h).elim fun _ t => t.1.mpr t.2⟩

def M : Model where
  D _ := R.Number
  zero := R.num (R.addr .zero)
  suc x := R.num (R.addr (.succ x.get))
  op o x y := R.num (R.addr (.bin o x.get y.get))
  mem _ _ _ := False

theorem atAddr (c : Calc) : Ev fun n => R.cv n (R.num (R.addr c)) = c.run (R.atD n) :=
  ((R.numAt _).both (R.value c)).lift fun _ h => h.1.trans h.2
theorem zeroAt : Ev fun n => R.cv n R.M.zero = 0 := R.atAddr .zero
theorem sucAt (x : R.Number) : Ev fun n => R.cv n (R.M.suc x) = R.cv n x + 1 :=
  R.atAddr (.succ x.get)
theorem opAt (o : Op) (x y : R.Number) :
    Ev fun n => R.cv n (R.M.op o x y) = o.run (R.cv n x) (R.cv n y) :=
  R.atAddr (.bin o x.get y.get)

theorem ltAt (x y : R.Number) : Ev fun n => R.M.lt x y ↔ R.cv n x < R.cv n y := by
  have f := R.eqStable (R.M.op .sub y x) R.M.zero
  exact ((f.both (R.opAt .sub y x)).both R.zeroAt).lift fun n h => by
    have e := not_congr h.1.1
    rw [h.1.2,h.2,Op.run] at e
    exact e.trans (show R.cv n y - R.cv n x ≠ 0 ↔ _ from by omega)

end
end Road
end Zerm
