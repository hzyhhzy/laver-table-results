import YarnI3.Atoms

/-! Ordinary label equality ignores candidate codes. It compares the cell and bottom value and allows substitution in each of the three positions of the reading relation. -/
namespace YarnI3
open YarnI3.Dyadic F1PA.Machine Scene LTF.HUGE.Finite Label
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 9000
variable {H : Periods} {P Q S T : Domain H} {W : Scene H} {i j k : W.Ix}
  {n m a q : Nat}

namespace SortOf
variable {A B C D : SortOf H} {u : Coordinated P}

abbrev Raw (u : Coordinated P) := Env u (obj H)

namespace Env
variable (x y z : Raw u)

abbrev label (a : Run P) : Label a.W := x.val a
abbrev place (x : Raw u) := x.arg.cell
theorem full : u.Full x.arg := x.good
theorem free : u.Free x.place := u.mono x.full (fun _ a => a.2)
theorem valid (a : Run P) : ok a.i (a.U 0) (x.label a) := x.arg.valid a

def R := u.Reads true x.arg y.arg z.arg
def Lower := u.Below x.place y.place
def AtMost := u.Le x.place y.place
def Same := u.Same x.place y.place
def Digits (p : Option Nat → Option Nat → Prop) :=
  u.yes (fun a => p (Atom.digit (x.label a)) (Atom.digit (y.label a)))
def HasNumber (d : Option Nat → Prop) := u.yes (fun a => d (Atom.digit (x.label a)))

def SameRead := ∀ p q : Raw u, (x.R p q ↔ y.R p q) ∧ (p.R x q ↔ p.R y q) ∧
  (p.R q x ↔ p.R q y)
def Equiv := x.Same y ∧ x.Digits y Eq ∧ x.SameRead y

def child (zero x y : Raw u) := y.R zero x ∨ x.Digits y Atom.before

theorem raw_pair (v : Env u A) (w : Env u B) (f : Formula (A.prod B)) :
    (v.pair w).holds f ↔ u.yes (fun r => (f.data.pos.test r.W).holds r.i r.U (v.val r,w.val r)) := by
  apply u.congr
  intro r
  exact iff_of_eq (congrArg ((f.data.pos.test r.W).holds r.i r.U) (v.at_pair w r))

end Env

namespace Formula
variable (x y z : Term A (obj H))

def same := (Atom.eqCell H).form.pull (((Term.cellAt H).comp x).pair ((Term.cellAt H).comp y))
def lower := (Atom.below H).form.pull (((Term.cellAt H).comp x).pair ((Term.cellAt H).comp y))
def digits (p : Option Nat → Option Nat → Prop) := (Atom.compare H p).form.pull (x.pair y)
def isNum (p : Option Nat → Prop) := (Atom.size H p).form.pull x
def member (zero x y : Term A (obj H)) := (tri y zero x).or (digits x y Atom.before)

def replace (x y p q : Term A (obj H)) :=
  ((tri x p q).iff (tri y p q)).and
    (((tri p x q).iff (tri p y q)).and ((tri p q x).iff (tri p q y)))

def observe :=
  let p := (Term.snd A (obj H)).prev (obj H)
  let q := Term.snd (A.prod (obj H)) (obj H)
  ((replace ((x.prev (obj H)).prev (obj H)) ((y.prev (obj H)).prev (obj H)) p q).all).all

def equal := (same x y).and ((digits x y Eq).and (observe x y))

end Formula

namespace Env
variable (v : Env u A) (x y z : Term A (obj H))

theorem member : v.holds (Formula.member z x y) ↔
    child (v.via z) (v.via x) (v.via y) := v.or _ _

theorem same : v.holds (Formula.same x y) ↔ (v.via x).Same (v.via y) := Iff.rfl
theorem lower : v.holds (Formula.lower x y) ↔ (v.via x).Lower (v.via y) := Iff.rfl
theorem digits (p : Option Nat → Option Nat → Prop) :
    v.holds (Formula.digits x y p) ↔ (v.via x).Digits (v.via y) p := Iff.rfl
theorem isNum (p : Option Nat → Prop) :
    v.holds (Formula.isNum x p) ↔ (v.via x).HasNumber p := Iff.rfl

theorem replace (p q : Term A (obj H)) :
    v.holds (Formula.replace x y p q) ↔
      ((v.via x).R (v.via p) (v.via q) ↔ (v.via y).R (v.via p) (v.via q)) ∧
      ((v.via p).R (v.via x) (v.via q) ↔ (v.via p).R (v.via y) (v.via q)) ∧
      ((v.via p).R (v.via q) (v.via x) ↔ (v.via p).R (v.via q) (v.via y)) := by
  simp only [Formula.replace,v.and,v.iff,v.tri]
  exact Iff.rfl

end Env

end SortOf

end
end YarnI3
