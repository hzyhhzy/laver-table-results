import YarnI3.Truth

/-! Rank-zero tests for local data. A comparison preserves the bottom number if present, without imposing any condition on the number field at a higher cell. -/
namespace YarnI3
open YarnI3.Dyadic F1PA.Machine Scene LTF.HUGE.Finite Label
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 9000
variable {H : Periods} {P Q S T : Domain H} {W : Scene H} {i j k : W.Ix}
  {n m a q : Nat}

theorem congrArg₂ {X Y Z : Sort _} (f : X → Y → Z) {x x' y y'} (e : x = x') (k : y = y') :
    f x y = f x' y' := by subst x' y'; rfl

namespace SortOf
variable {A B C D : SortOf H} {u : Coordinated P}

structure Atom (A : SortOf H) where
  test : ∀ {W : Scene H}, (A.dom W).α → Prop
  shift : ∀ {W : Scene H} {i j} {D : W.Route i j} {u v x},
    (A.dom W).ok i u x → Slot D u v →
      (test ((A.dom W).move D u v x) ↔ test x)
  same : ∀ {W : Scene H} {i u x y}, (A.dom W).ok i u x → (A.dom W).ok i u y →
    A.cmp.le i u x y → (test x ↔ test y)

namespace Atom
variable (t : Atom A)

def yes : Request A.dom :=
  ⟨0,fun _ => ⟨fun _ _ x => t.test x,fun g s => (t.shift g s.slot).mpr⟩⟩
def no : Request A.dom :=
  ⟨0,fun _ => ⟨fun _ _ x => ¬ t.test x,fun g s => mt (t.shift g s.slot).mp⟩⟩

def form : Formula A where
  data := ⟨t.yes,t.no⟩
  mono := ⟨fun g h c _ => (t.same g h c).mp,fun g h c _ => mt (t.same g h c).mpr⟩
  good := fun p _ => p.iff_neg

theorem meaning (v : Env u A) :
    v.holds t.form ↔ u.yes (fun r => t.test (v.val r)) := Iff.rfl

def eqCell (H : Periods) : Atom ((cell H).prod (cell H)) where
  test := fun x => x.1 = x.2
  shift := fun {_ _ _ D _ _ _} g s => ⟨Cell.inj g.1 g.2 s,fun h => congrArg (Cell.map D) h⟩
  same := fun _ _ p => by rw [show _ = _ from p.1,show _ = _ from p.2]

def below (H : Periods) : Atom ((cell H).prod (cell H)) where
  test := fun x => Cell.below x.1 x.2
  shift := fun g s => Cell.below_iff g.1 g.2 s
  same := fun _ _ p => by rw [show _ = _ from p.1,show _ = _ from p.2]

def digit (x : Label W) : Option Nat := match x.cell with
  | .bottom => some x.num
  | .upper .. => none

theorem digit_shift {i j : W.Ix} {D : W.Route i j} {x : Label W} {m n : Nat}
    (g : ok i m x) (s : Slot D m n) : digit (move D m n x) = digit x := by
  unfold digit
  rw [g.place s]
  cases h : x.cell with
  | bottom => rw [g.form.count s h]; rfl
  | upper => rfl

theorem digit_same {i : W.Ix} {m : Nat} {x y : Label W} (p : Pre i m x y) :
    digit x = digit y := by
  unfold digit
  rw [← p.same]
  cases h : x.cell with
  | bottom => rw [p.digits h]
  | upper => rfl

def size (H : Periods) (p : Option Nat → Prop) : Atom (obj H) where
  test := fun x => p (digit x)
  shift := fun g s => iff_of_eq (congrArg p (digit_shift g s))
  same := fun _ _ t => iff_of_eq (congrArg p (digit_same t))

def compare (H : Periods) (p : Option Nat → Option Nat → Prop) : Atom (pair H) where
  test := fun x => p (digit x.1) (digit x.2)
  shift := fun g s => iff_of_eq (congrArg₂ p (digit_shift g.1 s) (digit_shift g.2 s))
  same := fun _ _ t => iff_of_eq (congrArg₂ p (digit_same t.1) (digit_same t.2))

def before (x y : Option Nat) := ∃ n m : Nat, x = some n ∧ y = some m ∧ n < m

def numbered (H : Periods) : Atom ((obj H).prod (number H)) where
  test := fun x => digit x.1 = some x.2
  shift := fun g s => iff_of_eq (congrArg (fun a => a = _) (digit_shift g.1 s))
  same := fun _ _ t => iff_of_eq (congrArg₂ (fun a b => a = some b) (digit_same t.1) t.2)

def arithmetic (H : Periods) (p : Nat → Nat → Prop) :
    Atom ((number H).prod (number H)) where
  test := fun x => p x.1 x.2
  shift := fun _ _ => Iff.rfl
  same := fun _ _ t => iff_of_eq (congrArg₂ p t.1 t.2)

end Atom

end SortOf

end
end YarnI3
