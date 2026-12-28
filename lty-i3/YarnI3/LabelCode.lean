import YarnI3.CellGrade

/-! A set-sized representation of all finite-stage candidates. Recursive
references of negative polarity only range over strictly earlier layers.
No finiteness or computability claim about the ambient space of codes is
needed for external selection. -/
namespace YarnI3
open YarnI3.Dyadic F1PA.Machine LTF.HUGE.Finite Scene
noncomputable section
set_option maxHeartbeats 1800000
variable {H : Periods}

namespace Label

abbrev Col := Nat → Nat

structure Sheet (W : Scene H) (A : Type) where
  cell : Cell
  num : Nat
  bit : Bool → Prop
  read : Bool → Col → A → A → Prop
  later : ∀ {i j}, W.Route i j → Nat → Option A

def Layer (W : Scene H) (n : Nat) : Type :=
  Sheet W (Σ m : Fin n, Layer W m.val)
termination_by n
decreasing_by exact m.isLt

abbrev Part (W : Scene H) (n : Nat) := Σ m : Fin n, Layer W m.val

end Label

def Label (W : Scene H) := Σ n : Nat, Label.Layer W n

namespace Label
variable {W : Scene H} {i j k : W.Ix} {u v w : Nat} {D : W.Route i j} {E : W.Route j k}
  {x y z : Label W} {n : Nat}

def height (x : Label W) : Nat := x.1
def insert (a : Part W n) : Label W := ⟨a.1.val,a.2⟩
def trim (x : Label W) (h : x.height < n) : Part W n := ⟨⟨x.height,h⟩,x.2⟩

theorem insert_trim (h : x.height < n) : insert (trim x h) = x := rfl

def truncate (n : Nat) (x : Label W) : Option (Part W n) :=
  if h : x.height < n then some (trim x h) else none

def unpack (x : Label W) : Sheet W (Part W x.height) :=
  cast (Layer.eq_1 W x.height) x.2

def wrap (n : Nat) (a : Sheet W (Part W n)) : Label W :=
  ⟨n,cast (Layer.eq_1 W n).symm a⟩

private theorem restore {A B : Type} (e : A = B) (x : A) : cast e.symm (cast e x) = x := by
  cases e
  rfl

theorem unpack_wrap (a : Sheet W (Part W n)) : unpack (wrap n a) = a :=
  restore (Layer.eq_1 W n).symm a

def cell (x : Label W) := x.unpack.cell
def num (x : Label W) := x.unpack.num
def bit (x : Label W) := x.unpack.bit

def read (x : Label W) (b : Bool) (U : Col) (y z : Label W) : Prop :=
  if h : y.height < x.height ∧ z.height < x.height then
    x.unpack.read b U (trim y h.1) (trim z h.2)
  else b = false

open Classical in
def move (D : W.Route i j) (u v : Nat) (x : Label W) : Label W :=
  if Later i j u v then ((x.unpack.later D v).map insert).getD x else x

theorem self (L : W.Local i) (u : Nat) (x : Label W) : move L u u x = x := by
  have e : ¬ Later i i u u := fun h => h.elim (fun t => t rfl) (fun t => t rfl)
  simp only [move,e,↓reduceIte]

abbrev Plan (i : W.Ix) (u : Nat) :=
  ∀ {j} (D : W.Route i j) (v : Nat), Slot D u v → Later i j u v → Label W

open Classical in
def future (n : Nat) (p : Plan i u) {k j} (D : W.Route k j) (v : Nat) : Option (Part W n) :=
  if a : k = i then
    let E : W.Route i j := a ▸ D
    if g : Slot E u v ∧ Later i j u v then truncate n (p E v g.1 g.2) else none
  else none

def pack (i : W.Ix) (u : Nat) (c : Cell) (a : Nat) (B : Bool → Prop)
    (R : Bool → Col → Label W → Label W → Prop) (p : Plan i u) : Label W :=
  wrap (W.grade i u c) {
    cell := c
    num := a
    bit := B
    read := fun b U y z => R b U (insert y) (insert z)
    later := future (W.grade i u c) p }

variable {c : Cell} {a : Nat} {B : Bool → Prop}
  {R : Bool → Col → Label W → Label W → Prop} {p : Plan i u}

@[simp] theorem pack_height : (pack i u c a B R p).height = W.grade i u c := rfl

@[simp] theorem pack_cell : (pack i u c a B R p).cell = c := by
  simp only [cell,pack,unpack_wrap]

@[simp] theorem pack_num : (pack i u c a B R p).num = a := by
  simp only [num,pack,unpack_wrap]

@[simp] theorem pack_bit : (pack i u c a B R p).bit = B := by
  simp only [bit,pack,unpack_wrap]

theorem pack_read (l : y.height < W.grade i u c) (m : z.height < W.grade i u c)
    (b : Bool) (U : Col) : (pack i u c a B R p).read b U y z ↔ R b U y z := by
  unfold read
  have good := (show y.height < (pack i u c a B R p).height ∧ z.height < (pack i u c a B R p).height from ⟨l,m⟩)
  simp only [good]
  simp only [pack,unpack_wrap]
  rfl

theorem pack_move (s : Slot D u v) (t : Later i j u v)
    (l : (p D v s t).height < W.grade i u c) :
    move D u v (pack i u c a B R p) = p D v s t := by
  simp only [move,t,↓reduceIte,pack,unpack_wrap,future,s,and_self,↓reduceDIte,
    truncate,l]
  rfl

end Label
end
end YarnI3
