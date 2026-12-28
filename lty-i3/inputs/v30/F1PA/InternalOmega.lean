import F1PA.RecTotal

namespace F1PA.Sets
open LTF.HUGE.Standard (PureZF)
open LTF.HUGE.Standard.Template
open LTF.A.Model (Ops IsPA num S add mul pow lt val sat)
open Laver.Arith (Term Form)
open LaverReflection (T Z N inc exZ ex₂ allZ eqZ memZ joinZ andS impS notZ natZ finiteZ addZ mulZ powZ)
noncomputable section
set_option maxRecDepth 5000
set_option maxHeartbeats 1100000
variable {X M : Type} [Ops M] {r : X → X → Prop} {w l v j k p : X} {n : Nat}
variable {i a b c : T} {s : Nat → X} {x y z : X}

/-- Internal arithmetic, constructed in each pure ZF model.
The choices below just select witnesses of unique-existence lemmas. -/
structure World (X : Type) where
  rel : X → X → Prop
  w : X
  U : PureZF rel
  W : Omega rel w

namespace World
variable (A : World X)
abbrev NatIn := {x : X // A.rel x A.w}

def zero : A.NatIn :=
  let h := empty A.U A.w
  ⟨Classical.choose h,A.W.zero A.U (Classical.choose_spec h)⟩
theorem zero_ok : Empty A.rel A.zero.val := Classical.choose_spec (empty A.U A.w)

def next (x : A.NatIn) : A.NatIn :=
  let h := succ A.U x.val
  ⟨Classical.choose h,A.W.next A.U x.property (Classical.choose_spec h)⟩
theorem next_ok (x : A.NatIn) : Succ A.rel x.val (A.next x).val :=
  Classical.choose_spec (succ A.U x.val)

def numeral : Nat → A.NatIn
  | 0 => A.zero
  | i+1 => A.next (numeral i)

def plus (x y : A.NatIn) : A.NatIn :=
  let h := plus_total A.U A.W x.property y.property
  ⟨Classical.choose h,(Classical.choose_spec h).1⟩
def times (x y : A.NatIn) : A.NatIn :=
  let h := times_total A.U A.W x.property y.property
  ⟨Classical.choose h,(Classical.choose_spec h).1⟩
def power (x y : A.NatIn) : A.NatIn :=
  let h := power_total A.U A.W x.property y.property
  ⟨Classical.choose h,(Classical.choose_spec h).1⟩

theorem plus_ok (x y : A.NatIn) : Sum A.rel x.val y.val (A.plus x y).val :=
  (Classical.choose_spec (plus_total A.U A.W x.property y.property)).2
theorem times_ok (x y : A.NatIn) : Times A.rel x.val y.val (A.times x y).val :=
  (Classical.choose_spec (times_total A.U A.W x.property y.property)).2
theorem power_ok (x y : A.NatIn) : Exponent A.rel x.val y.val (A.power x y).val :=
  (Classical.choose_spec (power_total A.U A.W x.property y.property)).2
theorem nat (x : A.NatIn) : NatSet A.rel x.val := (A.W x.val).mp x.property

theorem plus_zero (x : A.NatIn) : A.plus x A.zero = x := by
  apply Subtype.ext
  exact (A.plus_ok x A.zero).unique A.U A.W (A.nat A.zero)
    (RecGraph.start A.U (B:=fun z => x.val = z) (F:=Succ A.rel) A.zero_ok rfl)
theorem plus_next (x y : A.NatIn) : A.plus x (A.next y) = A.next (A.plus x y) := by
  apply Subtype.ext
  exact (A.plus_ok x _).unique A.U A.W (A.nat (A.next y))
    (RecGraph.next A.U (B:=fun z => x.val = z) (F:=Succ A.rel)
      (A.plus_ok x y) (A.next_ok y) (A.next_ok _))
theorem times_zero (x : A.NatIn) : A.times x A.zero = A.zero := by
  apply Subtype.ext
  exact (A.times_ok x _).unique A.U A.W x.property A.zero.property
    (RecGraph.start A.U (B:=Empty A.rel) (F:=fun a b => Sum A.rel a x.val b) A.zero_ok A.zero_ok)
theorem times_next (x y : A.NatIn) : A.times x (A.next y) = A.plus (A.times x y) x := by
  apply Subtype.ext
  exact (A.times_ok x _).unique A.U A.W x.property (A.next y).property
    (RecGraph.next A.U (B:=Empty A.rel) (F:=fun a b => Sum A.rel a x.val b)
      (A.times_ok x y) (A.next_ok y) (A.plus_ok _ x))
theorem power_zero (x : A.NatIn) : A.power x A.zero = A.next A.zero := by
  apply Subtype.ext
  exact (A.power_ok x _).unique A.U A.W x.property A.zero.property
    (RecGraph.start A.U (B:=UnitSet A.rel) (F:=fun a b => Times A.rel a x.val b)
      A.zero_ok ⟨_,A.zero_ok,A.next_ok A.zero⟩)
theorem power_next (x y : A.NatIn) : A.power x (A.next y) = A.times (A.power x y) x := by
  apply Subtype.ext
  exact (A.power_ok x _).unique A.U A.W x.property (A.next y).property
    (RecGraph.next A.U (B:=UnitSet A.rel) (F:=fun a b => Times A.rel a x.val b)
      (A.power_ok x y) (A.next_ok y) (A.times_ok _ x))

scoped instance ops : Ops A.NatIn where
  num := A.numeral
  add := A.plus
  mul := A.times
  pow := A.power
  lt := fun x y => A.rel x.val y.val

theorem succ_eq (x : A.NatIn) : S x = A.next x := by
  change A.plus x (A.next A.zero) = A.next x
  rw [A.plus_next,A.plus_zero]

theorem num_next (i : Nat) : (num (i+1) : A.NatIn) = S (num i) := by
  rw [A.succ_eq]; rfl

def presentation : Presentation A.rel A.w A.NatIn where
  bar := Subtype.val
  U := A.U
  omega := A.W
  mem := fun x => x.property
  full := fun z h => ⟨⟨z,h⟩,rfl⟩
  inj := fun e => Subtype.ext e
  numeral := A.num_next
  zero := A.zero_ok
  next := fun i => by rw [A.succ_eq]; exact A.next_ok _
  order := fun _ _ => Iff.rfl
  plus := fun a b z =>
    ⟨fun h => h.unique A.U A.W (A.nat b) (A.plus_ok a b),fun e => e.symm ▸ A.plus_ok a b⟩
  times := fun a b z =>
    ⟨fun h => h.unique A.U A.W a.property b.property (A.times_ok a b),
     fun e => e.symm ▸ A.times_ok a b⟩
  power := fun a b z =>
    ⟨fun h => h.unique A.U A.W a.property b.property (A.power_ok a b),
     fun e => e.symm ▸ A.power_ok a b⟩

end World

end
end F1PA.Sets

