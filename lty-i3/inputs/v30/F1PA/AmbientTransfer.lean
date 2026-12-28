import F1PA.AmbientMap
/-! Transfer of the fixed definitions via standard elementarity.
The arguments are the same six-slot environments as for rank maps. -/
namespace F1PA.Sets
open LTF.HUGE.Standard (PureZF)
open LTF.A.Model (Ops IsPA num S add le lt lt_succ_self lt_succ le_of_lt le_trans le_refl
  le_of_not_lt lt_of_lt_of_le lt_of_le_of_lt zero_le add_zero zero_add add_succ succ_add
  add_comm lt_trans add_le_add_left le_add_left le_add_right lt_irrefl not_lt_of_le
  zero_or_succ succ_inj)
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 6500
variable {X M I : Type} {r : X → X → Prop} {w v l k p g f u x y z a b c e j : X}
variable {Γ : Scope I X} [Ops M] {A : Presentation r w M}
variable {i n t m o d : M}


variable {θ δ η U V W G H Y s : X}
variable {B D E F J K L : X}
open LTF.HUGE.Standard.Template
open LTF.B (Fm)
open LTF.B.Fm (Holds setAt)
open LaverReflection (T Z N allZ exZ eqZ atZ memZ)

namespace Ambient
variable (R : Ambient r U V)
include R

theorem empty {x0 y0 : X}
    (h0 : R.act x0 y0)
    : Empty r x0 ↔ Empty r y0 := by
  let a : Nat → InSet r U := sixVars
    ⟨_,R.dom h0⟩ ⟨_,R.dom h0⟩ ⟨_,R.dom h0⟩ ⟨_,R.dom h0⟩ ⟨_,R.dom h0⟩ ⟨_,R.dom h0⟩
  let b : Nat → InSet r V := sixVars
    ⟨_,R.range h0⟩ ⟨_,R.range h0⟩ ⟨_,R.range h0⟩ ⟨_,R.range h0⟩ ⟨_,R.range h0⟩ ⟨_,R.range h0⟩
  have q : ∀ i, R.act (a i).val (b i).val := by
    intro i
    match i with
    | 0 => exact h0
    | 1 => exact h0
    | 2 => exact h0
    | 3 => exact h0
    | 4 => exact h0
    | _+5 => exact h0
  have k := R.carry_view q
    (view_Empty (r:=Rel r U)
      (show Slot (N 1) a (N 0) (a 0) from ⟨by decide,rfl⟩))
    (view_Empty (r:=Rel r V)
      (show Slot (N 1) b (N 0) (b 0) from ⟨by decide,rfl⟩))
  exact (R.src.empty (a 0)).symm.trans
    (k.trans (R.dst.empty (b 0)))

theorem succ {x0 x1 y0 y1 : X}
    (h0 : R.act x0 y0) (h1 : R.act x1 y1)
    : Succ r x0 x1 ↔ Succ r y0 y1 := by
  let a : Nat → InSet r U := sixVars
    ⟨_,R.dom h0⟩ ⟨_,R.dom h1⟩ ⟨_,R.dom h1⟩ ⟨_,R.dom h1⟩ ⟨_,R.dom h1⟩ ⟨_,R.dom h1⟩
  let b : Nat → InSet r V := sixVars
    ⟨_,R.range h0⟩ ⟨_,R.range h1⟩ ⟨_,R.range h1⟩ ⟨_,R.range h1⟩ ⟨_,R.range h1⟩ ⟨_,R.range h1⟩
  have q : ∀ i, R.act (a i).val (b i).val := by
    intro i
    match i with
    | 0 => exact h0
    | 1 => exact h1
    | 2 => exact h1
    | 3 => exact h1
    | 4 => exact h1
    | _+5 => exact h1
  have k := R.carry_view q
    (view_Succ (r:=Rel r U)
      (show Slot (N 2) a (N 0) (a 0) from ⟨by decide,rfl⟩)
      (show Slot (N 2) a (N 1) (a 1) from ⟨by decide,rfl⟩))
    (view_Succ (r:=Rel r V)
      (show Slot (N 2) b (N 0) (b 0) from ⟨by decide,rfl⟩)
      (show Slot (N 2) b (N 1) (b 1) from ⟨by decide,rfl⟩))
  exact (R.src.succ (a 0) (a 1)).symm.trans
    (k.trans (R.dst.succ (b 0) (b 1)))

theorem op {x0 x1 x2 y0 y1 y2 : X}
    (h0 : R.act x0 y0) (h1 : R.act x1 y1) (h2 : R.act x2 y2)
    : OP r x0 x1 x2 ↔ OP r y0 y1 y2 := by
  let a : Nat → InSet r U := sixVars
    ⟨_,R.dom h0⟩ ⟨_,R.dom h1⟩ ⟨_,R.dom h2⟩ ⟨_,R.dom h2⟩ ⟨_,R.dom h2⟩ ⟨_,R.dom h2⟩
  let b : Nat → InSet r V := sixVars
    ⟨_,R.range h0⟩ ⟨_,R.range h1⟩ ⟨_,R.range h2⟩ ⟨_,R.range h2⟩ ⟨_,R.range h2⟩ ⟨_,R.range h2⟩
  have q : ∀ i, R.act (a i).val (b i).val := by
    intro i
    match i with
    | 0 => exact h0
    | 1 => exact h1
    | 2 => exact h2
    | 3 => exact h2
    | 4 => exact h2
    | _+5 => exact h2
  have k := R.carry_view q
    (view_OP (r:=Rel r U)
      (show Slot (N 3) a (N 0) (a 0) from ⟨by decide,rfl⟩)
      (show Slot (N 3) a (N 1) (a 1) from ⟨by decide,rfl⟩)
      (show Slot (N 3) a (N 2) (a 2) from ⟨by decide,rfl⟩))
    (view_OP (r:=Rel r V)
      (show Slot (N 3) b (N 0) (b 0) from ⟨by decide,rfl⟩)
      (show Slot (N 3) b (N 1) (b 1) from ⟨by decide,rfl⟩)
      (show Slot (N 3) b (N 2) (b 2) from ⟨by decide,rfl⟩))
  exact (R.src.op (a 0) (a 1) (a 2)).symm.trans
    (k.trans (R.dst.op (b 0) (b 1) (b 2)))

theorem graph {x0 x1 x2 y0 y1 y2 : X}
    (h0 : R.act x0 y0) (h1 : R.act x1 y1) (h2 : R.act x2 y2)
    : At r x0 x1 x2 ↔ At r y0 y1 y2 := by
  let a : Nat → InSet r U := sixVars
    ⟨_,R.dom h0⟩ ⟨_,R.dom h1⟩ ⟨_,R.dom h2⟩ ⟨_,R.dom h2⟩ ⟨_,R.dom h2⟩ ⟨_,R.dom h2⟩
  let b : Nat → InSet r V := sixVars
    ⟨_,R.range h0⟩ ⟨_,R.range h1⟩ ⟨_,R.range h2⟩ ⟨_,R.range h2⟩ ⟨_,R.range h2⟩ ⟨_,R.range h2⟩
  have q : ∀ i, R.act (a i).val (b i).val := by
    intro i
    match i with
    | 0 => exact h0
    | 1 => exact h1
    | 2 => exact h2
    | 3 => exact h2
    | 4 => exact h2
    | _+5 => exact h2
  have k := R.carry_view q
    (view_At (r:=Rel r U)
      (show Slot (N 3) a (N 0) (a 0) from ⟨by decide,rfl⟩)
      (show Slot (N 3) a (N 1) (a 1) from ⟨by decide,rfl⟩)
      (show Slot (N 3) a (N 2) (a 2) from ⟨by decide,rfl⟩))
    (view_At (r:=Rel r V)
      (show Slot (N 3) b (N 0) (b 0) from ⟨by decide,rfl⟩)
      (show Slot (N 3) b (N 1) (b 1) from ⟨by decide,rfl⟩)
      (show Slot (N 3) b (N 2) (b 2) from ⟨by decide,rfl⟩))
  exact (R.src.graph (a 0) (a 1) (a 2)).symm.trans
    (k.trans (R.dst.graph (b 0) (b 1) (b 2)))

theorem maps {x0 x1 x2 y0 y1 y2 : X}
    (h0 : R.act x0 y0) (h1 : R.act x1 y1) (h2 : R.act x2 y2)
    : Maps r x0 x1 x2 ↔ Maps r y0 y1 y2 := by
  let a : Nat → InSet r U := sixVars
    ⟨_,R.dom h0⟩ ⟨_,R.dom h1⟩ ⟨_,R.dom h2⟩ ⟨_,R.dom h2⟩ ⟨_,R.dom h2⟩ ⟨_,R.dom h2⟩
  let b : Nat → InSet r V := sixVars
    ⟨_,R.range h0⟩ ⟨_,R.range h1⟩ ⟨_,R.range h2⟩ ⟨_,R.range h2⟩ ⟨_,R.range h2⟩ ⟨_,R.range h2⟩
  have q : ∀ i, R.act (a i).val (b i).val := by
    intro i
    match i with
    | 0 => exact h0
    | 1 => exact h1
    | 2 => exact h2
    | 3 => exact h2
    | 4 => exact h2
    | _+5 => exact h2
  have k := R.carry_view q
    (view_Maps (r:=Rel r U)
      (show Slot (N 3) a (N 0) (a 0) from ⟨by decide,rfl⟩)
      (show Slot (N 3) a (N 1) (a 1) from ⟨by decide,rfl⟩)
      (show Slot (N 3) a (N 2) (a 2) from ⟨by decide,rfl⟩))
    (view_Maps (r:=Rel r V)
      (show Slot (N 3) b (N 0) (b 0) from ⟨by decide,rfl⟩)
      (show Slot (N 3) b (N 1) (b 1) from ⟨by decide,rfl⟩)
      (show Slot (N 3) b (N 2) (b 2) from ⟨by decide,rfl⟩))
  exact (R.src.maps (a 0) (a 1) (a 2)).symm.trans
    (k.trans (R.dst.maps (b 0) (b 1) (b 2)))

theorem lang {x0 x1 y0 y1 : X}
    (h0 : R.act x0 y0) (h1 : R.act x1 y1)
    (pl : ∃ l, r l U ∧ Lang r x0 l) (pu : ∃ l, r l V ∧ Lang r y0 l)
    : Lang r x0 x1 ↔ Lang r y0 y1 := by
  let a : Nat → InSet r U := sixVars
    ⟨_,R.dom h0⟩ ⟨_,R.dom h1⟩ ⟨_,R.dom h1⟩ ⟨_,R.dom h1⟩ ⟨_,R.dom h1⟩ ⟨_,R.dom h1⟩
  let b : Nat → InSet r V := sixVars
    ⟨_,R.range h0⟩ ⟨_,R.range h1⟩ ⟨_,R.range h1⟩ ⟨_,R.range h1⟩ ⟨_,R.range h1⟩ ⟨_,R.range h1⟩
  have q : ∀ i, R.act (a i).val (b i).val := by
    intro i
    match i with
    | 0 => exact h0
    | 1 => exact h1
    | 2 => exact h1
    | 3 => exact h1
    | 4 => exact h1
    | _+5 => exact h1
  have k := R.carry_view q
    (view_Lang (r:=Rel r U)
      (show Slot (N 2) a (N 0) (a 0) from ⟨by decide,rfl⟩)
      (show Slot (N 2) a (N 1) (a 1) from ⟨by decide,rfl⟩))
    (view_Lang (r:=Rel r V)
      (show Slot (N 2) b (N 0) (b 0) from ⟨by decide,rfl⟩)
      (show Slot (N 2) b (N 1) (b 1) from ⟨by decide,rfl⟩))
  exact (R.src.lang (a 0) (a 1) pl).symm.trans
    (k.trans (R.dst.lang (b 0) (b 1) pu))

theorem table {x0 x1 x2 x3 y0 y1 y2 y3 : X}
    (h0 : R.act x0 y0) (h1 : R.act x1 y1) (h2 : R.act x2 y2) (h3 : R.act x3 y3)
    : Table r x0 x1 x2 x3 ↔ Table r y0 y1 y2 y3 := by
  let a : Nat → InSet r U := sixVars
    ⟨_,R.dom h0⟩ ⟨_,R.dom h1⟩ ⟨_,R.dom h2⟩ ⟨_,R.dom h3⟩ ⟨_,R.dom h3⟩ ⟨_,R.dom h3⟩
  let b : Nat → InSet r V := sixVars
    ⟨_,R.range h0⟩ ⟨_,R.range h1⟩ ⟨_,R.range h2⟩ ⟨_,R.range h3⟩ ⟨_,R.range h3⟩ ⟨_,R.range h3⟩
  have q : ∀ i, R.act (a i).val (b i).val := by
    intro i
    match i with
    | 0 => exact h0
    | 1 => exact h1
    | 2 => exact h2
    | 3 => exact h3
    | 4 => exact h3
    | _+5 => exact h3
  have k := R.carry_view q
    (view_Table (r:=Rel r U)
      (show Slot (N 4) a (N 0) (a 0) from ⟨by decide,rfl⟩)
      (show Slot (N 4) a (N 1) (a 1) from ⟨by decide,rfl⟩)
      (show Slot (N 4) a (N 2) (a 2) from ⟨by decide,rfl⟩)
      (show Slot (N 4) a (N 3) (a 3) from ⟨by decide,rfl⟩))
    (view_Table (r:=Rel r V)
      (show Slot (N 4) b (N 0) (b 0) from ⟨by decide,rfl⟩)
      (show Slot (N 4) b (N 1) (b 1) from ⟨by decide,rfl⟩)
      (show Slot (N 4) b (N 2) (b 2) from ⟨by decide,rfl⟩)
      (show Slot (N 4) b (N 3) (b 3) from ⟨by decide,rfl⟩))
  exact (R.src.table (a 0) (a 1) (a 2) (a 3)).symm.trans
    (k.trans (R.dst.table (b 0) (b 1) (b 2) (b 3)))


end Ambient

end
end F1PA.Sets

