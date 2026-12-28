import F1PA.TruthTotal
/-! Transfer the individual defining formulas between the two rank
substructures. Each fact is about all actual elements of those ranks. -/
namespace F1PA.Sets
open LTF.HUGE.Standard (PureZF)
open LTF.HUGE.Standard.Template
open LTF.B.Fm (setAt)
open LaverReflection (T Z N allZ exZ eqZ atZ memZ)
open LTF.A.Model (Ops IsPA num S le lt le_refl lt_succ_self)
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000
variable {X M I : Type} {r : X → X → Prop} {w v l k p g f u x y z a b c e j : X}
variable {Γ : (I → X) → Prop} {P Q : I → Prop}
variable [Ops M]
variable {θ δ η U V W G H Y d q o s t : X}
variable {a' b' c' f' g' : X}
variable {B D F J K : X}
variable {α β γ δ' ρ σ τ φ χ ψ ζ ξ μ ν ι π : InSet r V}
variable {n m i S₁ S₂ T₁ T₂ P₁ P₂ N₁ N₂ : X}

structure RankMap (r : X → X → Prop) (F U V : X) : Prop where
  src : Frame r U
  dst : Frame r V
  elem : Elem r F U V

namespace RankMap
variable (R : RankMap r F U V) [IsPA M] (A : Presentation r w M)
include R A

theorem empty {x0 y0 : X}
    (h0 : At r F x0 y0)
    : Empty r x0 ↔ Empty r y0 := by
  let a : Nat → InSet r U := sixVars
    ⟨_,R.elem.1.1.dom h0⟩ ⟨_,R.elem.1.1.dom h0⟩ ⟨_,R.elem.1.1.dom h0⟩ ⟨_,R.elem.1.1.dom h0⟩ ⟨_,R.elem.1.1.dom h0⟩ ⟨_,R.elem.1.1.dom h0⟩
  let b : Nat → InSet r V := sixVars
    ⟨_,R.elem.1.2 _ _ h0⟩ ⟨_,R.elem.1.2 _ _ h0⟩ ⟨_,R.elem.1.2 _ _ h0⟩ ⟨_,R.elem.1.2 _ _ h0⟩ ⟨_,R.elem.1.2 _ _ h0⟩ ⟨_,R.elem.1.2 _ _ h0⟩
  have q : ∀ i, At r F (a i).val (b i).val := by
    intro i
    match i with
    | 0 => exact h0
    | 1 => exact h0
    | 2 => exact h0
    | 3 => exact h0
    | 4 => exact h0
    | _+5 => exact h0
  have k := A.carry_view R.elem q
    (view_Empty (r:=Rel r U)
      (show Slot (N 1) a (N 0) (a 0) from ⟨by decide,rfl⟩))
    (view_Empty (r:=Rel r V)
      (show Slot (N 1) b (N 0) (b 0) from ⟨by decide,rfl⟩))
  exact (R.src.empty (a 0)).symm.trans
    (k.trans (R.dst.empty (b 0)))

theorem succ {x0 x1 y0 y1 : X}
    (h0 : At r F x0 y0) (h1 : At r F x1 y1)
    : Succ r x0 x1 ↔ Succ r y0 y1 := by
  let a : Nat → InSet r U := sixVars
    ⟨_,R.elem.1.1.dom h0⟩ ⟨_,R.elem.1.1.dom h1⟩ ⟨_,R.elem.1.1.dom h1⟩ ⟨_,R.elem.1.1.dom h1⟩ ⟨_,R.elem.1.1.dom h1⟩ ⟨_,R.elem.1.1.dom h1⟩
  let b : Nat → InSet r V := sixVars
    ⟨_,R.elem.1.2 _ _ h0⟩ ⟨_,R.elem.1.2 _ _ h1⟩ ⟨_,R.elem.1.2 _ _ h1⟩ ⟨_,R.elem.1.2 _ _ h1⟩ ⟨_,R.elem.1.2 _ _ h1⟩ ⟨_,R.elem.1.2 _ _ h1⟩
  have q : ∀ i, At r F (a i).val (b i).val := by
    intro i
    match i with
    | 0 => exact h0
    | 1 => exact h1
    | 2 => exact h1
    | 3 => exact h1
    | 4 => exact h1
    | _+5 => exact h1
  have k := A.carry_view R.elem q
    (view_Succ (r:=Rel r U)
      (show Slot (N 2) a (N 0) (a 0) from ⟨by decide,rfl⟩)
      (show Slot (N 2) a (N 1) (a 1) from ⟨by decide,rfl⟩))
    (view_Succ (r:=Rel r V)
      (show Slot (N 2) b (N 0) (b 0) from ⟨by decide,rfl⟩)
      (show Slot (N 2) b (N 1) (b 1) from ⟨by decide,rfl⟩))
  exact (R.src.succ (a 0) (a 1)).symm.trans
    (k.trans (R.dst.succ (b 0) (b 1)))

theorem op {x0 x1 x2 y0 y1 y2 : X}
    (h0 : At r F x0 y0) (h1 : At r F x1 y1) (h2 : At r F x2 y2)
    : OP r x0 x1 x2 ↔ OP r y0 y1 y2 := by
  let a : Nat → InSet r U := sixVars
    ⟨_,R.elem.1.1.dom h0⟩ ⟨_,R.elem.1.1.dom h1⟩ ⟨_,R.elem.1.1.dom h2⟩ ⟨_,R.elem.1.1.dom h2⟩ ⟨_,R.elem.1.1.dom h2⟩ ⟨_,R.elem.1.1.dom h2⟩
  let b : Nat → InSet r V := sixVars
    ⟨_,R.elem.1.2 _ _ h0⟩ ⟨_,R.elem.1.2 _ _ h1⟩ ⟨_,R.elem.1.2 _ _ h2⟩ ⟨_,R.elem.1.2 _ _ h2⟩ ⟨_,R.elem.1.2 _ _ h2⟩ ⟨_,R.elem.1.2 _ _ h2⟩
  have q : ∀ i, At r F (a i).val (b i).val := by
    intro i
    match i with
    | 0 => exact h0
    | 1 => exact h1
    | 2 => exact h2
    | 3 => exact h2
    | 4 => exact h2
    | _+5 => exact h2
  have k := A.carry_view R.elem q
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
    (h0 : At r F x0 y0) (h1 : At r F x1 y1) (h2 : At r F x2 y2)
    : At r x0 x1 x2 ↔ At r y0 y1 y2 := by
  let a : Nat → InSet r U := sixVars
    ⟨_,R.elem.1.1.dom h0⟩ ⟨_,R.elem.1.1.dom h1⟩ ⟨_,R.elem.1.1.dom h2⟩ ⟨_,R.elem.1.1.dom h2⟩ ⟨_,R.elem.1.1.dom h2⟩ ⟨_,R.elem.1.1.dom h2⟩
  let b : Nat → InSet r V := sixVars
    ⟨_,R.elem.1.2 _ _ h0⟩ ⟨_,R.elem.1.2 _ _ h1⟩ ⟨_,R.elem.1.2 _ _ h2⟩ ⟨_,R.elem.1.2 _ _ h2⟩ ⟨_,R.elem.1.2 _ _ h2⟩ ⟨_,R.elem.1.2 _ _ h2⟩
  have q : ∀ i, At r F (a i).val (b i).val := by
    intro i
    match i with
    | 0 => exact h0
    | 1 => exact h1
    | 2 => exact h2
    | 3 => exact h2
    | 4 => exact h2
    | _+5 => exact h2
  have k := A.carry_view R.elem q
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
    (h0 : At r F x0 y0) (h1 : At r F x1 y1) (h2 : At r F x2 y2)
    : Maps r x0 x1 x2 ↔ Maps r y0 y1 y2 := by
  let a : Nat → InSet r U := sixVars
    ⟨_,R.elem.1.1.dom h0⟩ ⟨_,R.elem.1.1.dom h1⟩ ⟨_,R.elem.1.1.dom h2⟩ ⟨_,R.elem.1.1.dom h2⟩ ⟨_,R.elem.1.1.dom h2⟩ ⟨_,R.elem.1.1.dom h2⟩
  let b : Nat → InSet r V := sixVars
    ⟨_,R.elem.1.2 _ _ h0⟩ ⟨_,R.elem.1.2 _ _ h1⟩ ⟨_,R.elem.1.2 _ _ h2⟩ ⟨_,R.elem.1.2 _ _ h2⟩ ⟨_,R.elem.1.2 _ _ h2⟩ ⟨_,R.elem.1.2 _ _ h2⟩
  have q : ∀ i, At r F (a i).val (b i).val := by
    intro i
    match i with
    | 0 => exact h0
    | 1 => exact h1
    | 2 => exact h2
    | 3 => exact h2
    | 4 => exact h2
    | _+5 => exact h2
  have k := A.carry_view R.elem q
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
    (h0 : At r F x0 y0) (h1 : At r F x1 y1)
    (pl : ∃ l, r l U ∧ Lang r x0 l) (pu : ∃ l, r l V ∧ Lang r y0 l)
    : Lang r x0 x1 ↔ Lang r y0 y1 := by
  let a : Nat → InSet r U := sixVars
    ⟨_,R.elem.1.1.dom h0⟩ ⟨_,R.elem.1.1.dom h1⟩ ⟨_,R.elem.1.1.dom h1⟩ ⟨_,R.elem.1.1.dom h1⟩ ⟨_,R.elem.1.1.dom h1⟩ ⟨_,R.elem.1.1.dom h1⟩
  let b : Nat → InSet r V := sixVars
    ⟨_,R.elem.1.2 _ _ h0⟩ ⟨_,R.elem.1.2 _ _ h1⟩ ⟨_,R.elem.1.2 _ _ h1⟩ ⟨_,R.elem.1.2 _ _ h1⟩ ⟨_,R.elem.1.2 _ _ h1⟩ ⟨_,R.elem.1.2 _ _ h1⟩
  have q : ∀ i, At r F (a i).val (b i).val := by
    intro i
    match i with
    | 0 => exact h0
    | 1 => exact h1
    | 2 => exact h1
    | 3 => exact h1
    | 4 => exact h1
    | _+5 => exact h1
  have k := A.carry_view R.elem q
    (view_Lang (r:=Rel r U)
      (show Slot (N 2) a (N 0) (a 0) from ⟨by decide,rfl⟩)
      (show Slot (N 2) a (N 1) (a 1) from ⟨by decide,rfl⟩))
    (view_Lang (r:=Rel r V)
      (show Slot (N 2) b (N 0) (b 0) from ⟨by decide,rfl⟩)
      (show Slot (N 2) b (N 1) (b 1) from ⟨by decide,rfl⟩))
  exact (R.src.lang (a 0) (a 1) pl).symm.trans
    (k.trans (R.dst.lang (b 0) (b 1) pu))

theorem table {x0 x1 x2 x3 y0 y1 y2 y3 : X}
    (h0 : At r F x0 y0) (h1 : At r F x1 y1) (h2 : At r F x2 y2) (h3 : At r F x3 y3)
    : Table r x0 x1 x2 x3 ↔ Table r y0 y1 y2 y3 := by
  let a : Nat → InSet r U := sixVars
    ⟨_,R.elem.1.1.dom h0⟩ ⟨_,R.elem.1.1.dom h1⟩ ⟨_,R.elem.1.1.dom h2⟩ ⟨_,R.elem.1.1.dom h3⟩ ⟨_,R.elem.1.1.dom h3⟩ ⟨_,R.elem.1.1.dom h3⟩
  let b : Nat → InSet r V := sixVars
    ⟨_,R.elem.1.2 _ _ h0⟩ ⟨_,R.elem.1.2 _ _ h1⟩ ⟨_,R.elem.1.2 _ _ h2⟩ ⟨_,R.elem.1.2 _ _ h3⟩ ⟨_,R.elem.1.2 _ _ h3⟩ ⟨_,R.elem.1.2 _ _ h3⟩
  have q : ∀ i, At r F (a i).val (b i).val := by
    intro i
    match i with
    | 0 => exact h0
    | 1 => exact h1
    | 2 => exact h2
    | 3 => exact h3
    | 4 => exact h3
    | _+5 => exact h3
  have k := A.carry_view R.elem q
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

end RankMap
end
end F1PA.Sets
