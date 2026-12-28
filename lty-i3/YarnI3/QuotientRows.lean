import F1PA.LabelSchemes

/-! Extensional sets on an arbitrary rich board. Outside W the quotient map takes the value of a fixed good label. -/
namespace YarnI3
open F1PA.Labels F1PA.Labels.Board
open LTF.B LTF.B.Fm
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 9000
variable {X Y Z : Type} {B : Board X} {C : Board Y} {f : X → Y} {n : Nat}


open scoped Classical

structure RowModel (B : Board X) where
  rich : B.Rich
  o : X
  good : B.W o

namespace RowModel
variable (M : RowModel B)

def fromLabel (H : B.Rich) (x : X) : RowModel B :=
  ⟨H,(H.empty x).choose,(H.empty x).choose_spec.1⟩

def setoid : Setoid {x // B.W x} where
  r x y := B.Sim x.val y.val
  iseqv := ⟨fun _ => M.rich.refl _,fun h => M.rich.symm h,fun h k => M.rich.trans h k⟩

abbrev Set := Quotient M.setoid

def norm (x : X) : {x // B.W x} :=
  if h : B.W x then ⟨x,h⟩ else ⟨M.o,M.good⟩

def val (x : X) : M.Set := Quotient.mk M.setoid (M.norm x)

theorem norm_good {x : X} (p : B.W x) : M.norm x = ⟨x,p⟩ := dite_eq_left p

def mem : M.Set → M.Set → Prop :=
  Quotient.lift₂ (fun x y => B.Member x.val y.val)
    (fun _ _ _ _ h k => propext (M.rich.respects h k))

theorem eq (x y : X) : M.val x = M.val y ↔ B.Sim (M.norm x).val (M.norm y).val :=
  ⟨fun e => Quotient.exact e,fun h => Quotient.sound (s := M.setoid) (a := M.norm x) (b := M.norm y) h⟩

theorem member (x y : X) :
    M.mem (M.val x) (M.val y) ↔ B.Member (M.norm x).val (M.norm y).val := Iff.rfl

def collapse : Collapse B M.mem where
  toSet := M.val
  onto a := by
    induction a using Quotient.inductionOn with
    | _ x =>
      refine ⟨x.val,x.property,?_⟩
      unfold val
      rw [M.norm_good x.property]
  eq {x y} p q := by rw [M.eq,M.norm_good p,M.norm_good q]
  mem {x y} p q := by rw [M.member,M.norm_good p,M.norm_good q]

def Rel (x a : X) := (B.W x ∧ a = x) ∨ (¬B.W x ∧ a = M.o)

theorem rel (x a : X) : M.Rel x a ↔ a = (M.norm x).val := by
  by_cases h : B.W x <;> simp [Rel,norm,h]

end RowModel

end
end YarnI3
