import LowStandard
import ThirdPeriods

noncomputable section
open Cardinal Set
open scoped Classical
set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace ThreeHuge
universe u
variable {O : Type u} [LinearOrder O] [OrderTop O] [OrderBot O] [WellFoundedLT O]
open Q5Bounds.FiniteTable Q5Bounds.ThirdBarrier Slice

def Slice.Target.index : Target → Nat
  | .eight => 7
  | .sixteen => 15

namespace Tree.LowChart
variable (C : LowChart O)
local notation "J" => Q5Bounds.FiniteTable.act Q5Bounds.tables C.m
local notation "δ" => C.pt

theorem alive {r : Target} (v : CutData C.g.val r) : J 1 r.index < C.m := by
  obtain ⟨α,β,γ,e,g,h⟩ := v.enough
  rw [←C.one] at e g h
  rw [C.c1,C.v1_0] at e
  have lt : δ r.index < γ := by
    cases r with
    | eight =>
      obtain ⟨b,c⟩ := g
      subst α β γ
      exact C.ju7
    | sixteen =>
      obtain ⟨b,c⟩ := g
      subst α β γ
      exact C.bar15
  have lived := C.before 1 lt h
  rw [C.read] at lived
  exact (act_le ..).lt_of_ne fun t => by rw [t,C.cap] at lived;exact lt_irrefl _ lived

end Tree.LowChart

namespace Slice

theorem Hyp.all {r : Target} (h : Hyp.{u} r) :
    ∀ l : Nat, l ≤ r.index → ∃ m, FirstAt 1 (2^(l+1)) m := by
  apply h.suffices
  intro O i j k l a v
  let g : Tree.State O := ⟨a,v.room.valid⟩
  obtain ⟨m,e⟩ := (Tree.algebra O).orderAt g
  let c : Tree.LowChart O := ⟨g,m,e,v.room⟩
  intro d hd
  exact ⟨_,cross_action ((act_mono Q5Bounds.tables m 1 hd).trans_lt (c.alive v))⟩

theorem q8 (h : Hyp.{u} .eight) : ∃ m, FirstAt 1 (2^8) m :=
  h.all 7 le_rfl

theorem q16 (h : Hyp.{u} .sixteen) : ∃ m, FirstAt 1 (2^16) m :=
  h.all 15 le_rfl

#print axioms q8
#print axioms q16

end Slice
end ThreeHuge
