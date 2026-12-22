import Rich.Lower
import ThirdEntrance

noncomputable section
open Cardinal Set
open scoped Classical
set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace ThreeHuge.Tree
universe u
variable {O : Type u} [LinearOrder O] [OrderTop O] [OrderBot O] [WellFoundedLT O]
variable {a b : Tree O} {x z t : O}

open Q5Bounds.FiniteTable
namespace Chart
variable (C : Chart O)
local notation "J" => Q5Bounds.FiniteTable.act Q5Bounds.tables C.m
local notation "δ" => C.pt
local notation "F" => C.row

set_option quotPrecheck false

local notation "j" => (F 1).act
local notation "B" => (F 2).act
local notation "R" => (F 3).act
local notation "U" => (F 4).act
local notation "V" => (F 5).act
local notation "P" => (F 6).act
local notation "Y" => (F 7).act
local notation "A" => δ C.mu
local notation "L" => δ C.K

open Q5Bounds.Q5.Lower

theorem LT {r s : Nat} (le : r ≤ C.m) (h : δ r < δ s) : r < s :=
  Nat.lt_of_not_ge fun e => h.not_ge (C.inc e le)

theorem locate :
    J 1 15 < Third.pivot Q5Bounds.tables C.m ∧
    Third.pivot Q5Bounds.tables C.m < Third.cut Q5Bounds.tables C.m ∧
    Third.cut Q5Bounds.tables C.m < J 1 16 ∧ J 1 16 < C.m := by
  have h := C.YYA
  have k := C.YYYstrict
  have l := C.YYYZ
  have v := C.smallJ (by decide : 16 ≤ 16)
  simp only [C.read] at h k l v
  rw [← C.cap] at v
  exact ⟨C.LT (act_le ..) h,C.LT (act_le ..) k,C.LT (act_le ..) l,C.LT (act_le ..) v⟩

end Chart
end ThreeHuge.Tree

namespace Q5Bounds.ThirdBarrier
open Q5.Lower FiniteTable
universe u

/-- All witnesses come from the same ordinary finite Laver table. -/
theorem location (h : ThreeHuge.H4.{u}) :
    ∃ m, act tables m 1 15 < Third.pivot tables m ∧
      Third.pivot tables m < Third.cut tables m ∧
      Third.cut tables m < act tables m 1 16 ∧ act tables m 1 16 < m ∧
      act tables m 1 (act tables m 1 4) < m := by
  apply h.suffices
  intro O i j k l a r
  let g : ThreeHuge.Tree.State O := ⟨a,r.valid⟩
  obtain ⟨m,e⟩ := (ThreeHuge.Tree.algebra O).orderAt g
  let c : ThreeHuge.Tree.Chart O := ⟨g,m,e,r⟩
  obtain ⟨p,q,s,t⟩ := c.locate
  exact ⟨m,p,q,s,t,c.chain.2.2.2.2⟩

#print axioms location

end Q5Bounds.ThirdBarrier
