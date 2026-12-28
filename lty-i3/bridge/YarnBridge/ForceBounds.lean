import YarnBridge.RankSyntax
import YarnBridge.FromBase
import YarnHu.LTF.CHOICE.TapeRank
import YarnHu.LTF.CHOICE.CollapseRegular
import YarnHu.LTF.CHOICE.CollapseChoice

/-! A regular rank has the closure required by the reader of nonstandard proofs. A well-order on every set gives the exact choice formula used by the comparison. -/
namespace YarnBridge
open F1PA.Sets
open LTF.HUGE.Standard (PureZF)
open LTF.B LTF.B.Fm
open LaverReflection (N T Z)
open LTF.CHOICE
open YarnI3 YarnI3.FiniteLift
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 10000
variable {X Y U : Type} {r : X → X → Prop} {s : Y → Y → Prop} {t : U → U → Prop}

variable (B : Base r) (Zf : PureZF r) {d : X}

include B Zf in
theorem closed (l : LTF.G.Limit r d)
    (strong : ∀ x, r x (B.stage d) → Collapse.RegularOn r x d) :
    Numeric.Closed r (B.stage d) := by
  intro x f h g
  let T := fun u b => ∃ y, LTF.G.Reads r f u y ∧ B.rank y = b
  have t : Collapse.Formula r T := by
    intro Γ _ u b m k
    apply TypedPure.ex
    exact .both (TypedPure.reads (.param f) m.wk .top) (B.rankDef .top k.wk)
  have all : ∀ u, r u x → ∃ b, r b d ∧ T u b := by
    intro u m
    obtain ⟨y,e⟩ := g.1.get m
    exact ⟨B.rank y,(B.memStage l.1 _).mp (g.2 _ _ e),y,e,rfl⟩
  obtain ⟨b,k,w⟩ := (strong x h).uniform B.toSets l.1 t all
  have o := (ordinal.mpr l.1).lower k
  have a := stage.mpr (B.stageAt l.1)
  have m := a.member Zf (ordinal.mpr l.1) k (stage.mpr (B.stageAt (ordinal.mp o)))
  have F : Frame r (B.stage d) := ⟨Zf,d,limit.mpr l,a⟩
  refine F.maps_mem h m ⟨g.1,?_⟩
  intro u y q
  obtain ⟨z,hz,v,e,tv⟩ := w _ (g.1.dom q)
  rw [g.1.unique q e]
  exact (B.memStage (ordinal.mp o) _).mpr (tv.symm ▸ hz)

theorem choice (F : Collapse.Sets r) (all : ∀ a, ∃ W, Collapse.WellOrdered r a W) : ChoiceIn r := by
  intro a h
  obtain ⟨b,k⟩ := F.union a
  obtain ⟨W,o⟩ := all b
  let R := fun x y => r y x
  have d : Collapse.Formula r R := fun {_} [_] {_ _} p q => .mem q p
  have total : ∀ x, r x a → ∃ y, r y b ∧ Collapse.Select r b W R x y := by
    intro x m
    obtain ⟨y,v⟩ := h x m
    exact o.pick F d ⟨y,(k y).mpr ⟨x,m,v⟩,v⟩
  obtain ⟨f,g,l⟩ := F.collect (Collapse.selectFormula d b W) total
    (fun _ _ _ _ _ _ e z => o.det R _ _ _ e z)
  refine ⟨f,(maps.mpr g).1,?_⟩
  intro x m
  obtain ⟨y,v,p⟩ := total x m
  exact ⟨y,p.2.1,(l x y).mpr ⟨m,v,p⟩⟩

end
end YarnBridge
