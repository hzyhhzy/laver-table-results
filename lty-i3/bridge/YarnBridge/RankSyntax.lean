import YarnBridge.BaseSets
import YarnI3.StageRegular

/-! Equivalence of v30 and Hu definitions of functions, ordinals and rank stages, including orientation of the uniqueness equations. -/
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

variable {x y a b f : X}

theorem ordinal : Ordinal r a ↔ LTF.G.Ordinal r a := by
  constructor
  · intro h
    refine ⟨h.1,h.2.1,fun x y u v => ?_⟩
    rcases h.2.2 x u y v with e | e | e
    · exact .inr (.inl e)
    · exact .inl e
    exact .inr (.inr e)
  intro h
  refine ⟨h.1,h.2.1,fun x u y v => ?_⟩
  rcases h.2.2 x y u v with e | e | e
  · exact .inr (.inl e)
  · exact .inl e
  exact .inr (.inr e)

theorem limit : Limit r a ↔ LTF.G.Limit r a := and_congr ordinal Iff.rfl

theorem maps : Maps r f a b ↔ LTF.G.MapsTo r f a b := by
  constructor
  · rintro ⟨⟨d,e⟩,u⟩
    refine ⟨?_,?_,u⟩
    · intro p t
      obtain ⟨x,h,y,k⟩ := d p t
      exact ⟨x,y,h,k⟩
    intro x h
    obtain ⟨y,k,t⟩ := e x h
    exact ⟨y,k,fun z g => (t z g).symm⟩
  rintro ⟨d,e,u⟩
  refine ⟨⟨?_,?_⟩,u⟩
  · intro p t
    obtain ⟨x,y,h,k⟩ := d p t
    exact ⟨x,h,y,k⟩
  intro x h
  obtain ⟨y,k,t⟩ := e x h
  exact ⟨y,k,fun z g => (t z g).symm⟩

theorem stage : Level r a b ↔ LTF.G.RankStage r a b := by
  constructor
  · rintro ⟨u,h,t,⟨d,e⟩,v,l⟩
    refine ⟨u,h,t,?_,?_,v,fun i A m x => (l _ _ m x).trans ?_⟩
    · intro p k
      obtain ⟨x,g,y,z⟩ := d p k
      exact ⟨x,y,g,z⟩
    · intro x k
      obtain ⟨y,g,z⟩ := e x k
      exact ⟨y,g,fun _ m => (z _ m).symm⟩
    exact ⟨fun ⟨j,h,B,m,q⟩ => ⟨j,B,h,m,q⟩,fun ⟨j,B,h,m,q⟩ => ⟨j,h,B,m,q⟩⟩
  rintro ⟨u,h,t,d,e,v,l⟩
  refine ⟨u,h,t,⟨?_,?_⟩,v,fun i A m x => (l _ _ m x).trans ?_⟩
  · intro p k
    obtain ⟨x,y,g,z⟩ := d p k
    exact ⟨x,g,y,z⟩
  · intro x k
    obtain ⟨y,g,z⟩ := e x k
    exact ⟨y,g,fun _ m => (z _ m).symm⟩
  exact ⟨fun ⟨j,B,h,m,q⟩ => ⟨j,h,B,m,q⟩,fun ⟨j,h,B,m,q⟩ => ⟨j,B,h,m,q⟩⟩

end
end YarnBridge
