import YarnBridge.Fall

/-! A bounded relation on names admits a ground name for its pointwise evaluation. Each cell uses its own activating condition, so the name stays sound for every generic filter. -/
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

open scoped F1PA.Sets.World
attribute [local instance] World.pa
variable {A : World X} (C : Witness A)

open LTF.A.Model (num S le lt le_refl zero_le lt_succ_self)

open LTF.CHOICE.Syntax Lift
open YarnI3.DescentModel (countable)

open Collapse

theorem paired_name (B : Base r) (f : X) {P : Poset r} (p : P.Cond) :
    ∃ n, (∀ z q, At r n z q → ∃ x y, At r f x y ∧ PairName r q x y z) ∧
      ∀ x y, At r f x y → ∃ z, At r n z p.val ∧ PairName r p.val x y z := by
  obtain ⟨t,m,cl⟩ := B.rows.cover f
  obtain ⟨k,low⟩ := pairNameBox B.toSets p.val t
  let R := fun z q => q = p.val ∧ ∃ x y, At r f x y ∧ PairName r p.val x y z
  have dp : Formula r R := by
    intro Γ instScope z q hz hq
    unfold R
    apply TypedPure.both (.eq hq (.param p.val))
    apply TypedPure.ex
    apply TypedPure.ex
    exact .both (TypedPure.reads (.param f) (.wk .top) .top)
      (pairNameFormula r p.val (.wk .top) .top (.wk (.wk hz)))
  obtain ⟨n,_,hit⟩ := B.toSets.pack dp k P.base
  refine ⟨n,?_,?_⟩
  · intro z q h
    obtain ⟨_,_,rfl,g⟩ := (hit _ _).mp h
    exact g
  intro x y h
  have w := h.inside cl m
  obtain ⟨z,l,v⟩ := low x y w.1 w.2
  exact ⟨z,(hit z p.val).mpr ⟨l,p.property,rfl,x,y,h,v⟩,v⟩

def CleanPairs (b n : C.Ground) :=
  ∀ z q, At C.mem n z q → ∃ x,
    PairName C.mem q (Trim.clean (groundBase C) b x) (C.act (num 0) x) z

namespace Iteration
variable {C} {I : Iteration C} {i : A.NatIn} {G : (I.Q i).Cond → Prop}
  {H : (I.Q (S i)).Cond → Prop} {J : (I.Q i).Context G} {E : (I.Q (S i)).Context H}

theorem covers (I : Iteration C) (i : A.NatIn) {H : (I.Q (S i)).Cond → Prop}
    (E : (I.Q (S i)).Context H) (a : C.Ground) :
    ∃ n, CleanPairs C (I.Q i).base n ∧ ∀ x, C.mem x a →
      At E.mem (E.eval n) (E.eval (Trim.clean (groundBase C) (I.Q i).base x))
        (E.eval (C.act (num 0) x)) := by
  obtain ⟨p,hp⟩ := E.gen.inhabited
  obtain ⟨f,r⟩ := nameGraph C (num 0) (I.Q i).base a
  obtain ⟨n,s,k⟩ := paired_name (groundBase C) f p
  refine ⟨n,?_,?_⟩
  · intro z q h
    obtain ⟨x,y,e,w⟩ := s _ _ h
    obtain ⟨u,_,rfl,rfl⟩ := (r _ _).mp e
    exact ⟨u,w⟩
  intro x m
  obtain ⟨z,e,w⟩ := k _ _ ((r _ _).mpr ⟨x,m,rfl,rfl⟩)
  exact ⟨E.eval z,(E.entries _ n).mpr ⟨z,p,hp,e,rfl⟩,w.eval E hp⟩

end Iteration

end
end YarnBridge
