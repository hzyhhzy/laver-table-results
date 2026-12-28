import YarnBridge.FixedBelow

/-! The lift at the current critical point gives precisely the old inclusion on the preserved rank. The original embedding commutes with consecutive inclusions on all sets. -/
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

namespace Iteration
variable {C} (I : Iteration C)

open YarnChoice Extension
variable {I} {i : A.NatIn} {G : (I.Q i).Cond → Prop} {H : (I.Q (S i)).Cond → Prop}
  {J : (I.Q i).Context G} {E : (I.Q (S i)).Context H}

namespace Link
variable (L : Link I i J E)

open Collapse

theorem fixedOrd (b) (m : J.mem b (Extension.d C J i)) : L.K.f.fn b = L.inc.fn b := by
  obtain ⟨x,h,rfl⟩ := (J.checkTrace (groundBase C) _ _).mp m
  rw [L.K.checks,L.inc.checks,C.act_fixed (C.ordinal_low i x h)]

theorem fixed {x} (m : J.mem x (V C J i)) : L.K.f.fn x = L.inc.fn x := by
  obtain ⟨_,g,t⟩ := L.graph L.K (V C J i)
  have w := L.same
  unfold V Extension.d at w
  rw [← L.inc.checks (C.height i)] at w
  exact fixed_below _ _ (extensionPA C E).U L.inc.initial L.K.f (lim C J i).1 w
    L.fixedOrd g t m

theorem old {x} (m : E.mem x (V C E i)) : ∃ y, J.mem y (V C J i) ∧ L.inc.fn y = x := by
  rw [← L.same] at m
  exact (initialTrace L.inc.initial _ _).mp m

theorem earlier {j : A.NatIn} (h : le j i) : L.inc.fn (V C J j) = V C E j := by
  rcases h with l|l
  · unfold V Extension.d
    rw [← L.inc.checks (C.height j)]
    apply stageStable L.inc.initial _ _ (lim C J j).1
    intro y m
    rw [L.inc.checks] at m
    have u := ((E.initial (groundBase C)).edge _ _).mp (rising (C:=C) l)
    have b := ((E.base (groundBase C)).memStage (lim C E j).1 _).mp m
    have v := ((E.base (groundBase C)).memStage (lim C E i).1 _).mpr ((lim C E i).1.1 _ u _ b)
    obtain ⟨x,_,q⟩ := L.old v
    exact ⟨x,q⟩
  subst j
  exact L.same

theorem square {T : (I.Q (S (S i))).Cond → Prop} {D : (I.Q (S (S i))).Context T}
    (U : Link I (S i) E D) (a : Move I i J E (num 0)) (b : Move I (S i) E D (num 0))
    (x : J.Universe) :
    b.f.fn (L.inc.fn x) = U.inc.fn (a.f.fn x) := by
  obtain ⟨w,rfl⟩ := J.rep x
  rw [L.inc.names,b.names,a.names,U.inc.names,
    clean_map ((action C (num 0)).asTV (C.height (num 0))) (groundBase C) (groundBase C),
    (I.carrier (zero_le i)).1]

end Link

end Iteration

end
end YarnBridge
