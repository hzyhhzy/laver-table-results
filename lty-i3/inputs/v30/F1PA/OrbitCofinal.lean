import F1PA.PowerFix
/-! Cofinality of limits in each orbit entry via the corresponding power. -/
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
variable {θ δ η U V W R G H Y d q o s t : X}
variable {a' b' c' f' g' : X}
variable {B D F J K : X}

def BetweenLimit (r : X → X → Prop) (a b : X) :=
  ∃ d, r a d ∧ r d b ∧ Limit r d

def BetweenTest (r : X → X → Prop) (V a b : X) :=
  ∃ d, r d V ∧ r a d ∧ r d b ∧ InsideOrd r V d ∧
    ∀ x, r x V → r x d → ∃ y, r y V ∧ r y d ∧ r x y

theorem BetweenTest.exact (T : Trans r V) (m : r b V) :
    BetweenTest r V a b ↔ BetweenLimit r a b := by
  constructor
  · rintro ⟨d,h,u,v,o,p⟩
    refine ⟨_,u,v,(InsideOrd.exact T h).mp o,fun e => e _ u,?_⟩
    intro x a
    obtain ⟨y,_,b,c⟩ := p x (T _ h _ a) a
    exact ⟨y,b,c⟩
  rintro ⟨d,u,v,o,_,p⟩
  have h := T _ m _ v
  refine ⟨_,h,u,v,(InsideOrd.exact T h).mpr o,?_⟩
  intro x _ a
  obtain ⟨y,b,c⟩ := p x a
  exact ⟨y,T _ h _ b,b,c⟩

namespace Presentation
variable [IsPA M] (A : Presentation r w M)

theorem between_test : A.Test 10 (fun V s => BetweenTest r V (s 4) (s 5)) := by
  have a := Test.mem A (by decide : 4 < 10) (by decide : 0 < 10)
  have b := Test.mem A (by decide : 0 < 10) (by decide : 5 < 10)
  apply ((a.both (b.both (A.ordinal_test.both A.unbounded_test))).ex (by decide : 0 < 10)).change
  intro v s
  simp [BetweenTest,setAt]

include A in
theorem reflect_between (T : Trans r v) (E : Elem r f v v)
    (fix : At r f a a) (up : At r f θ η)
    (h : BetweenLimit r a η) : BetweenLimit r a θ := by
  have t := A.between_test.transfer (s:=fun i => if i = 5 then θ else a)
    (t:=fun i => if i = 5 then η else a) E
    (by intro i _; split <;> assumption)
  simp at t
  exact (BetweenTest.exact T (E.1.1.dom up)).mp
    (t.mpr ((BetweenTest.exact T (E.1.2 _ _ up)).mpr h))
end Presentation

theorem Core.cofinal_limits (C : Core r w l v j k p) [IsPA M] (A : Presentation r w M)
    {i : M} (h : At r k (A.bar i) θ) (a : X) (ha : r a θ) :
    ∃ d, r a d ∧ r d θ ∧ Limit r d := by
  obtain ⟨θ',η,q,t,_⟩ := C.next_orbit A i
  have eq := C.orbit.1.1.unique q h
  subst θ'
  obtain ⟨f,d⟩ := C.powers.1.get (A.mem i)
  exact A.reflect_between (C.2.2.2.1.transitive C.2.1.1.1) (C.element A d)
    (C.power_fixes A h d _ ha) (C.shift A (le_refl _) d h t)
    ⟨θ,ha,C.increasing A (lt_succ_self _) h t,C.limits A h⟩

end
end F1PA.Sets

