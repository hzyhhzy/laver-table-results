import F1PA.CriticalImage

/-! A first diagonal point must be a nonzero limit. Use first-order
tests for emptiness and for the absence of an intermediate point. -/
namespace F1PA.Sets
open LTF.HUGE.Standard (PureZF)
open LTF.HUGE.Standard.Template
open LTF.B.Fm (setAt)
open LaverReflection (T Z N allZ exZ eqZ atZ memZ)
open LTF.A.Model (Ops IsPA num S le lt)
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 5500
variable {X M I J : Type} {r : X → X → Prop} {w v l k p g f u x y z a b c e j : X}
variable {Γ : (I → X) → Prop} {P Q : I → Prop}

open LTF.A.Model (add mul lt_irrefl le_refl zero_le lt_succ lt_of_lt_of_le
 lt_of_le_of_lt le_of_lt lt_succ_self zero_lt_succ le_trans le_of_not_lt not_lt_of_le lt_trans)
variable [Ops M] {A : Presentation r w M}

variable {θ δ η U V W R T' G H Y d q o s t : X}

variable {a' b' c' f' g' : X}


namespace Presentation
variable [IsPA M] (A : Presentation r w M)

theorem no_middle_test :
    A.Test 10 (fun V s => ∀ x, r x V → r x (s 0) → ¬ r (s 1) x) := by
  apply (((Test.mem A (by decide : 2 < 10) (by decide : 0 < 10)).imp
    (Test.mem A (by decide : 1 < 10) (by decide : 2 < 10)).neg).all
    (by decide : 2 < 10)).change
  intro v s
  simp [setAt]

include A
theorem fixed_ordinal (o : Ordinal r δ) (u : Sub r δ U) (tr : Trans r U)
    (d : Trans r V) (E : Elem r f U V) (t : MemTrace r U f R) (z : Quiet r δ R) :
    ∀ x, r x δ → At r f x x := by
  obtain ⟨B,H⟩ := Local.set A.U δ (P:=fun x => ¬At r f x x)
    (Local.at_ (.const _) (Var.root id) (Var.root id)).neg
  intro x h
  apply Classical.byContradiction
  intro bad
  obtain ⟨i,m,min⟩ := foundation A.U ((H _).mpr ⟨h,bad⟩)
  obtain ⟨iδ,n⟩ := (H _).mp m
  have iu := u _ iδ
  obtain ⟨y,p⟩ := E.1.1.get iu
  have oy := A.carry_ordinal tr d E p (o.lower iδ)
  have sub : Sub r i y := by
    intro a ai
    have fix : At r f a a := Classical.byContradiction fun v =>
      min _ ai ((H _).mpr ⟨o.1 _ iδ _ ai,v⟩)
    exact E.preserves A.U fix p ai
  rcases Ordinal.subset A.U (o.2.1 _ iδ) oy sub with y|y
  · exact z _ iδ ((t.at_value A.U E.1.1 iu iu p).mpr y)
  exact n (y.symm ▸ p)

theorem critical_limit (o : Ordinal r θ) (L : Level r θ U)
    (tr : Trans r V) (E : Elem r f U V) (t : MemTrace r U f R)
    (q : FirstDiagonal r θ R a) : Limit r a := by
  have tv := L.transitive o.1
  have low := L.contains A.U o.1
  have au := low _ q.1
  obtain ⟨b,h⟩ := E.1.1.get au
  have ab := (t.at_value A.U E.1.1 au au h).mp q.2.1
  have av := tr _ (E.1.2 _ _ h) _ ab
  have ord := o.lower q.1
  refine ⟨ord,?_,?_⟩
  · have e := (Test.mem A (by decide : 1 < 2) (by decide : 0 < 2)).neg.all (by decide : 1 < 2)
    have u := e.transfer (s:=fun _ => a) (t:=fun _ => b) E (fun _ _ => h)
    simp [setAt] at u
    exact fun n => u.mp (fun x _ => n x) a av ab
  intro x xa
  have fx := A.fixed_ordinal ord (fun _ p => low _ (o.1 _ q.1 _ p)) tv tr E t q.2.2 x xa
  have y := A.no_middle_test.transfer (s:=three a x x) (t:=three b x x) E
    (fun i _ => at_three h fx fx i)
  simp [three] at y
  apply Classical.byContradiction
  exact fun n => y.mp (fun z _ m k => n ⟨z,m,k⟩) a av ab xa

end Presentation
end
end F1PA.Sets
