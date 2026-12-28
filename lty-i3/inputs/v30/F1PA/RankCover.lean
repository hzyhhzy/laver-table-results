import F1PA.CriticalLimit
/-! A formula for the upper inclusion in the rank recursion. Universal
quantification over graph values suffices, so no functionality theorem for
the image graph is used. -/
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


def RankCover (r : X → X → Prop) (V a B F : X) :=
  ∀ x, r x B → ∃ i, r i a ∧ ∀ P, r P V → At r F i P → Sub r x P

namespace Presentation
variable [IsPA M] (A : Presentation r w M)

theorem sub_test :
    A.Test 10 (fun V s => ∀ x, r x V → r x (s 0) → r x (s 1)) := by
  apply (((Test.mem A (by decide : 2 < 10) (by decide : 0 < 10)).imp
    (Test.mem A (by decide : 2 < 10) (by decide : 1 < 10))).all (by decide : 2 < 10)).change
  intro v s
  simp [setAt]

theorem cover_test :
    A.Test 10 (fun V s => ∀ x, r x V → r x (s 1) →
      ∃ i, r i V ∧ r i (s 0) ∧ ∀ P, r P V → InGraph r V (s 2) i P →
        ∀ z, r z V → r z x → r z P) := by
  have g := A.graph10 (by decide : 2 < 6) (by decide : 4 < 6) (by decide : 5 < 6)
  have t := ((Test.mem A (by decide : 6 < 10) (by decide : 3 < 10)).imp
    (Test.mem A (by decide : 6 < 10) (by decide : 5 < 10))).all (by decide : 6 < 10)
  have u := (g.imp t).all (by decide : 5 < 10)
  have e := ((Test.mem A (by decide : 4 < 10) (by decide : 0 < 10)).both u).ex (by decide : 4 < 10)
  apply (((Test.mem A (by decide : 3 < 10) (by decide : 1 < 10)).imp e).all
    (by decide : 3 < 10)).change
  intro V s
  simp [setAt]

include A
theorem carry_cover (T : Trans r v) (T' : Trans r u) (E : Elem r j v u)
    (ha : At r j a a') (hb : At r j b b') (hf : At r j f f') (p : RankCover r v a b f) :
    RankCover r u a' b' f' := by
  have h := A.cover_test.transfer (s:=three a b f) (t:=three a' b' f') E
    (fun i _ => at_three ha hb hf i)
  simp [three] at h
  intro x hx
  have xu := T' _ (E.1.2 _ _ hb) _ hx
  have d := h.mp ?_ x xu hx
  · obtain ⟨i,iu,ia,q⟩ := d
    exact ⟨i,ia,fun P pu a z zx => q P pu
      ((InGraph.exact T' (E.1.2 _ _ hf) iu pu).mpr a) z (T' _ xu _ zx) zx⟩
  intro y _ yb
  obtain ⟨i,ia,t⟩ := p y yb
  have iv := T _ (E.1.1.dom ha) _ ia
  exact ⟨i,iv,ia,fun P pv a z _ => t _ pv ((InGraph.exact T (E.1.1.dom hf) iv pv).mp a) z⟩

theorem carry_sub (T' : Trans r u) (E : Elem r j v u)
    (ha : At r j a a') (hb : At r j b b') (s : Sub r a b) : Sub r a' b' := by
  have h := A.sub_test.transfer (s:=three a b b) (t:=three a' b' b') E
    (fun i _ => at_three ha hb hb i)
  simp [three] at h
  exact fun x m => h.mp (fun z _ => s z) _ (T' _ (E.1.2 _ _ ha) _ m) m

theorem carry_graph (T : Trans r v) (T' : Trans r u) (E : Elem r j v u)
    (hf : At r j f f') (hx : At r j x a) (hy : At r j y b) (h : At r f x y) : At r f' a b := by
  have k := A.graph_test.transfer (s:=three f x y) (t:=three f' a b) E
    (fun i _ => at_three hf hx hy i)
  exact (InGraph.exact T' (E.1.2 _ _ hf) (E.1.2 _ _ hx) (E.1.2 _ _ hy)).mp (k.mp
    ((InGraph.exact T (E.1.1.dom hf) (E.1.1.dom hx) (E.1.1.dom hy)).mpr h))

theorem carry_mem (E : Elem r j v u) (hx : At r j x a) (hy : At r j y b) :
    r x y ↔ r a b := by
  have k := (Test.mem A (by decide : 0 < 2) (by decide : 1 < 2)).transfer
    (s:=three x y y) (t:=three a b b) E (fun i _ => at_three hx hy hy i)
  exact k

end Presentation
end
end F1PA.Sets
