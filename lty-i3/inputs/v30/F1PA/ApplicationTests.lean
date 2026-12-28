import F1PA.LocalAlgebra

/-! Three finite first-order tests on transitive stages. The graph in
the second test need only be total. In the third test its values need
not belong to the smaller domain. -/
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

def CoversSubsets (r : X → X → Prop) (v a b : X) :=
  ∀ x, r x v → Sub r x a → r x b
def DefinedOn (r : X → X → Prop) (F D : X) := ∀ x, r x D → ∃ y, At r F x y
def ReadsTrace (r : X → X → Prop) (D R F : X) :=
  ∀ x, r x D → ∀ y, r y D → (At r R x y ↔ ∃ z, At r F x z ∧ r y z)

namespace Presentation
open Test
variable [IsPA M] (A : Presentation r w M)
theorem subset_test :
    A.Test 10 (fun V s => ∀ x, r x V → (∀ z, r z V → r z x → r z (s 0)) → r x (s 1)) := by
  have e := ((Test.mem A (by decide : 3 < 10) (by decide : 2 < 10)).imp
    (Test.mem A (by decide : 3 < 10) (by decide : 0 < 10))).all (by decide : 3 < 10)
  apply ((e.imp (Test.mem A (by decide : 2 < 10) (by decide : 1 < 10))).all
    (by decide : 2 < 10)).change
  intro v s
  simp [setAt]

theorem pair10 {a b c : Nat} (pa : a < 9) (pb : b < 9) (pc : c < 9) :
    A.Test 10 (fun V s => PairIn r V (s a) (s b) (s c)) := by
  have g := ((Test.mem A (by decide : 9 < 10) (Nat.lt_succ_of_lt pa)).iff
    ((Test.eq A (by decide : 9 < 10) (Nat.lt_succ_of_lt pb)).either
      (Test.eq A (by decide : 9 < 10) (Nat.lt_succ_of_lt pc)))).all (by decide : 9 < 10)
  apply g.change
  intro V s
  simp [PairIn,setAt,Nat.ne_of_lt pa,Nat.ne_of_lt pb,Nat.ne_of_lt pc]

theorem graph10 {a b c : Nat} (pa : a < 6) (pb : b < 6) (pc : c < 6) :
    A.Test 10 (fun V s => InGraph r V (s a) (s b) (s c)) := by
  have e := A.pair10 (by decide : 7 < 9) (show b < 9 by omega) (show b < 9 by omega)
  have f := A.pair10 (by decide : 8 < 9) (show b < 9 by omega) (show c < 9 by omega)
  have p := A.pair10 (by decide : 6 < 9) (by decide : 7 < 9) (by decide : 8 < 9)
  have q := ((e.both (f.both p)).ex (by decide : 8 < 10)).ex (by decide : 7 < 10)
  have m := ((Test.mem A (by decide : 6 < 10) (show a < 10 by omega)).both q).ex (by decide : 6 < 10)
  apply m.change
  intro V s
  simp [InGraph,setAt, show a ≠ 6 by omega, show b ≠ 6 by omega,show b ≠ 7 by omega,
    show b ≠ 8 by omega,show c ≠ 6 by omega,show c ≠ 7 by omega,show c ≠ 8 by omega]

theorem total_test :
    A.Test 10 (fun V s => ∀ x, r x V → r x (s 0) → ∃ y, r y V ∧ InGraph r V (s 1) x y) := by
  have t := (A.graph10 (by decide : 1 < 6) (by decide : 3 < 6) (by decide : 4 < 6)).ex
    (by decide : 4 < 10)
  apply (((Test.mem A (by decide : 3 < 10) (by decide : 0 < 10)).imp t).all
    (by decide : 3 < 10)).change
  intro V s
  simp [setAt]

theorem trace_test :
    A.Test 10 (fun V s => ∀ x, r x V → r x (s 0) → ∀ y, r y V → r y (s 0) →
      (InGraph r V (s 1) x y ↔ ∃ z, r z V ∧ InGraph r V (s 2) x z ∧ r y z)) := by
  have e := A.graph10 (by decide : 1 < 6) (by decide : 3 < 6) (by decide : 4 < 6)
  have f := A.graph10 (by decide : 2 < 6) (by decide : 3 < 6) (by decide : 5 < 6)
  have q := (f.both (Test.mem A (by decide : 4 < 10) (by decide : 5 < 10))).ex
    (by decide : 5 < 10)
  have u := ((Test.mem A (by decide : 4 < 10) (by decide : 0 < 10)).imp
    (e.iff q)).all (by decide : 4 < 10)
  apply (((Test.mem A (by decide : 3 < 10) (by decide : 0 < 10)).imp u).all
    (by decide : 3 < 10)).change
  intro V s
  simp [setAt]

include A
theorem carry_subsets (T : Trans r v) (E : Elem r j v u)
    (ha : At r j a a') (hb : At r j b b') (sub : CoversSubsets r v a b) :
    CoversSubsets r u a' b' := by
  have h := A.subset_test.transfer (s:=three a b b) (t:=three a' b' b') E
    (fun i _ => at_three ha hb hb i)
  simp only [three,↓reduceIte, Nat.one_ne_zero] at h
  intro x hx m
  exact h.mp (fun t tv q => sub t tv fun z zt => q z (T _ tv z zt) zt)
    _ hx fun z _ => m z

theorem carry_domain (T : Trans r v) (T' : Trans r u) (E : Elem r j v u)
    (ha : At r j a a') (hf : At r j f f') (p : DefinedOn r f a) : DefinedOn r f' a' := by
  have h := A.total_test.transfer (s:=three a f f) (t:=three a' f' f') E
    (fun i _ => at_three ha hf hf i)
  simp only [three,↓reduceIte, Nat.one_ne_zero] at h
  intro x hxa
  have xu := T' _ (E.1.2 _ _ ha) _ hxa
  have d := (h.mp ?_ x xu hxa)
  · obtain ⟨y,yu,q⟩ := d
    exact ⟨y,(InGraph.exact T' (E.1.2 _ _ hf) xu yu).mp q⟩
  intro z zv za
  obtain ⟨y,h⟩ := p z za
  have fv := E.1.1.dom hf
  have yv := h.value_mem T fv
  exact ⟨y,yv,(InGraph.exact T fv zv yv).mpr h⟩

theorem carry_trace (T : Trans r v) (T' : Trans r u) (E : Elem r j v u)
    (ha : At r j a a') (hg : At r j g g') (hf : At r j f f') (p : ReadsTrace r a g f) :
    ReadsTrace r a' g' f' := by
  have h := A.trace_test.transfer (s:=three a g f) (t:=three a' g' f') E
    (fun i _ => at_three ha hg hf i)
  simp [three] at h
  intro x hx y hy
  have xu := T' _ (E.1.2 _ _ ha) _ hx
  have yu := T' _ (E.1.2 _ _ ha) _ hy
  have d := h.mp ?_ x xu hx y yu hy
  · rw [← InGraph.exact T' (E.1.2 _ _ hg) xu yu,d]
    constructor
    · rintro ⟨z,zu,t,zy⟩
      exact ⟨z,(InGraph.exact T' (E.1.2 _ _ hf) xu zu).mp t,zy⟩
    rintro ⟨z,t,zy⟩
    have fv := E.1.2 _ _ hf
    have zu := t.value_mem T' fv
    exact ⟨z,zu,(InGraph.exact T' fv xu zu).mpr t,zy⟩
  intro x xv xa y yv ya
  rw [InGraph.exact T (E.1.1.dom hg) xv yv,p _ xa _ ya]
  constructor
  · rintro ⟨z,t,zy⟩
    have fv := E.1.1.dom hf
    have zv := t.value_mem T fv
    exact ⟨z,zv,(InGraph.exact T fv xv zv).mpr t,zy⟩
  rintro ⟨z,zv,t,zy⟩
  exact ⟨z,(InGraph.exact T (E.1.1.dom hf) xv zv).mp t,zy⟩

end Presentation
end
end F1PA.Sets
