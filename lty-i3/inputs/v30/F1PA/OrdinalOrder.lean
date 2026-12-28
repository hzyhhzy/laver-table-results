import F1PA.ApplicationTrace

/-! Comparison is proved in the model using two instances of Foundation.
External well-foundedness of the ordinal ordering is not needed. -/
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

namespace Ordinal
theorem difference (Zf : PureZF r) (a b : X) (h : ¬Sub r a b) :
    ∃ x, r x a ∧ ¬r x b ∧ ∀ z, r z x → r z a → r z b := by
  obtain ⟨C,H⟩ := Local.set Zf a (P:=fun x => ¬r x b)
    (Local.mem (Var.root id) (.const _)).neg
  have ex : ∃ t, r t C := by
    apply Classical.byContradiction
    intro n
    exact h fun x m => Classical.byContradiction fun k => n ⟨x,(H _).mpr ⟨m,k⟩⟩
  obtain ⟨_,t⟩ := ex
  obtain ⟨x,u,p⟩ := foundation Zf t
  obtain ⟨xa,xb⟩ := (H _).mp u
  exact ⟨_,xa,xb,fun z zx za => Classical.byContradiction fun n =>
    p _ zx ((H _).mpr ⟨za,n⟩)⟩

theorem subset (Zf : PureZF r) (ta : Trans r a) (o : Ordinal r b) (s : Sub r a b) :
    r a b ∨ a = b := by
  by_cases u : Sub r b a
  · exact .inr (ext Zf fun z => ⟨s _,u _⟩)
  obtain ⟨x,xb,xa,m⟩ := difference Zf b a u
  have eq : a = x := by
    apply ext Zf
    intro z
    refine ⟨fun h => ?_,fun h => m z h (o.1 _ xb _ h)⟩
    rcases o.2.2 _ (s _ h) _ xb with e|e|e
    · exact e
    · exact (xa (e ▸ h)).elim
    exact (xa (ta _ h _ e)).elim
  exact .inl (eq.symm ▸ xb)

theorem compare (Zf : PureZF r) (p : Ordinal r a) (q : Ordinal r b) :
    r a b ∨ a = b ∨ r b a := by
  by_cases h : Sub r a b
  · exact (subset Zf p.1 q h).imp_right Or.inl
  obtain ⟨x,xa,xb,m⟩ := difference Zf a b h
  rcases subset Zf (p.2.1 _ xa) q (fun z zx => m z zx (p.1 _ xa _ zx)) with e|e
  · exact (xb e).elim
  exact .inr (.inr (e ▸ xa))

theorem subset_of_not (Zf : PureZF r) (p : Ordinal r a) (q : Ordinal r b) (n : ¬r b a) :
    Sub r a b := by
  rcases p.compare Zf q with h|h|h
  · exact q.1 _ h
  · subst a; exact fun _ h => h
  exact (n h).elim

end Ordinal

def InsideOrd (r : X → X → Prop) (v a : X) :=
  (∀ x, r x v → r x a → ∀ y, r y v → r y x → r y a) ∧
  (∀ x, r x v → r x a → ∀ y, r y v → r y x → ∀ z, r z v → r z y → r z x) ∧
  ∀ x, r x v → r x a → ∀ y, r y v → r y a → r x y ∨ x = y ∨ r y x

theorem InsideOrd.exact (t : Trans r v) (m : r a v) : InsideOrd r v a ↔ Ordinal r a := by
  constructor
  · rintro ⟨p,q,s⟩
    refine ⟨fun x h y k => p x (t _ m _ h) h y (t _ (t _ m _ h) _ k) k,?_,
      fun x h y k => s _ (t _ m _ h) h _ (t _ m _ k) k⟩
    intro x h y k z u
    have xv := t _ m _ h
    have yv := t _ xv _ k
    exact q _ xv h _ yv k _ (t _ yv _ u) u
  exact fun h => ⟨fun _ _ p _ _ q => h.1 _ p _ q,fun _ _ p _ _ q _ _ u => h.2.1 _ p _ q _ u,
    fun _ _ p _ _ q => h.2.2 _ p _ q⟩

namespace Presentation
variable [IsPA M] (A : Presentation r w M)

theorem ordinal_test : A.Test 10 (fun V s => InsideOrd r V (s 0)) := by
  have m (i j : Nat) (a : i < 10) (b : j < 10) := Test.mem A a b
  have x := m 1 0 (by decide) (by decide)
  have y := m 2 1 (by decide) (by decide)
  have z := m 3 2 (by decide) (by decide)
  have ya := m 2 0 (by decide) (by decide)
  have zx := m 3 1 (by decide) (by decide)
  have d := (m 1 2 (by decide) (by decide)).either
    ((Test.eq A (by decide : 1 < 10) (by decide : 2 < 10)).either y)
  have t := (x.imp ((y.imp ya).all (by decide : 2 < 10))).all (by decide : 1 < 10)
  have q := (x.imp ((y.imp ((z.imp zx).all (by decide : 3 < 10))).all
    (by decide : 2 < 10))).all (by decide : 1 < 10)
  have u := (x.imp ((ya.imp d).all (by decide : 2 < 10))).all (by decide : 1 < 10)
  apply (t.both (q.both u)).change
  intro v s
  simp [InsideOrd,setAt]

include A in
theorem carry_ordinal (t : Trans r v) (d : Trans r u) (E : Elem r f v u)
    (j : At r f a b) (p : Ordinal r a) : Ordinal r b :=
  (InsideOrd.exact d (E.1.2 _ _ j)).mp
    ((A.ordinal_test.transfer (s:=fun _ => a) (t:=fun _ => b) E (fun _ _ => j)).mp
      ((InsideOrd.exact t (E.1.1.dom j)).mpr p))
end Presentation
end
end F1PA.Sets
