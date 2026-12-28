import F1PA.FromRanks
/-! An internal induction, also for nonstandard powers of the embedding. -/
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

namespace Presentation
variable [IsPA M] (A : Presentation r w M)

theorem identity_test :
    A.Test 10 (fun V s => ∀ x, r x V → r x (s 0) → InGraph r V (s 1) x x) := by
  have g := A.graph10 (by decide : 1 < 6) (by decide : 2 < 6) (by decide : 2 < 6)
  apply (((Test.mem A (by decide : 2 < 10) (by decide : 0 < 10)).imp g).all
    (by decide : 2 < 10)).change
  intro v s
  simp [setAt]

include A in
theorem carry_identity (T : Trans r v) (T' : Trans r u) (E : Elem r j v u)
    (ha : At r j a a') (hf : At r j f f') (h : ∀ x, r x a → At r f x x) :
    ∀ x, r x a' → At r f' x x := by
  have e := A.identity_test.transfer (s:=three a f f) (t:=three a' f' f') E
    (fun i _ => at_three ha hf hf i)
  simp [three] at e
  intro x xa
  have xu := T' _ (E.1.2 _ _ ha) _ xa
  apply (InGraph.exact T' (E.1.2 _ _ hf) xu xu).mp
  apply e.mp _ x xu xa
  intro y yv ya
  exact (InGraph.exact T (E.1.1.dom hf) yv yv).mpr (h _ ya)

end Presentation

namespace Core
variable [IsPA M] (C : Core r w l v j k p) (A : Presentation r w M)
include C A

theorem power_fixes {i : M} (h : At r k (A.bar i) θ) (d : At r p (A.bar i) f) :
    ∀ x, r x θ → At r f x x := by
  let P := fun i => ∀ a, At r k (A.bar i) a → ∀ b, At r p (A.bar i) b →
    ∀ x, r x a → At r b x x
  have form : Local r (Root A.bar) P := by
    unfold P
    apply Local.all
    apply Local.imp (Local.at_ (.const _) (Var.root _).wk (Var.top _))
    apply Local.all
    apply Local.imp (Local.at_ (.const _) (Var.root _).wk.wk (Var.top _))
    apply Local.all
    apply Local.imp (Local.mem (Var.top _) (Var.use (More.prev (More.prev More.this))))
    exact Local.at_ (Var.use (More.prev More.this)) (Var.top _) (Var.top _)
  suffices P i from this _ h _ d
  apply A.induct form
  · intro a ha b hb
    obtain ⟨z,c,oz,kc,_,_,fix⟩ := C.orbit.2.1
    have m := oz.unique A.U A.zero
    subst z
    rw [C.powers.1.unique hb (C.power_zero A),C.orbit.1.1.unique ha kc]
    exact fix
  intro n ih b hb g hg
  obtain ⟨a,b',ha,hb',ab⟩ := C.next_orbit A n
  have eq := C.orbit.1.1.unique hb' hb
  subst b'
  obtain ⟨f₀,g',hf,hg',E,app⟩ := C.next_power A n
  have eq := C.powers.1.unique hg' hg
  subst g'
  have al := C.orbit.1.2 _ _ ha
  have L := C.2.2.2.1
  have o := C.2.1.1
  have T := L.transitive o.1
  obtain ⟨D,m⟩ := L.lower A.U o al
  obtain ⟨J,jf⟩ := E.1.1.truncate A.U (L.below A.U o al m)
  have jv := L.restriction_mem A.U C.2.1 (L.member A.U o al m) E jf
  obtain ⟨K,e⟩ := C.2.2.2.2.1.1.1.get jv
  have fix : ∀ x, r x a → At r J x x := fun x xa =>
    (jf.at_iff E.1.1 (m.contains A.U (o.2.1 _ al) _ xa)).mpr (ih _ ha _ hf x xa)
  intro x xb
  exact app.extend al m jf e (A.carry_identity T T C.2.2.2.2.1 ab e fix x xb)

theorem power_fixes_rank {i : M} (h : At r k (A.bar i) θ) (L : Level r θ U)
    (d : At r p (A.bar i) f) : ∀ x, r x U → At r f x x := by
  have B := C.2.2.2.1
  have a := C.orbit.1.2 _ _ h
  have o := C.2.1.1
  exact A.fixed_rank C.2.1 B (B.transitive o.1) (C.element A d)
    (o.lower a) (o.1 _ a) L (C.power_fixes A h d)

end Core
end
end F1PA.Sets

