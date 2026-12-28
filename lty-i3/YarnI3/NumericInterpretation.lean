import YarnI3.NumericTruth

/-! The truth set evaluates every internal code on each internally represented assignment and directly implements the v30 reading interface. -/
namespace YarnI3
open F1PA.Sets
open LTF.HUGE.Standard (PureZF)
open LTF.HUGE.Standard.Template
open LTF.B LTF.B.Fm
open LaverReflection (N T Z)
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 9800
variable {X Y U : Type} {r : X → X → Prop} {s : Y → Y → Prop} {t : U → U → Prop}

namespace Numeric
open LTF.A.Model (Ops IsPA num add S mul lt le pair pow le_refl le_trans zero_le lt_succ_self)
open LTF.B.FromTape.Source (equal member impS negS allS)
open F1PA.Reading (Interpretation put here away)
variable {M I : Type} [Ops M] {w v k u b f g x y z l D V j a q : X} {Γ : Scope I X}
  {A : F1PA.Sets.Presentation r w M}

def TrueOn (A : F1PA.Sets.Presentation r w M) (D a : X) (i : M) (e : M → InSet r D) :=
  ∃ f, Realizes A D f e ∧ At r a (A.bar i) f

variable {e : M → InSet r D}

theorem Realizes.test (u : Realizes A D f e) (a : X) (i : M) :
    TrueOn A D a i e ↔ At r a (A.bar i) f := by
  refine ⟨?_,fun h => ⟨_,u,h⟩⟩
  rintro ⟨g,v,h⟩
  rwa [u.unique v]

namespace Solution
variable [IsPA M] (h : Solution A D a b) (nat : ∀ i, r (A.bar i) D)
include h

theorem interpret_all (u : Realizes A D f e) (i p : M) :
    TrueOn A D a (allS i p) e ↔ ∀ x, TrueOn A D a p (put e i x) := by
  rw [u.test,h.equations _ u.1,step_all]
  constructor
  · intro t x
    obtain ⟨g,v,k⟩ := u.change i x
    exact ⟨_,k,t g ⟨v.1,v.2.1⟩⟩
  intro t g v
  obtain ⟨x,k⟩ := u.all_changes v
  exact (k.test _ _).mp (t x)

def model : Interpretation M (InSet r D) where
  mem := Rel r D
  name := fun i => ⟨A.bar i,nat i⟩
  good := fun e => ∃ f, Realizes A D f e
  update := by
    rintro e ⟨f,p⟩ i x
    obtain ⟨g,_,q⟩ := p.change i x
    exact ⟨_,q⟩
  holds := TrueOn A D a
  eqn := by
    rintro e ⟨f,u⟩ i j
    rw [u.test,h.equations _ u.1,step_eq]
    constructor
    · rintro ⟨x,p,q⟩
      exact Subtype.ext ((u.1.1.unique (u.2 i) p).trans (u.1.1.unique q (u.2 j)))
    intro t
    exact ⟨_,u.2 i,t.symm ▸ u.2 j⟩
  elt := by
    rintro e ⟨f,u⟩ i j
    rw [u.test,h.equations _ u.1,step_mem]
    refine ⟨?_,fun p => ⟨_,_,u.2 i,u.2 j,p⟩⟩
    rintro ⟨x,y,p,q,t⟩
    rw [u.1.1.unique p (u.2 i),u.1.1.unique q (u.2 j)] at t
    exact t
  neg := by
    rintro e ⟨f,u⟩ p
    rw [u.test,h.equations _ u.1,step_neg,u.test]
    rfl
  imp := by
    rintro e ⟨f,u⟩ p q
    rw [u.test,h.equations _ u.1,step_imp,u.test,u.test]
    exact ⟨fun p v => p.resolve_left (fun k => k v),fun t =>
      (Classical.em _).elim (fun g => .inr (t g)) Or.inl⟩
  all := fun {_} p i j => h.interpret_all p.choose_spec i j
  zero := fun x => A.zero x.val
  succ := by
    intro i x
    exact (A.next i x.val).trans (or_congr Iff.rfl ⟨fun v => Subtype.ext v,congrArg Subtype.val⟩)

theorem start : ∃ s, (h.model nat).good s := by
  let x : InSet r D := ⟨_,nat (num 0)⟩
  exact ⟨fun _ => x,constant A x⟩

theorem at_code (p : Realizes A D f e) (i : M) :
    (h.model nat).holds i e ↔ At r a (A.bar i) f := p.test _ _
end Solution

end Numeric

end
end YarnI3
