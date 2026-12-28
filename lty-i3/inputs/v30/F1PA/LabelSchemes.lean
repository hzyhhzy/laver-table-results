import F1PA.LabelCollapse
/-! Separation and replacement with the actual (possibly nonstandard)
outer matrices. The hypotheses concern codes on ordinary label rows. -/
namespace F1PA.Labels
open F1PA.Reading
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 6500
variable {X Y M : Type} {x y z a b c d u v s t p q w : X}

open LTF.A.Model (Ops IsPA num)
namespace Collapse
variable {Z : Type} {B : Board X} {C : Board Z} {f : X → Z} {r : Y → Y → Prop}
variable (D : Collapse B r) (I : B.Inclusion C f)

def pull (F : Y → Y → Prop) (x y : X) := F (D.toSet x) (D.toSet y)

theorem proper (H : B.Rich) (F : Y → Y → Prop) : B.Proper (D.pull F) := by
  intro x y a b u v h k
  unfold pull
  rw [(D.eq u (H.good_sim u h)).mpr h,(D.eq v (H.good_sim v k)).mpr k]

theorem separate (H : B.Rich) (F : Y → Prop) (g : B.Square (D.pull (fun a _ => F a)))
    (a : Y) : ∃ b, ∀ u, r u b ↔ r u a ∧ F u := by
  obtain ⟨x,p,rfl⟩ := D.onto a
  obtain ⟨t,w,s⟩ := H.separate g p (by
    intro u v i j
    unfold pull
    rw [(D.eq i (H.good_sim i j)).mpr j])
  refine ⟨D.toSet t,fun u => ?_⟩
  obtain ⟨z,b,rfl⟩ := D.onto u
  rw [D.mem b w,D.mem b p]
  exact s _

theorem functional {F : Y → Y → Prop} (p : B.W x)
    (total : ∀ u, r u (D.toSet x) → ∃ v, F u v ∧ ∀ t, F u t → t = v)
    (H : B.Rich) : B.Functional (D.pull F) x := by
  intro u h
  obtain ⟨v,g,k⟩ := total _ ((D.mem (H.mem_good p h) p).mpr h)
  obtain ⟨b,w,rfl⟩ := D.onto v
  exact ⟨b,w,g,fun z e a => (D.eq e w).mp (k _ a)⟩

include I in
theorem replace (F : Y → Y → Prop) {Q : Z → Z → Prop}
    (E : B.Elementary C f (D.pull F) Q) (k : C.Square Q)
    (a : Y) (total : ∀ u, r u a → ∃ v, F u v ∧ ∀ t, F u t → t = v) :
    ∃ b, ∀ v, r v b ↔ ∃ u, r u a ∧ F u v := by
  obtain ⟨x,p,rfl⟩ := D.onto a
  obtain ⟨t,w,s⟩ := I.replacement E (D.proper I.small F) k p (D.functional p total I.small)
  refine ⟨D.toSet t,fun v => ?_⟩
  obtain ⟨y,q,rfl⟩ := D.onto v
  rw [D.mem q w,s y q]
  constructor
  · rintro ⟨u,h,g⟩
    exact ⟨_,(D.mem (I.small.mem_good p h) p).mpr h,g⟩
  rintro ⟨u,h,g⟩
  obtain ⟨b,z,rfl⟩ := D.onto u
  exact ⟨_,(D.mem z p).mp h,g⟩

variable [Ops M] {V : Interpretation M Y} {mode : Kind}

/-- For each certified outer code, one unary predicate coded diagonally
on the old segment and one binary expansion across the two segments. -/
structure Matrices (V : Interpretation M Y) (D : Collapse B V.mem)
    (C : Board Z) (f : X → Z) (mode : Kind) : Prop where
  one : ∀ p h, F1PA.ZF.Row mode 0 [p,h] → ∀ s, V.good s →
    B.Square (D.pull fun x _ => V.holds p (put s (num 0) x))
  two : ∀ p h, F1PA.ZF.Row mode 0 [p,h] → ∀ s, V.good s → ∃ Q,
    B.Elementary C f (D.pull fun x y => V.holds p (put (put s (num 0) x) (num 1) y)) Q ∧ C.Square Q

theorem theory [IsPA M] (D : Collapse B V.mem) (J : B.Inclusion C f)
    (L : Matrices V D C f mode) : V.ZFData mode := by
  refine ⟨V.fixed_ok (D.basic J (V.name (num 0))),?_,?_⟩
  · intro p h e s g
    exact D.separate J.small _ (L.one p h e s g)
  intro p h e s g a
  obtain ⟨_,u,v⟩ := L.two p h e s g
  exact D.replace J _ u v a

end Collapse

end
end F1PA.Labels

