import F1PA.SegmentTruth
/-! An external map need not be a set of the model. In particular
the relation act below must never be used as a separation parameter. -/
namespace F1PA.Sets
open LTF.HUGE.Standard (PureZF)
open LTF.A.Model (Ops IsPA num S add le lt lt_succ_self lt_succ le_of_lt le_trans le_refl
  le_of_not_lt lt_of_lt_of_le lt_of_le_of_lt zero_le add_zero zero_add add_succ succ_add
  add_comm lt_trans add_le_add_left le_add_left le_add_right lt_irrefl not_lt_of_le
  zero_or_succ succ_inj)
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 6500
variable {X M I : Type} {r : X → X → Prop} {w v l k p g f u x y z a b c e j : X}
variable {Γ : Scope I X} [Ops M] {A : Presentation r w M}
variable {i n t m o d : M}


variable {θ δ η U V W G H Y s : X}
variable {B D E F J K L N : X}
open LTF.HUGE.Standard.Template
open LTF.B (Fm)
open LTF.B.Fm (Holds setAt)
open LaverReflection (T Z allZ exZ eqZ atZ memZ)


structure Ambient (r : X → X → Prop) (U V : X) where
  src : Frame r U
  dst : Frame r V
  act : X → X → Prop
  dom : ∀ {x y}, act x y → r x U
  range : ∀ {x y}, act x y → r y V
  get : ∀ {x}, r x U → ∃ y, act x y
  unique : ∀ {x y z}, act x y → act x z → y = z
  standard : ∀ (s : Nat → InSet r U) (t : Nat → InSet r V),
    (∀ i, act (s i).val (t i).val) → ∀ p, Holds (Rel r U) s p ↔ Holds (Rel r V) t p

theorem Ambient.carry_view (R : Ambient r U V) {s : Nat → InSet r U} {t : Nat → InSet r V}
    (h : ∀ i, R.act (s i).val (t i).val) {i : T} {φ : Z} {P Q : Prop}
    (a : View (Rel r U) i s φ P) (b : View (Rel r V) i t φ Q) : P ↔ Q := by
  obtain ⟨B,c,d⟩ := a
  exact d.symm.trans ((R.standard s t h B).trans (b.atForm c))


end
end F1PA.Sets


namespace F1PA.Labels
open F1PA.Sets
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 6000
variable {X Y Z : Type} {x y z a b c d u v s t p q w : X}
variable {r : Z → Z → Prop} {D E U V g h : Z}
open Board

open LTF.B (Fm)
open LTF.B.Fm (setAt Holds)
variable {B : Board X} {C : Board Y} {f : X → Y} {P : X → X → Prop} {Q : Y → Y → Prop}


namespace Segment
variable (L : Segment B r U) (H : Segment C r V) (e : B.Elementary C f P Q)

def lifted (f : X → Y) (a b : Z) := ∃ x, B.W x ∧ L.val x = a ∧ H.val (f x) = b

include e
theorem lifted_unique {a b c : Z} (h : L.lifted H f a b) (g : L.lifted H f a c) : b = c := by
  obtain ⟨x,d,rfl,rfl⟩ := h
  obtain ⟨y,u,t,rfl⟩ := g
  exact (H.eq ((e.well _).mp d) ((e.well _).mp u)).mpr
    ((e.sim _ _).mp ((L.eq d u).mp t.symm))

theorem lifted_standard (s : Nat → InSet r U) (t : Nat → InSet r V)
    (m : ∀ i, L.lifted H f (s i).val (t i).val) (p : Fm) :
    Holds (Rel r U) s p ↔ Holds (Rel r V) t p := by
  obtain ⟨a,q⟩ := Classical.axiomOfChoice m
  exact (L.test (s:=a) (t:=s) (fun i => ⟨(q i).1,(q i).2.1⟩) p).symm.trans
    ((e.test a p).trans (H.test (s:=fun i => f (a i)) (t:=t)
      (fun i => ⟨(e.well _).mp (q i).1,(q i).2.2⟩) p))

def ambient (e : B.Elementary C f P Q) (d : Frame r U) (k : Frame r V) :
    Ambient r U V where
  src := d
  dst := k
  act := L.lifted H f
  dom := by rintro _ _ ⟨_,w,rfl,_⟩; exact L.inside w
  range := by rintro _ _ ⟨_,w,_,rfl⟩; exact H.inside ((e.well _).mp w)
  get := by
    intro x h
    obtain ⟨a,u,rfl⟩ := L.onto _ h
    exact ⟨_,a,u,rfl,rfl⟩
  unique := L.lifted_unique H e
  standard := L.lifted_standard H e

end Segment
end
end F1PA.Labels
