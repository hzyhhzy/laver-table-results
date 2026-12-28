import F1PA.LayerTable
/-! No function graph or internal elementarity is supplied in these
two hypotheses. Only evaluations of quadruples occur in them. -/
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


structure Action (r : Z → Z → Prop) (D E : Z) (R : Z → Z → Prop) where
  Small : Type
  Big : Type
  B : Board Small
  C : Board Big
  U : Z
  V : Z
  upper : Frame r U
  upper' : Frame r V
  original : Segment B r U
  shifted : Segment C r V
  f : Small → Big
  elem : B.Elementary C f B.child C.child
  sends : original.lifted shifted f D E
  data : ∀ x y, r x D → r y E → (R x y ↔ original.lifted shifted f x y)

structure Marked (r : Z → Z → Prop) (U V D E : Z) (J F G : Z → Z → Prop) where
  Small : Type
  Big : Type
  B : Board Small
  C : Board Big
  old : Segment B r U
  new : Segment C r V
  lift : Small → Big
  low : Small → Small → Prop
  high : Big → Big → Prop
  preserves : B.Elementary C lift low high
  acts : ∀ a, B.W a → J (old.val a) (new.val (lift a))
  source : ∀ z, r z D → ∃ x y, B.W x ∧ B.W y ∧ old.val x = z ∧ low x y ∧ F z (old.val y)
  target : ∀ x y, C.W x → C.W y → r (new.val x) E → high x y → G (new.val x) (new.val y)

variable {J F G : Z → Z → Prop} {u' v' t' : Z}

def Marked.record (H : Marked r U V D E J F G)
    (j : ∀ {x y}, J x y → At r t' x y) (f : ∀ {x y}, F x y → At r u' x y)
    (g : ∀ {x y}, G x y → At r v' x y) : ReadingPair r U V D E t' u' v' where
  Small := H.Small
  Big := H.Big
  B := H.B
  C := H.C
  old := H.old
  new := H.new
  lift := H.lift
  low := H.low
  high := H.high
  preserves := H.preserves
  acts := fun a p => j (H.acts a p)
  source := by
    intro z t
    obtain ⟨x,y,a,b,c,d,e⟩ := H.source z t
    exact ⟨x,y,a,b,c,d,f e⟩
  target := fun x y a b c d => g (H.target x y a b c d)

end
end F1PA.Labels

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


namespace Layer
variable (L : Layer A) {q D E F P B : X}

variable {L}

theorem sectionAt.function (s : L.sectionAt i n f)
    (J : Labels.Action r L.source L.target (L.point i n)) : Fn r f L.source := by
  let R := J.original.ambient J.shifted J.elem J.upper J.upper'
  have m : R.act L.source L.target := J.sends
  constructor
  · intro q h
    obtain ⟨x,y,o,v,_⟩ := (s _).mp h
    exact ⟨_,v,_,o⟩
  intro x d
  obtain ⟨y,k⟩ := R.get (R.src.trans _ (R.dom m) _ d)
  refine ⟨y,s.read.mpr ((J.data _ _ d (R.mem k m d)).mpr k),?_⟩
  intro z e
  have a := s.read.mp e
  exact R.unique k ((J.data _ _ d a.2.1).mp a)

def sectionAt.lift (s : L.sectionAt i n f)
    (J : Labels.Action r L.source L.target (L.point i n)) : Labels.Lift r f L.source L.target where
  Small := J.Small
  Big := J.Big
  B := J.B
  C := J.C
  U := J.U
  V := J.V
  upper := J.upper
  upper' := J.upper'
  original := J.original
  shifted := J.shifted
  f := J.f
  elem := J.elem
  sends := J.sends
  graph := s.function J
  agrees := by
    intro x y h
    have a := s.read.mp h
    exact (J.data _ _ a.1 a.2.1).mp a

end Layer

end
end F1PA.Sets

