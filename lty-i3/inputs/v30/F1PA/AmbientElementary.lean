import F1PA.AmbientSlice
/-! Lemma 19.1. Standard elementarity of the upper map and existence
of its restriction as a set imply internal elementarity of that
restriction. The conclusion quantifies over *all* codes. -/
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
variable {Γ : Scope I X} [Ops M]
variable {i n t m o d : M}


variable {θ δ η U V W G H Y s : X}
variable {B D E F J K L N : X}
open LTF.HUGE.Standard.Template
open LTF.B (Fm)
open LTF.B.Fm (Holds setAt)
open LaverReflection (T Z allZ exZ eqZ atZ memZ)

namespace Ambient
variable {R : Ambient r U V}
namespace Slice
variable (Sg : R.Slice F D E) (A : Presentation r w M)
include Sg A


theorem elementary : Elem r F D E := by
  refine ⟨⟨Sg.graph,fun _ _ q => R.mem (Sg.agrees q) Sg.sends (Sg.graph.dom q)⟩,?_⟩
  intro n h
  obtain ⟨l,lang⟩ := Sg.base.available n h
  have fd := Sg.sends
  have d := R.dom fd
  have fn := Sg.agrees (Sg.fixes_nat A h)
  have fl := Sg.fixes_language A h lang
  have nv := R.dom fn
  have lv := R.dom fl
  obtain ⟨a,u⟩ := R.src.satisfaction d h lang
  obtain ⟨b,fab⟩ := R.get (R.src.table_mem lv nv d u)
  have v := (R.table fn fd fl fab).mp u
  refine ⟨_,_,_,lang,u,v,?_⟩
  intro x q
  obtain ⟨y,p⟩ := R.get (R.src.maps_mem nv d q)
  refine ⟨_,(R.maps p fn fd).mp q,?_,fun i r' =>
    R.graph fab (Sg.agrees (Sg.fixes_formula A h lang i r')) p⟩
  intro i im
  obtain ⟨z,xz⟩ := q.1.get im
  obtain ⟨s,zs⟩ := Sg.graph.get (q.2 _ _ xz)
  have fi := Sg.fixes_nat A ((A.omega _).mp ((nice A.U A.omega h).2.1 _ im))
  exact ⟨_,_,xz,(R.graph p (Sg.agrees fi) (Sg.agrees zs)).mp xz,zs⟩

end Slice
end Ambient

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


/-- A map of the two *larger* label segments, with the graph on the
smaller segment. Only pointwise agreement is required. -/
structure Lift (r : Z → Z → Prop) (F D E : Z) where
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
  graph : Fn r F D
  agrees : ∀ x y, At r F x y → original.lifted shifted f x y

theorem Lift.elementary {F w : Z} {M : Type} [LTF.A.Model.Ops M]
    (J : Lift r F D E) (A : Presentation r w M) (b : Frame r D) (n : Frame r E) :
    Elem r F D E := by
  let R := J.original.ambient J.shifted J.elem J.upper J.upper'
  have q : R.Slice F D E := ⟨b,n,J.sends,J.graph,fun {x y} => J.agrees x y⟩
  exact q.elementary A

end
end F1PA.Labels
