import F1PA.RelativeNatural
/-! Closure of syntax in a limit rank, and absoluteness of each constructor. -/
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
variable {A : Presentation r w M}
variable {α β γ δ' ρ σ τ φ χ ψ ζ ξ μ ν ι π : InSet r V}

namespace Frame
variable (L : Frame r V)
include L

theorem num0_mem (h : Zero r x) : r x V := L.zero_mem h
theorem num0 (a : InSet r V) : Zero (Rel r V) a ↔ Zero r a.val := L.empty _

theorem num1_mem (h : F1 r x) : r x V := by
  obtain ⟨y,t,u⟩ := h
  exact L.succ_mem (L.num0_mem t) u

theorem num1 (a : InSet r V) : F1 (Rel r V) a ↔ F1 r a.val := by
  constructor
  · rintro ⟨y,u,t⟩
    exact ⟨_,(L.num0 _).mp u,(L.succ ..).mp t⟩
  rintro ⟨y,u,t⟩
  exact ⟨⟨y,L.num0_mem u⟩,(L.num0 _).mpr u,(L.succ ..).mpr t⟩

theorem num2_mem (h : F2 r x) : r x V := by
  obtain ⟨y,t,u⟩ := h
  exact L.succ_mem (L.num1_mem t) u

theorem num2 (a : InSet r V) : F2 (Rel r V) a ↔ F2 r a.val := by
  constructor
  · rintro ⟨y,u,t⟩
    exact ⟨_,(L.num1 _).mp u,(L.succ ..).mp t⟩
  rintro ⟨y,u,t⟩
  exact ⟨⟨y,L.num1_mem u⟩,(L.num1 _).mpr u,(L.succ ..).mpr t⟩

theorem num3_mem (h : F3 r x) : r x V := by
  obtain ⟨y,t,u⟩ := h
  exact L.succ_mem (L.num2_mem t) u

theorem num3 (a : InSet r V) : F3 (Rel r V) a ↔ F3 r a.val := by
  constructor
  · rintro ⟨y,u,t⟩
    exact ⟨_,(L.num2 _).mp u,(L.succ ..).mp t⟩
  rintro ⟨y,u,t⟩
  exact ⟨⟨y,L.num2_mem u⟩,(L.num2 _).mpr u,(L.succ ..).mpr t⟩

theorem num4_mem (h : F4 r x) : r x V := by
  obtain ⟨y,t,u⟩ := h
  exact L.succ_mem (L.num3_mem t) u

theorem num4 (a : InSet r V) : F4 (Rel r V) a ↔ F4 r a.val := by
  constructor
  · rintro ⟨y,u,t⟩
    exact ⟨_,(L.num3 _).mp u,(L.succ ..).mp t⟩
  rintro ⟨y,u,t⟩
  exact ⟨⟨y,L.num3_mem u⟩,(L.num3 _).mpr u,(L.succ ..).mpr t⟩

theorem tag0_mem (m : r x V) (h : Tag0 r p x) : r p V := by
  obtain ⟨_,u,t⟩ := h
  exact L.op_mem (L.num0_mem u) m t

theorem tag0 (a b : InSet r V) : Tag0 (Rel r V) a b ↔ Tag0 r a.val b.val := by
  constructor
  · rintro ⟨y,u,t⟩
    exact ⟨_,(L.num0 _).mp u,(L.op ..).mp t⟩
  rintro ⟨y,u,t⟩
  exact ⟨⟨y,L.num0_mem u⟩,(L.num0 _).mpr u,(L.op ..).mpr t⟩

theorem node0_mem (m : r x V) (n : r y V) (h : Node0 r p x y) : r p V := by
  obtain ⟨_,u,t⟩ := h
  exact L.tag0_mem (L.op_mem m n u) t

theorem node0 (a b c : InSet r V) : Node0 (Rel r V) a b c ↔ Node0 r a.val b.val c.val := by
  constructor
  · rintro ⟨y,u,t⟩
    exact ⟨_,(L.op ..).mp u,(L.tag0 ..).mp t⟩
  rintro ⟨y,u,t⟩
  exact ⟨⟨y,L.op_mem b.property c.property u⟩,(L.op ..).mpr u,(L.tag0 ..).mpr t⟩

theorem tag1_mem (m : r x V) (h : Tag1 r p x) : r p V := by
  obtain ⟨_,u,t⟩ := h
  exact L.op_mem (L.num1_mem u) m t

theorem tag1 (a b : InSet r V) : Tag1 (Rel r V) a b ↔ Tag1 r a.val b.val := by
  constructor
  · rintro ⟨y,u,t⟩
    exact ⟨_,(L.num1 _).mp u,(L.op ..).mp t⟩
  rintro ⟨y,u,t⟩
  exact ⟨⟨y,L.num1_mem u⟩,(L.num1 _).mpr u,(L.op ..).mpr t⟩

theorem node1_mem (m : r x V) (n : r y V) (h : Node1 r p x y) : r p V := by
  obtain ⟨_,u,t⟩ := h
  exact L.tag1_mem (L.op_mem m n u) t

theorem node1 (a b c : InSet r V) : Node1 (Rel r V) a b c ↔ Node1 r a.val b.val c.val := by
  constructor
  · rintro ⟨y,u,t⟩
    exact ⟨_,(L.op ..).mp u,(L.tag1 ..).mp t⟩
  rintro ⟨y,u,t⟩
  exact ⟨⟨y,L.op_mem b.property c.property u⟩,(L.op ..).mpr u,(L.tag1 ..).mpr t⟩

theorem tag2_mem (m : r x V) (h : Tag2 r p x) : r p V := by
  obtain ⟨_,u,t⟩ := h
  exact L.op_mem (L.num2_mem u) m t

theorem tag2 (a b : InSet r V) : Tag2 (Rel r V) a b ↔ Tag2 r a.val b.val := by
  constructor
  · rintro ⟨y,u,t⟩
    exact ⟨_,(L.num2 _).mp u,(L.op ..).mp t⟩
  rintro ⟨y,u,t⟩
  exact ⟨⟨y,L.num2_mem u⟩,(L.num2 _).mpr u,(L.op ..).mpr t⟩

theorem tag3_mem (m : r x V) (h : Tag3 r p x) : r p V := by
  obtain ⟨_,u,t⟩ := h
  exact L.op_mem (L.num3_mem u) m t

theorem tag3 (a b : InSet r V) : Tag3 (Rel r V) a b ↔ Tag3 r a.val b.val := by
  constructor
  · rintro ⟨y,u,t⟩
    exact ⟨_,(L.num3 _).mp u,(L.op ..).mp t⟩
  rintro ⟨y,u,t⟩
  exact ⟨⟨y,L.num3_mem u⟩,(L.num3 _).mpr u,(L.op ..).mpr t⟩

theorem node3_mem (m : r x V) (n : r y V) (h : Node3 r p x y) : r p V := by
  obtain ⟨_,u,t⟩ := h
  exact L.tag3_mem (L.op_mem m n u) t

theorem node3 (a b c : InSet r V) : Node3 (Rel r V) a b c ↔ Node3 r a.val b.val c.val := by
  constructor
  · rintro ⟨y,u,t⟩
    exact ⟨_,(L.op ..).mp u,(L.tag3 ..).mp t⟩
  rintro ⟨y,u,t⟩
  exact ⟨⟨y,L.op_mem b.property c.property u⟩,(L.op ..).mpr u,(L.tag3 ..).mpr t⟩

theorem tag4_mem (m : r x V) (h : Tag4 r p x) : r p V := by
  obtain ⟨_,u,t⟩ := h
  exact L.op_mem (L.num4_mem u) m t

theorem tag4 (a b : InSet r V) : Tag4 (Rel r V) a b ↔ Tag4 r a.val b.val := by
  constructor
  · rintro ⟨y,u,t⟩
    exact ⟨_,(L.num4 _).mp u,(L.op ..).mp t⟩
  rintro ⟨y,u,t⟩
  exact ⟨⟨y,L.num4_mem u⟩,(L.num4 _).mpr u,(L.op ..).mpr t⟩

theorem node4_mem (m : r x V) (n : r y V) (h : Node4 r p x y) : r p V := by
  obtain ⟨_,u,t⟩ := h
  exact L.tag4_mem (L.op_mem m n u) t

theorem node4 (a b c : InSet r V) : Node4 (Rel r V) a b c ↔ Node4 r a.val b.val c.val := by
  constructor
  · rintro ⟨y,u,t⟩
    exact ⟨_,(L.op ..).mp u,(L.tag4 ..).mp t⟩
  rintro ⟨y,u,t⟩
  exact ⟨⟨y,L.op_mem b.property c.property u⟩,(L.op ..).mpr u,(L.tag4 ..).mpr t⟩

theorem closed_self (q : Sub r x V) : Closed r x V :=
  ⟨fun _ _ _ h => h.2.2.elim (L.node0_mem (q _ h.1) (q _ h.2.1))
    (L.node1_mem (q _ h.1) (q _ h.2.1)),
    fun _ _ h => L.tag2_mem h.1 h.2,fun _ _ _ h => L.node3_mem h.1 h.2.1 h.2.2,
    fun _ _ _ h => L.node4_mem (q _ h.1) h.2.1 h.2.2⟩

theorem closed (a b : InSet r V) : Closed (Rel r V) a b ↔ Closed r a.val b.val := by
  constructor
  · rintro ⟨e,h,t,g⟩
    refine ⟨?_,?_,?_,?_⟩
    · rintro i j p ⟨u,w,q⟩
      have m := L.trans _ a.property i u
      have n := L.trans _ a.property j w
      have d := q.elim (L.node0_mem m n) (L.node1_mem m n)
      exact e ⟨_,m⟩ ⟨_,n⟩ ⟨_,d⟩ ⟨u,w,q.imp (L.node0 ..).mpr (L.node1 ..).mpr⟩
    · rintro i p ⟨u,q⟩
      have m := L.trans _ b.property i u
      exact h ⟨_,m⟩ ⟨_,L.tag2_mem m q⟩ ⟨u,(L.tag2 ..).mpr q⟩
    · rintro i j p ⟨u,w,q⟩
      have m := L.trans _ b.property i u
      have n := L.trans _ b.property j w
      exact t ⟨_,m⟩ ⟨_,n⟩ ⟨_,L.node3_mem m n q⟩ ⟨u,w,(L.node3 ..).mpr q⟩
    rintro i j p ⟨u,w,q⟩
    have m := L.trans _ a.property i u
    have n := L.trans _ b.property j w
    exact g ⟨_,m⟩ ⟨_,n⟩ ⟨_,L.node4_mem m n q⟩ ⟨u,w,(L.node4 ..).mpr q⟩
  rintro ⟨e,h,t,g⟩
  exact ⟨fun _ _ _ z => e _ _ _ ⟨z.1,z.2.1,z.2.2.imp (L.node0 ..).mp (L.node1 ..).mp⟩,
    fun _ _ z => h _ _ ⟨z.1,(L.tag2 ..).mp z.2⟩,
    fun _ _ _ z => t _ _ _ ⟨z.1,z.2.1,(L.node3 ..).mp z.2.2⟩,
    fun _ _ _ z => g _ _ _ ⟨z.1,z.2.1,(L.node4 ..).mp z.2.2⟩⟩

end Frame
end
end F1PA.Sets
