import YarnI3.WideApplication

/-! Collect a definable sequence of objects in one frame, and read any internally finite initial segment as a recursion graph. -/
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

namespace Wide
open LTF.A.Model (Ops IsPA num S add mul pair lt le le_refl zero_le lt_succ lt_succ_self lt_trans
  zero_lt_succ lt_of_le_of_lt lt_of_lt_of_le le_trans le_of_lt)
variable {M I : Type} [Ops M] {w v f x y z : X} {Γ : Scope I X}
variable {A : F1PA.Sets.Presentation r w M} {p : M → X}

def Listed (A : F1PA.Sets.Presentation r w M) (p : M → X) :=
  ∀ {I : Type} {Γ : Scope I X} {a : I → M} {b : I → X},
    Var Γ (fun e => A.bar (a e)) → Var Γ b → Local r Γ (fun e => b e = p (a e))

theorem Listed.collect (d : Listed A p) (B : Frame r v) (m : ∀ i, r (p i) v) :
    ∃ g, Fn r g w ∧ ∀ i, At r g (A.bar i) (p i) := by
  have spec : Local r (Root id) (fun z => ∃ i y, OP r z (A.bar i) y ∧ y = p i) := by
    apply Local.existsM A
    apply Local.ex
    apply Local.both (Local.op (Var.root id).wk.wk (Var.top A.bar).wk (Var.top _))
    exact d (Var.top A.bar).wk (Var.top _)
  obtain ⟨g,u⟩ := spec.set A.U v
  have each (i) : At r g (A.bar i) (p i) := by
    obtain ⟨o,t⟩ := ordered A.U (A.bar i) (p i)
    exact ⟨o,(u _).mpr ⟨B.op_mem (B.nat_mem ((A.omega _).mp (A.mem _))) (m i) t,i,_,t,rfl⟩,t⟩
  have dom (x) : r x w ↔ ∃ i, A.bar i = x := by
    constructor
    · intro h
      obtain ⟨i,rfl⟩ := A.full _ h
      exact ⟨i,rfl⟩
    rintro ⟨i,rfl⟩
    exact A.mem _
  refine ⟨g,(GraphList.maps dom A.inj m ?_ each).1,each⟩
  intro o h
  obtain ⟨_,i,y,t,rfl⟩ := (u o).mp h
  exact ⟨i,t⟩

variable [IsPA M]
theorem record (A : F1PA.Sets.Presentation r w M) {g : X}
    (q : Fn r g w) (d : ∀ i, At r g (A.bar i) (p i))
    {B : X → Prop} {F : X → X → Prop} (n : M)
    (a : B (p (num 0))) (b : ∀ i, lt i n → F (p i) (p (S i))) :
    RecGraph r B F (A.bar n) (p n) := by
  obtain ⟨g',t⟩ := q.truncate A.U (nice A.U A.omega ((A.omega _).mp (A.mem (S n)))).2.1
  have hit (i) (k : le i n) := (t.at_iff q ((A.order i (S n)).mpr (lt_succ.mpr k))).mpr (d i)
  refine ⟨_,_,_,A.next n,t.1,A.zero,⟨_,a,hit _ (zero_le _)⟩,hit _ (le_refl _),?_⟩
  intro j k
  obtain ⟨i,rfl⟩ := A.full _ ((nice A.U A.omega ((A.omega _).mp (A.mem n))).2.1 _ k)
  have h := (A.order _ _).mp k
  exact ⟨_,_,_,A.next i,hit _ (le_of_lt h),hit _ (LTF.A.Model.succ_le_of_lt h),b i h⟩

end Wide

end
end YarnI3
