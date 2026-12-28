import YarnI3.FiniteList

/-! An internal sequence of critical points by taking the inverse image of the common exit ordinal under each diagonal row. -/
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

namespace Interval
open LTF.A.Model (Ops IsPA num add S mul lt le pair pow le_refl le_trans zero_le lt_succ_self)
variable {M I : Type} [Ops M] {w v k u b f g x y z l D V : X} {Γ : Scope I X}
  {A : F1PA.Sets.Presentation r w M}

variable {G : Grid A} {κ : M → X}

def Threshold (G : Grid A) (d p : X) :=
  ∃ i x, OP r p (A.bar i) x ∧ G.act i (num 0) x d

theorem threshold_def (G : Grid A) (d : X) :
    Local r (Root id) (Threshold G d) := by
  unfold Threshold
  apply Local.existsM A
  apply Local.ex
  apply Local.both (Local.op (Var.root id).wk.wk (Var.top A.bar).wk (Var.top _))
  exact G.act_def (Var.top A.bar).wk (b := fun _ => num 0) (Var.const _) (Var.top _) (Var.const d)

theorem collect_critical (F : Frame r V) (nat : ∀ i, r (A.bar i) V)
    (inside : ∀ i, r (κ i) V) (low : ∀ i, r (κ i) b)
    (pre : ∀ i x, G.act i (num 0) x b ↔ x = κ i) :
    ∃ k, Maps r k w b ∧ ∀ i, At r k (A.bar i) (κ i) := by
  obtain ⟨k,h⟩ := (threshold_def G b).set A.U V
  have each (i) : At r k (A.bar i) (κ i) := by
    obtain ⟨p,t⟩ := ordered A.U (A.bar i) (κ i)
    exact ⟨p,(h p).mpr ⟨F.op_mem (nat _) (inside _) t,i,_,t,(pre _ _).mpr rfl⟩,t⟩
  have dom (x) : r x w ↔ ∃ i, A.bar i = x := by
    constructor
    · intro t
      obtain ⟨i,rfl⟩ := A.full _ t
      exact ⟨i,rfl⟩
    rintro ⟨i,rfl⟩
    exact A.mem _
  refine ⟨k,GraphList.maps dom A.inj low ?_ each,each⟩
  intro p m
  obtain ⟨_,i,x,t,y⟩ := (h p).mp m
  exact ⟨i,(pre _ _).mp y ▸ t⟩

end Interval

end
end YarnI3
