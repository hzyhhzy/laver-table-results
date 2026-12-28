import YarnI3.UpperTails

/-! One set of padded ordinal ranks, cut at the actual segment bound. The underlying ternary relation may use set parameters. -/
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

namespace Upper
open LTF.A.Model (Ops IsPA num S le lt zero_le lt_succ_self le_refl lt_of_le_of_lt
  lt_of_lt_of_le lt_trans le_trans le_of_lt lt_irrefl)
open F1PA.Machine (size)
variable {M : Type} [Ops M] [IsPA M] {w l v j k p g x y z : X}
  {A : F1PA.Sets.Presentation r w M} {i a b m n : M}

open LTF.A.Model (add)
open F1PA.Machine (First)

def TailStep (i b e c d : M) : Prop :=
  ∃ t, First i b (S t) ∧ (lt c t ∨ (c = t ∧ lt d e))

def Continuing (P : M → M → M → Prop) (m : M) :=
  (∃ b e, lt b m ∧ P (num 0) b e) ∧
    ∀ i b e, P i b e → ∃ c d, P (S i) c d ∧ TailStep i b e c d

variable (A : F1PA.Sets.Presentation r w M)

def LocalFamily (P : M → M → M → Prop) :=
  ∀ {I : Type} {Γ : Scope I X} {i b e : I → M}, Var Γ (fun t => A.bar (i t)) →
    Var Γ (fun t => A.bar (b t)) → Var Γ (fun t => A.bar (e t)) →
    Local r Γ (fun t => P (i t) (b t) (e t))

def Saved (G k : X) (m : M) (P : M → M → M → Prop) (i : M) (x : X) :=
  (∃ b e z, P i b e ∧ At r G (A.bar b) z ∧ F1PA.Sets.Sum r z (A.bar e) x) ∧
    ∃ a, Bound r k (A.bar i) (A.bar m) a ∧ r x a

omit [IsPA M] in
theorem saved_local {P : M → M → M → Prop} (h : LocalFamily A P)
    (G k : X) (m : M) {I : Type} {Γ : Scope I X} {i : I → M} {x : I → X}
    (u : Var Γ (fun t => A.bar (i t))) (v : Var Γ x) :
    Local r Γ (fun t => Saved A G k m P (i t) (x t)) := by
  unfold Saved
  apply Local.both
  · apply Local.existsM A
    apply Local.existsM A
    apply Local.ex
    exact (h u.wk.wk.wk (Var.top _).wk.wk (Var.top _).wk).both
      ((Local.at_ (.const _) (Var.top _).wk.wk (.top _)).both
      (Local.sum (.top _) (Var.top _).wk v.wk.wk.wk))
  apply Local.ex
  apply Local.both _ (Local.mem v.wk (.top _))
  unfold Bound
  apply Local.ex
  exact (Local.sum u.wk.wk (.const _) (.top _)).both (Local.at_ (.const _) (.top _) (Var.top _).wk)

variable {A}

omit [IsPA M] in
theorem bound_iff (i m : M) (a : X) :
    Bound r k (A.bar i) (A.bar m) a ↔ At r k (A.bar (add i m)) a := by
  constructor
  · rintro ⟨z,h,g⟩
    rwa [(A.plus _ _ _).mp h] at g
  exact fun h => ⟨_,A.arithmetic.sum i m,h⟩

variable (C : Core r w l v j k p)
include C

omit [IsPA M] in
theorem saved_set {P : M → M → M → Prop} (h : LocalFamily A P) (G : X) (m : M) :
    ∃ F, ∀ i x, At r F (A.bar i) x ↔ Saved A G k m P i x := by
  obtain ⟨e,space⟩ := pair_space A.U l
  have formula : Local r (Root id)
      (fun a => ∃ i : M, ∃ x, OP r a (A.bar i) x ∧ Saved A G k m P i x) := by
    apply Local.existsM A
    apply Local.ex
    exact (Local.op (Var.root id).wk.wk (Var.top A.bar).wk (Var.top _)).both
      (saved_local A h G k m (Var.top A.bar).wk (Var.top _))
  obtain ⟨d,D⟩ := formula.set A.U e
  refine ⟨d,fun i x => ?_⟩
  constructor
  · rintro ⟨a,ha,op⟩
    obtain ⟨_,u,y,b,v⟩ := (D a).mp ha
    obtain ⟨eq,rfl⟩ := op.inj b
    exact (A.inj eq).symm ▸ v
  intro hx
  obtain ⟨u,s,b⟩ := hx.2
  have tr := C.2.1.1.1
  obtain ⟨a,q⟩ := ordered A.U (A.bar i) x
  have hi := C.orbit.1.2 _ _ ((bound_iff (A:=A) ..).mp s)
  have r := space a _ _ (tr w C.2.2.1 _ (A.mem i)) (tr _ hi x b) q
  exact ⟨a,(D _).mpr ⟨r,i,x,q,hx⟩,q⟩

end Upper

end
end YarnI3
