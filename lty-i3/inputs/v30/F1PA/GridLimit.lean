import F1PA.CofinalImages
/-! §21. Construct the stable limit graph by separation. The meaning
of a value is eventual agreement over the internal offsets. -/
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

namespace Grid
variable {G : Grid A}

variable {q D E Y Z : X}


def finalValue (G : Grid A) (i : M) (x y : X) :=
  ∃ t, ∀ n, le t n → G.act i n x y
def record (G : Grid A) (v : X) (i : M) (q : X) :=
  ∃ x y, r x v ∧ r y v ∧ OP r q x y ∧ G.finalValue i x y
def limitGraph (G : Grid A) (v : X) (i : M) (f : X) :=
  ∀ q, r q f ↔ G.record v i q

variable {a₁ a₂ : I → M} {x₁ x₂ : I → X}

theorem record_def (G : Grid A) (v : X)
    (i : Var Γ (fun e => A.bar (a₁ e))) (q : Var Γ x₁) :
    Local r Γ (fun e => G.record v (a₁ e) (x₁ e)) := by
  unfold record finalValue
  apply Local.ex; apply Local.ex
  apply Local.both (Local.mem (Var.use (More.prev More.this)) (.const _))
  apply Local.both (Local.mem (Var.top _) (.const _))
  apply Local.both (Local.op q.wk.wk (Var.use (More.prev More.this)) (Var.top _))
  apply Local.existsM A
  apply Local.forallM A
  apply Local.imp (Local.leM A (Var.top A.bar).wk (Var.top _))
  apply G.act_def
  · exact i.wk.wk.wk.wk
  · exact Var.top _
  · exact (Var.top id).wk.wk.wk
  exact (Var.top id).wk.wk

theorem limit_def (G : Grid A) (v : X)
    (i : Var Γ (fun e => A.bar (a₁ e))) (f : Var Γ x₁) :
    Local r Γ (fun e => G.limitGraph v (a₁ e) (x₁ e)) := by
  unfold limitGraph
  apply Local.all
  exact (Local.mem (Var.top _) f.wk).iff (G.record_def v i.wk (Var.top _))

theorem limit_exists (G : Grid A) (v : X) (i : M) : ∃ f, G.limitGraph v i f := by
  obtain ⟨B,t⟩ := pair_space A.U v
  obtain ⟨f,q⟩ := (G.record_def v (a₁:=fun _ => i) (Var.const _) (Var.root id)).set A.U B
  refine ⟨f,fun z => (q z).trans ⟨And.right,fun h => ⟨?_,h⟩⟩⟩
  obtain ⟨x,y,d,e,o,_⟩ := h
  exact t _ _ _ d e o

theorem limitGraph.unique (d : G.limitGraph v i f) (e : G.limitGraph v i g) : f = g :=
  ext A.U fun x => (d x).trans (e x).symm

theorem limitGraph.read (d : G.limitGraph v i f) :
    At r f x y ↔ r x v ∧ r y v ∧ G.finalValue i x y := by
  constructor
  · rintro ⟨q,t,e⟩
    obtain ⟨a,b,u,w,o,z⟩ := (d _).mp t
    obtain ⟨rfl,rfl⟩ := e.inj o
    exact ⟨u,w,z⟩
  rintro ⟨t,h,p⟩
  obtain ⟨a,b⟩ := ordered A.U x y
  exact ⟨a,(d a).mpr ⟨x,y,t,h,b,p⟩,b⟩

end Grid

end
end F1PA.Sets

