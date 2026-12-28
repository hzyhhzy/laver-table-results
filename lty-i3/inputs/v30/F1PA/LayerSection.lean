import F1PA.AmbientElementary
/-! Starting with one set of quadruples ((i,n),(x,y)), collect
one graph for each active position. Here k = i+n+1. -/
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


structure Layer (A : Presentation r w M) where
  start : M
  high : X
  source : X
  target : X
  data : X

namespace Layer
variable (L : Layer A) {q D E F P B : X}


def active (i n : M) := le L.start (add i n)
def point (i n : M) (x y : X) :=
  r x L.source ∧ r y L.target ∧ ∃ s p, OP r s (A.bar i) (A.bar n) ∧ OP r p x y ∧ At r L.data s p
def cell (i n : M) (q : X) :=
  ∃ x y, OP r q x y ∧ L.point i n x y
def sectionAt (i n : M) (f : X) := ∀ q, r q f ↔ L.cell i n q

variable {a₁ a₂ : I → M} {x₁ x₂ : I → X}

theorem point_def (i : Var Γ (fun e => A.bar (a₁ e))) (n : Var Γ (fun e => A.bar (a₂ e)))
    (x : Var Γ x₁) (y : Var Γ x₂) :
    Local r Γ (fun e => L.point (a₁ e) (a₂ e) (x₁ e) (x₂ e)) := by
  unfold point
  apply Local.both (Local.mem x (.const _))
  apply Local.both (Local.mem y (.const _))
  apply Local.ex; apply Local.ex
  have s := (Var.top (Γ:=Γ) (id (α:=X))).wk (b:=id (α:=X))
  exact (Local.op s i.wk.wk n.wk.wk).both ((Local.op (Var.top _) x.wk.wk y.wk.wk).both
    (Local.at_ (.const _) s (Var.top _)))

theorem cell_def (i : Var Γ (fun e => A.bar (a₁ e))) (n : Var Γ (fun e => A.bar (a₂ e)))
    (q : Var Γ x₁) : Local r Γ (fun e => L.cell (a₁ e) (a₂ e) (x₁ e)) := by
  unfold cell
  apply Local.ex; apply Local.ex
  have s := (Var.top (Γ:=Γ) (id (α:=X))).wk (b:=id (α:=X))
  exact (Local.op q.wk.wk s (Var.top _)).both (L.point_def i.wk.wk n.wk.wk s (Var.top _))

theorem section_def (i : Var Γ (fun e => A.bar (a₁ e))) (n : Var Γ (fun e => A.bar (a₂ e)))
    (f : Var Γ x₁) : Local r Γ (fun e => L.sectionAt (a₁ e) (a₂ e) (x₁ e)) := by
  unfold sectionAt
  apply Local.all
  exact (Local.mem (Var.top _) f.wk).iff (L.cell_def i.wk n.wk (Var.top _))

theorem bound : ∃ B, ∀ i n q, L.cell i n q → r q B := by
  obtain ⟨p,d⟩ := pair A.U L.source L.target
  obtain ⟨s,h⟩ := union A.U p
  obtain ⟨B,k⟩ := pair_space A.U s
  refine ⟨B,?_⟩
  rintro i n q ⟨x,y,o,a,b,_⟩
  exact k _ _ _ ((h _).mpr ⟨_,d.left,a⟩) ((h _).mpr ⟨_,d.right,b⟩) o

theorem obtain_section (i n : M) : ∃ f, L.sectionAt i n f := by
  obtain ⟨B,s⟩ := L.bound
  obtain ⟨f,d⟩ := (L.cell_def (a₁:=fun _ => i) (a₂:=fun _ => n) (.const _) (.const _) (Var.root id)).set A.U B
  exact ⟨_,fun q => (d q).trans ⟨And.right,fun e => ⟨s _ _ _ e,e⟩⟩⟩

variable {L}
theorem sectionAt.unique (a : L.sectionAt i n f) (b : L.sectionAt i n g) : f = g :=
  ext A.U fun q => (a q).trans (b q).symm

theorem sectionAt.read (a : L.sectionAt i n f) : At r f x y ↔ L.point i n x y := by
  constructor
  · rintro ⟨q,h,o⟩
    obtain ⟨z,u,e,d⟩ := (a q).mp h
    obtain ⟨rfl,rfl⟩ := o.inj e
    exact d
  intro b
  obtain ⟨q,e⟩ := ordered A.U x y
  exact ⟨_,(a _).mpr ⟨_,_,e,b⟩,e⟩

end Layer

end
end F1PA.Sets

