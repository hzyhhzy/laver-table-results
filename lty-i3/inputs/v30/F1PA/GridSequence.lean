import F1PA.GridLimit
/-! Collect the whole internally indexed sequence of stable graphs.
A subset of a fixed power set suffices. -/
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


structure Collected (G : Grid A) (v p : X) : Prop where
  function : Fn r p w
  exact : ∀ i f, At r p (A.bar i) f ↔ G.limitGraph v i f

theorem collect (G : Grid A) (v : X) : ∃ p, G.Collected v p := by
  obtain ⟨b,t⟩ := pair_space A.U v
  obtain ⟨d,h⟩ := power_set A.U b
  have contains : ∀ i f, G.limitGraph v i f → r f d := by
    intro i f g
    apply (h _).mpr
    intro q o
    obtain ⟨x,y,a,b,m,_⟩ := (g q).mp o
    exact t _ _ _ a b m
  obtain ⟨c,p⟩ := pair A.U w d
  obtain ⟨e,j⟩ := union A.U c
  obtain ⟨B,k⟩ := pair_space A.U e
  have m : Local r (Root id) (fun z => ∃ i f, OP r z (A.bar i) f ∧ G.limitGraph v i f) := by
    apply Local.existsM A
    apply Local.ex
    apply Local.both (Local.op (Var.root id).wk.wk (Var.use (More.prev More.this)) (Var.top _))
    exact G.limit_def v (Var.top A.bar).wk (Var.top id)
  obtain ⟨s,u⟩ := m.set A.U B
  have q : ∀ i f, At r s (A.bar i) f ↔ G.limitGraph v i f := by
    intro i f
    constructor
    · rintro ⟨a,g,h⟩
      obtain ⟨_,n,F,o,l⟩ := (u a).mp g
      obtain ⟨t,rfl⟩ := h.inj o
      exact A.inj t ▸ l
    intro g
    obtain ⟨a,h⟩ := ordered A.U (A.bar i) f
    have ib := (j _).mpr ⟨w,p.left,A.mem i⟩
    have fb := (j _).mpr ⟨d,p.right,contains _ _ g⟩
    exact ⟨a,(u _).mpr ⟨k _ _ _ ib fb h,i,f,h,g⟩,h⟩
  refine ⟨s,⟨?_,?_⟩,q⟩
  · intro a z
    obtain ⟨_,i,f,o,_⟩ := (u _).mp z
    exact ⟨_,A.mem i,_,o⟩
  intro a z
  obtain ⟨i,rfl⟩ := A.full _ z
  obtain ⟨f,g⟩ := G.limit_exists v i
  exact ⟨_,(q _ _).mpr g,fun y e => g.unique ((q _ _).mp e)⟩

theorem Collected.get (d : G.Collected v p) (i : M) : ∃ f, At r p (A.bar i) f ∧ G.limitGraph v i f := by
  obtain ⟨f,t⟩ := d.function.get (A.mem i)
  exact ⟨_,t,(d.exact i f).mp t⟩

variable [IsPA M]

theorem finalValue.later (h : G.finalValue i x y) (a : M) :
    ∃ n, le a n ∧ G.act i n x y := by
  obtain ⟨t,k⟩ := h
  exact ⟨add a t,le_add_right ..,k _ (le_add_left ..)⟩

end Grid

end
end F1PA.Sets

