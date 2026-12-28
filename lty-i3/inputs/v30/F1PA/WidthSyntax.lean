import F1PA.WidthGrid
/-! Every quantity minimized below is defined in the inner model by
one ordinary formula with set parameters. -/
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


namespace Local
variable (A)
variable {a b c : I → M}

theorem plusEq (x : Var Γ (fun i => A.bar (a i))) (y : Var Γ (fun i => A.bar (b i)))
    (z : Var Γ (fun i => A.bar (c i))) :
    Local r Γ (fun i => add (a i) (b i) = c i) :=
  (Local.sum (r:=r) x y z).change fun _ => (A.plus ..).trans
    ⟨fun e => A.inj e.symm,fun e => congrArg _ e.symm⟩

theorem nextEq (x : Var Γ (fun i => A.bar (a i))) (y : Var Γ (fun i => A.bar (b i))) :
    Local r Γ (fun i => S (a i) = b i) :=
  (Local.succ (r:=r) x y).change fun _ =>
    ⟨fun e => A.inj ((A.next _).unique A.U e),fun e => e ▸ A.next _⟩

end Local

namespace Grid
variable (G : Grid A) {a b c : I → M} {d e f : I → X}

theorem low_def (t : Var Γ (fun i => A.bar (a i))) (x : Var Γ d) :
    Local r Γ (fun i => G.low (a i) (d i)) := by
  unfold low
  apply Local.ex
  exact (Local.at_ (.const _) t.wk (Var.top _)).both (Local.mem x.wk (Var.top _))

theorem act_def (i : Var Γ (fun i => A.bar (a i))) (n : Var Γ (fun i => A.bar (b i)))
    (x : Var Γ d) (y : Var Γ e) :
    Local r Γ (fun j => G.act (a j) (b j) (d j) (e j)) := by
  unfold act
  apply Local.ex; apply Local.ex
  have s := (Var.top (Γ:=Γ) (id (α:=X))).wk (b:=id (α:=X))
  exact (Local.op s i.wk.wk n.wk.wk).both ((Local.at_ (.const _) s (Var.top _)).both
    (Local.at_ (Var.top _) x.wk.wk y.wk.wk))

theorem turn_def (i : Var Γ (fun i => A.bar (a i))) (n : Var Γ (fun i => A.bar (b i)))
    (x : Var Γ d) (y : Var Γ e) :
    Local r Γ (fun j => G.turn (a j) (b j) (d j) (e j)) := by
  have h : Local r Γ (fun j => ∃ u, add (a j) (b j) = u ∧ G.act u (num 0) (d j) (e j)) := by
    apply Local.existsM A
    apply Local.both
    · exact Local.plusEq A i.wk n.wk (Var.top _)
    exact G.act_def (Var.top _) (Var.const _) x.wk y.wk
  exact h.change (fun j => by simp [turn])

theorem next_def (u : Var Γ f) (i : Var Γ (fun i => A.bar (a i)))
    (n : Var Γ (fun i => A.bar (b i))) (x : Var Γ d) :
    Local r Γ (fun j => G.next (f j) (a j) (b j) (d j)) := by
  have h : Local r Γ (fun j => ∃ v, S (a j) = v ∧ ∃ y q z, At r (f j) (A.bar v) y ∧
      G.turn v (b j) y q ∧ G.act (a j) (b j) (d j) z ∧ r q z) := by
    apply Local.existsM A
    apply Local.both (Local.nextEq A i.wk (Var.top _))
    apply Local.ex; apply Local.ex; apply Local.ex
    apply Local.both (Local.at_ u.wk.wk.wk.wk (Var.use (More.prev (More.prev (More.prev More.this)))) (Var.use (More.prev (More.prev More.this))))
    apply Local.both
    · apply G.turn_def
      · exact (Var.top A.bar).wk.wk.wk
      · exact n.wk.wk.wk.wk
      · exact (Var.top id).wk.wk
      exact (Var.top id).wk
    exact (G.act_def i.wk.wk.wk.wk n.wk.wk.wk.wk x.wk.wk.wk.wk (Var.top _)).both
      (Local.mem (Var.use (More.prev More.this)) (Var.top _))
  exact h.change (fun j => by simp [next])

theorem walk_def (n : Var Γ (fun i => A.bar (a i))) (t : Var Γ (fun i => A.bar (b i)))
    (u : Var Γ f) : Local r Γ (fun j => G.Walk (a j) (b j) (f j)) := by
  unfold Walk
  apply Local.both
  · apply Local.ex
    exact Local.at_ u.wk (.const _) (Var.top _)
  apply Local.forallM A
  apply Local.imp (Local.leM A (.const _) (Var.top _))
  apply Local.all
  apply Local.imp (Local.at_ u.wk.wk (Var.use (More.prev More.this)) (Var.top _))
  exact (G.low_def t.wk.wk (Var.top _)).both
    (G.next_def u.wk.wk (Var.use (More.prev More.this)) n.wk.wk (Var.top _))

theorem live_def (m : M) : Local r (Root A.bar) (G.Live m) := by
  unfold Live
  apply Local.existsM A
  apply Local.both (Local.plusEq A (Var.root A.bar).wk (Var.top _) (.const _))
  apply Local.ex
  exact G.walk_def (Var.root A.bar).wk.wk (Var.use (More.prev More.this)) (Var.top _)

end Grid

end
end F1PA.Sets

