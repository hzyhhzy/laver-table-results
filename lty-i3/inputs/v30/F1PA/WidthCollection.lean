import F1PA.WidthSyntax
/-! Separate the transformed graph from a double powerset. This is
performed at one arbitrary internal stage, without a sequence of
externally indexed choices. -/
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
variable {G : Grid A} (L : G.Laws m)


def Image (G : Grid A) (u : X) (n i : M) (y : X) :=
  le G.start i ∧ ∃ x, At r u (A.bar i) x ∧ G.turn i n x y

theorem image_def (G : Grid A) (u : X) (n : M) {a : I → M} {b : I → X}
    (i : Var Γ (fun e => A.bar (a e))) (y : Var Γ b) :
    Local r Γ (fun e => G.Image u n (a e) (b e)) := by
  unfold Image
  apply Local.both (Local.leM A (.const _) i)
  apply Local.ex
  apply Local.both (Local.at_ (.const _) i.wk (Var.top _))
  exact G.turn_def i.wk (Var.const _) (Var.top _) y.wk

theorem pairs (G : Grid A) (u : X) (n : M) :
    Local r (Root id) (fun p => ∃ i y, OP r p (A.bar i) y ∧ G.Image u n i y) := by
  apply Local.existsM A
  apply Local.ex
  apply Local.both (Local.op (Var.root id).wk.wk (Var.use (More.prev More.this)) (Var.top _))
  exact G.image_def u n (Var.use (More.prev More.this)) (Var.top _)

variable [IsPA M]
include L

theorem image_bound (d : G.Walk n t u) (h : le t m) :
    ∃ b, ∀ i y, G.Image u n i y → r y b := by
  obtain ⟨b,p⟩ := L.bound (S t) (lt_succ.mp (LTF.A.Model.succ_lt_succ (lt_succ.mpr h)))
  refine ⟨b,?_⟩
  rintro i y ⟨k,x,a,q⟩
  exact p _ (L.rises _ _ (le_trans k (le_add_right ..)) h _ _ (d.2 i k x a).1 q)

theorem image_set (d : G.Walk n t u) (h : le t m) :
    ∃ v, ∀ i y, At r v (A.bar i) y ↔ G.Image u n i y := by
  obtain ⟨b,p⟩ := image_bound L d h
  obtain ⟨c,s⟩ := pair A.U w b
  obtain ⟨e,j⟩ := union A.U c
  obtain ⟨B,k⟩ := pair_space A.U e
  obtain ⟨v,l⟩ := (G.pairs u n).set A.U B
  refine ⟨v,fun i y => ⟨?_,?_⟩⟩
  · rintro ⟨z,q,a⟩
    obtain ⟨_,o,x,g,t⟩ := (l _).mp q
    obtain ⟨u,rfl⟩ := a.inj g
    exact A.inj u ▸ t
  intro t
  obtain ⟨z,q⟩ := ordered A.U (A.bar i) y
  have ib := (j _).mpr ⟨w,s.left,A.mem i⟩
  have yb := (j _).mpr ⟨b,s.right,p i y t⟩
  exact ⟨z,(l _).mpr ⟨k _ _ _ ib yb q,i,y,q,t⟩,q⟩

theorem image_range (d : G.Walk n t u) (h : le t m) :
    ∃ b, ∀ y, r y b ↔ ∃ i, G.Image u n i y := by
  obtain ⟨b,p⟩ := image_bound L d h
  have f : Local r (Root id) (fun y => ∃ i, G.Image u n i y) := by
    apply Local.existsM A
    exact G.image_def u n (Var.top _) (Var.root id).wk
  obtain ⟨B,F⟩ := f.set A.U b
  exact ⟨B,fun y => (F y).trans ⟨And.right,fun g => ⟨by
    obtain ⟨i,q⟩ := g; exact p i y q,g⟩⟩⟩

end Grid

end
end F1PA.Sets

