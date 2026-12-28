import YarnI3.DefiniteImage

/-! Iterate a definable single-valued relation over the internal omega of any ZF universe. No choice axiom is used in the object universe. -/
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

namespace Absoluteness
open LTF.A.Model (Ops IsPA num S lt le)
variable {I : Type} {Γ : Scope I X} {u v t : I → X}
  {D : YarnI3.Presentation} {w d b c x y z f g h p q a : X}

variable {P : X → X → Prop}

theorem Binary.iterate (e : Binary r P) (a : X) :
    Binary r (RecGraph r (fun z => a = z) P) := by
  intro I Γ m y vm vy
  unfold RecGraph
  apply Local.ex; apply Local.ex; apply Local.ex
  apply Local.both (Local.succ vm.wk.wk.wk (Var.use (More.prev (More.prev More.this))))
  apply Local.both (Local.fn (Var.use (More.prev More.this)) (Var.use (More.prev (More.prev More.this))))
  apply Local.both (Local.empty (Var.top _))
  apply Local.both
  · apply Local.ex
    exact (Local.eq (Var.const a) (Var.top _)).both
      (Local.at_ (Var.use (More.prev (More.prev More.this))) (Var.use (More.prev More.this)) (Var.top _))
  apply Local.both (Local.at_ (Var.use (More.prev More.this)) vm.wk.wk.wk vy.wk.wk.wk)
  apply Local.all
  apply Local.imp (Local.mem (Var.top _) vm.wk.wk.wk.wk)
  apply Local.ex; apply Local.ex; apply Local.ex
  apply Local.both (Local.succ (Var.use (More.prev (More.prev (More.prev More.this))))
    (Var.use (More.prev (More.prev More.this))))
  apply Local.both (Local.at_ (Var.use (More.prev (More.prev (More.prev (More.prev (More.prev More.this))))))
    (Var.use (More.prev (More.prev (More.prev More.this)))) (Var.use (More.prev More.this)))
  apply Local.both (Local.at_ (Var.use (More.prev (More.prev (More.prev (More.prev (More.prev More.this))))))
    (Var.use (More.prev (More.prev More.this))) (Var.top _))
  exact e (Var.use (More.prev More.this)) (Var.top _)

theorem Binary.trajectory (e : Binary r P) (U : PureZF r) (W : Omega r w) (m : r a d)
    (step : ∀ x, r x d → ∃ y, P x y ∧ ∀ z, P x z → z = y)
    (into : ∀ x y, r x d → P x y → r y d) :
    ∃ f, Maps r f w d ∧ ∀ i, r i w → ∃ k x y, Succ r i k ∧ At r f i x ∧ At r f k y ∧ P x y := by
  let Q := RecGraph r (fun z => a = z) P
  have total (i) (iw : r i w) : ∃ x, r x d ∧ Q i x := by
    apply induction_set U W (P:=fun i => ∃ x, r x d ∧ Q i x) _ _ _ iw
    · apply Local.set U w
      apply Local.ex
      exact (Local.mem (Var.top id) (Var.const d)).both
        (e.iterate a (Var.root id).wk (Var.top id))
    · exact fun _ o => ⟨a,m,RecGraph.start U o rfl⟩
    rintro i k _ next ⟨x,xd,t⟩
    obtain ⟨y,p,_⟩ := step x xd
    exact ⟨y,into _ _ xd p,RecGraph.next U t next p⟩
  have unique {i x y} (iw : r i w) (u : Q i x) (v : Q i y) : x = y := by
    refine RecGraph.uniqueIn U W ((W _).mp iw) (space:=d)
      (B:=fun z => a = z) (F:=P) ?_ ?_ u v
    · rintro _ _ rfl rfl
      exact ⟨rfl,m⟩
    intro x y z t f g
    obtain ⟨_,_,j⟩ := step x t
    exact ⟨(j _ f).trans (j _ g).symm,into x y t f⟩
  obtain ⟨f,g,h⟩ := Binary.graph (d:=w) (e.iterate a) U (by
    intro i iw
    obtain ⟨x,_,t⟩ := total i iw
    exact ⟨x,t,fun _ v => unique iw v t⟩)
  refine ⟨f,⟨g,?_⟩,?_⟩
  · intro i x t
    obtain ⟨iw,q⟩ := (h i x).mp t
    obtain ⟨y,yd,yq⟩ := total _ iw
    exact (unique iw yq q) ▸ yd
  intro i iw
  obtain ⟨x,xd,t⟩ := total i iw
  obtain ⟨y,p,_⟩ := step x xd
  obtain ⟨k,l⟩ := F1PA.Sets.succ U i
  exact ⟨k,x,y,l,(h _ _).mpr ⟨iw,t⟩,
    (h _ _).mpr ⟨W.next U iw l,RecGraph.next U t l p⟩,p⟩

end Absoluteness

end
end YarnI3
