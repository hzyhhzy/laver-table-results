import F1PA.ChainAssignments
/-! Satisfaction on all the rank segments appears in a *single*
first-order formula used for induction on the inner language. -/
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

variable {D E Y Z B U V W F H J L N P Q R T : X}


theorem Local.table (N L : X) {a b : I → X} (v : Var Γ a) (d : Var Γ b) :
    Local r Γ (fun i => Table r N (a i) L (b i)) := by
  obtain ⟨A,k⟩ := v.expose
  obtain ⟨B,q⟩ := d.expose
  obtain ⟨C,h⟩ := (Var.const (Γ:=Γ) N).expose
  obtain ⟨D,p⟩ := (Var.const (Γ:=Γ) L).expose
  refine ⟨(A ++ B) ++ (C ++ D),fun i s t u => ?_⟩
  obtain ⟨x,v⟩ := k i s t u.left.left
  obtain ⟨y,d⟩ := q i s t u.left.right
  obtain ⟨n,g⟩ := h i s t u.right.left
  obtain ⟨l,f⟩ := p i s t u.right.right
  exact ⟨_,fun e => view_Table (g e) (v e) (f e) (d e)⟩

def Coherent (r : X → X → Prop) (N L D E : X) :=
  ∀ a, Maps r a N D → ∀ b c, Table r N D L b → Table r N E L c →
    ∀ p, r p L → (At r b p a ↔ At r c p a)

theorem Table.same (U : PureZF r) (h : Lang r N L) (b : Table r N D L B)
    (c : Table r N D L E) : ∀ p, r p L → ∀ a, Maps r a N D → (At r B p a ↔ At r E p a) := by
  have d : Local r (Root id) (fun p => ∀ a, Maps r a N D → (At r B p a ↔ At r E p a)) := by
    apply Local.all
    apply Local.imp (Local.maps (Var.top _) (.const _) (.const _))
    exact (Local.at_ (.const _) (Var.root id).wk (Var.top _)).iff
      (Local.at_ (.const _) (Var.root id).wk (Var.top _))
  apply h.induction U d
  · intro x y p u v e a m
    rcases e with e|e
    · exact ((b.2 a m).1 _ _ _ ⟨u,v,e⟩).trans ((c.2 a m).1 _ _ _ ⟨u,v,e⟩).symm
    exact ((b.2 a m).2.1 _ _ _ ⟨u,v,e⟩).trans ((c.2 a m).2.1 _ _ _ ⟨u,v,e⟩).symm
  · intro x p u g e a m
    rw [(b.2 a m).2.2.1 _ _ ⟨u,e⟩,(c.2 a m).2.2.1 _ _ ⟨u,e⟩,g a m]
  · intro x y p u g v f e a m
    rw [(b.2 a m).2.2.2.1 _ _ _ ⟨u,v,e⟩,(c.2 a m).2.2.2.1 _ _ _ ⟨u,v,e⟩,g a m,f a m]
  intro i x p u v f e a m
  rw [(b.2 a m).2.2.2.2 _ _ _ ⟨u,v,e⟩,(c.2 a m).2.2.2.2 _ _ _ ⟨u,v,e⟩]
  exact forall_congr' fun y => imp_congr_right fun t => f _ t.1

theorem Coherent.refl (U : PureZF r) (h : Lang r N L) : Coherent r N L D D :=
  fun a m _ _ b c p u => b.same U h c p u a m

theorem local_coherent (N L D : X) {a : I → X} (e : Var Γ a) :
    Local r Γ (fun i => Coherent r N L D (a i)) := by
  unfold Coherent
  apply Local.all
  apply Local.imp (Local.maps (Var.top _) (.const _) (.const _))
  apply Local.all; apply Local.all
  apply Local.imp (Local.table _ _ (.const _) (Var.use (More.prev More.this)))
  apply Local.imp (Local.table _ _ e.wk.wk.wk (Var.top _))
  apply Local.all
  apply Local.imp (Local.mem (Var.top _) (.const _))
  apply Local.iff
  · exact Local.at_ (Var.use (More.prev (More.prev More.this))) (Var.top _)
      (Var.use (More.prev (More.prev (More.prev More.this))))
  exact Local.at_ (Var.use (More.prev More.this)) (Var.top _)
    (Var.use (More.prev (More.prev (More.prev More.this))))


end
end F1PA.Sets

