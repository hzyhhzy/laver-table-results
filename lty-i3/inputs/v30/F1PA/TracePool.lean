import F1PA.TraceKey
/-! Separate a single set of pairs (exponent, key) for all cutoffs.
No family of algebras is a parameter of the defining formula. -/
namespace F1PA.Sets
open LTF.HUGE.Standard (PureZF)
open LTF.HUGE.Standard.Template
open LTF.B.Fm (setAt)
open LaverReflection (T Z N allZ exZ eqZ atZ memZ)
open LTF.A.Model (Ops IsPA num S le lt)
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 5500
variable {X M I J : Type} {r : X → X → Prop} {w v l k p g f u x y z a b c e j : X}
variable {Γ : (I → X) → Prop} {P Q : I → Prop}

open LTF.A.Model (add mul lt_irrefl le_refl zero_le lt_succ lt_of_lt_of_le
 lt_of_le_of_lt le_of_lt lt_succ_self zero_lt_succ le_trans le_of_not_lt not_lt_of_le lt_trans)
variable [Ops M] {A : Presentation r w M}

open Machine (Look Power Valid size Last)
open LTF.A.Model (num_lt le_antisymm zero_lt_one lt_iff_add succ_le_of_lt add_comm
  add_right_cancel add_left_cancel add_assoc add_zero add_succ zero_add le_add_left
  le_add_right lt_add_of_pos_right lt_add_of_pos_left lt_trichotomy lt_asymm)
variable {D : Algebra r} {m n i d : M}

variable {θ δ η U V W R T' G H Y q o s t : X}


def IndexedKey (A : Presentation r w M) (j k e R : X) :=
  ∃ h θ U g n m, lt (num 0) h ∧ At r k (A.bar h) θ ∧ Level r θ U ∧ MemTrace r U j g ∧
    A.bar n = e ∧ m = size n ∧ ReturnAt A θ U g m ∧ Key A θ U g R

theorem Local.indexed (A : Presentation r w M) (j k : X) {e R : I → X}
    (ve : Var Γ e) (vr : Var Γ R) :
    Local r Γ (fun i => IndexedKey A j k (e i) (R i)) := by
  unfold IndexedKey
  apply Local.existsM A
  apply Local.ex; apply Local.ex; apply Local.ex
  apply Local.existsM A; apply Local.existsM A
  apply Local.both
  · exact Local.lt A (.const _) (Var.use (More.prev (More.prev (More.prev (More.prev (More.prev More.this))))))
  apply Local.both (Local.at_ (.const _) (Var.use (More.prev (More.prev (More.prev (More.prev (More.prev More.this))))))
    (Var.use (More.prev (More.prev (More.prev (More.prev More.this))))))
  apply Local.both (Local.level (Var.use (More.prev (More.prev (More.prev (More.prev More.this)))))
    (Var.use (More.prev (More.prev (More.prev More.this)))))
  apply Local.both (Local.memTrace (Var.use (More.prev (More.prev (More.prev More.this))))
    (.const _) (Var.use (More.prev (More.prev More.this))))
  apply Local.both (Local.eq (Var.use (More.prev More.this)) ve.wk.wk.wk.wk.wk.wk)
  apply Local.both
  · have u : ∀ m n, Exponent r (A.bar (num 2)) (A.bar n) (A.bar m) ↔ m = size n :=
      fun m n => (A.power _ _ _).trans ⟨fun h => A.inj h,fun e => congrArg A.bar e⟩
    apply Local.change _ (fun _ => u _ _)
    exact Local.pow (.const _) (Var.use (More.prev More.this)) (Var.top _)
  apply Local.both
  · exact Local.returnAt A (Var.use (More.prev (More.prev (More.prev (More.prev More.this)))))
      (Var.use (More.prev (More.prev (More.prev More.this)))) (Var.use (More.prev (More.prev More.this))) (Var.top _)
  exact Local.key A (Var.use (More.prev (More.prev (More.prev (More.prev More.this)))))
    (Var.use (More.prev (More.prev (More.prev More.this)))) (Var.use (More.prev (More.prev More.this))) vr.wk.wk.wk.wk.wk.wk

theorem key_pool (A : Presentation r w M) (C : Core r w l v j k p) :
    ∃ F, ∀ e R, At r F e R ↔ IndexedKey A j k e R := by
  obtain ⟨B,b⟩ := pair_space A.U l
  obtain ⟨P,s⟩ := power_set A.U B
  obtain ⟨z,t⟩ := pair A.U w P
  obtain ⟨V,v⟩ := union A.U z
  obtain ⟨W,u⟩ := pair_space A.U V
  let test := fun q => ∃ e R, OP r q e R ∧ IndexedKey A j k e R
  have d : Local r (Root id) test := by
    unfold test
    apply Local.ex; apply Local.ex
    apply Local.both (Local.op (Var.root id).wk.wk (Var.use (More.prev More.this)) (Var.top _))
    exact Local.indexed A j k (Var.use (More.prev More.this)) (Var.top _)
  obtain ⟨F,H⟩ := Local.set A.U W d
  refine ⟨F,fun e R => ?_⟩
  constructor
  · rintro ⟨q,f,m⟩
    obtain ⟨_,a,c,o,l⟩ := (H _).mp f
    obtain ⟨rfl,rfl⟩ := m.inj o
    exact l
  intro h
  obtain ⟨q,o⟩ := ordered A.U e R
  refine ⟨q,(H q).mpr ⟨?_,_,_,o,h⟩,o⟩
  obtain ⟨i,θ,U,g,n,m,_,ht,_,_,rfl,_,_,key⟩ := h
  apply u _ _ _ ((v _).mpr ⟨w,t.left,A.mem _⟩) _ o
  apply (v _).mpr
  refine ⟨P,t.right,(s _).mpr ?_⟩
  intro a h
  obtain ⟨x,y,p,q,o⟩ := ((key _).mp h).small C (C.orbit.1.2 _ _ ht)
  exact b _ _ _ p q o

end
end F1PA.Sets
