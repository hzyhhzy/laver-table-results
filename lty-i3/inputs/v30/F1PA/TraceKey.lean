import F1PA.TraceMark
/-! Uniform recovery of the key of a table from the actual trace.
The model can separate keys without a set of chosen algebras. -/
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

variable {h : M}
def KeyEntry (A : Presentation r w M) (θ U g q : X) :=
  ∃ i y, OP r q (A.bar i) y ∧ ∃ z, Walk r θ U g (A.bar i) z ∧ Mark r θ z y

def Key (A : Presentation r w M) (θ U g R : X) :=
  ∀ q, r q R ↔ KeyEntry A θ U g q

def ReturnAt (A : Presentation r w M) (θ U g : X) (m : M) :=
  lt (num 0) m ∧ ∃ o, IdTrace r U o ∧ Walk r θ U g (A.bar m) o ∧
    ∀ i, lt (num 0) i → lt i m → ¬Walk r θ U g (A.bar i) o

namespace Local
variable (A) {Θ B G R : I → X}

theorem keyEntry (θ : Var Γ Θ) (u : Var Γ B) (g : Var Γ G) (p : Var Γ R) :
    Local r Γ (fun e => KeyEntry A (Θ e) (B e) (G e) (R e)) := by
  unfold KeyEntry
  apply Local.existsM A
  apply Local.ex
  apply Local.both (Local.op p.wk.wk (Var.use (More.prev More.this)) (Var.top _))
  apply Local.ex
  apply Local.both (Local.walk θ.wk.wk.wk u.wk.wk.wk g.wk.wk.wk
    (Var.use (More.prev (More.prev More.this))) (Var.top _))
  exact Local.mark θ.wk.wk.wk (Var.top _) (Var.use (More.prev More.this))

theorem key (θ : Var Γ Θ) (u : Var Γ B) (g : Var Γ G) (p : Var Γ R) :
    Local r Γ (fun e => Key A (Θ e) (B e) (G e) (R e)) := by
  unfold Key
  apply Local.all
  exact (Local.mem (Var.top _) p.wk).iff (Local.keyEntry A θ.wk u.wk g.wk (Var.top _))

theorem returnAt {a : I → M} (θ : Var Γ Θ) (u : Var Γ B) (g : Var Γ G)
    (p : Var Γ (fun e => A.bar (a e))) :
    Local r Γ (fun e => ReturnAt A (Θ e) (B e) (G e) (a e)) := by
  unfold ReturnAt
  apply Local.both (Local.lt A (a₁:=fun _ => num 0) (.const _) p)
  apply Local.ex
  apply Local.both (Local.idTrace u.wk (Var.top _))
  apply Local.both (Local.walk θ.wk u.wk g.wk p.wk (Var.top _))
  apply Local.forallM A
  apply Local.imp
  · exact Local.lt A (.const _) (Var.top _)
  apply Local.imp
  · exact Local.lt A (Var.top _) p.wk.wk
  exact (Local.walk θ.wk.wk u.wk.wk g.wk.wk (Var.top _) (Var.use (More.prev More.this))).neg
end Local

theorem KeyEntry.small (C : Core r w l v j k p) (t : r θ l) (h : KeyEntry A θ U g q) :
    Rectangle r l q := by
  obtain ⟨i,y,e,z,_,m⟩ := h
  refine ⟨_,_,C.2.1.1.1 _ C.2.2.1 _ (A.mem i),?_,e⟩
  rcases m with d|⟨rfl,_⟩
  · exact C.2.1.1.1 _ t _ d.1
  exact t

theorem key_exists (A : Presentation r w M) (C : Core r w l v j k p)
    (t : r θ l) (U g : X) : ∃ R, Key A θ U g R := by
  obtain ⟨E,hE⟩ := pair_space A.U l
  obtain ⟨R,x⟩ := Local.set A.U E (P:=KeyEntry A θ U g)
    (Local.keyEntry A (.const _) (.const _) (.const _) (Var.root id))
  refine ⟨R,fun q => ?_⟩
  rw [x]
  refine and_iff_right_of_imp ?_
  intro u
  obtain ⟨a,b,al,bl,q⟩ := u.small C t
  exact hE _ _ _ al bl q

namespace PowerSequence
variable (L : PowerSequence A D g)

theorem return_iff (B : OnLevel D θ U) (m : M) :
    ReturnAt A θ U g m ↔ L.First m := by
  constructor
  · rintro ⟨p,o,u,c,low⟩
    have eq := u.unique A.U B.id
    subst o
    exact ⟨p,(L.walk_iff B _ _).mp c,fun i x y e =>
      low i x y ((L.walk_iff B _ _).mpr e)⟩
  intro h
  exact ⟨h.1,_,B.id,(L.walk_iff B _ _).mpr h.2.1,fun i x y e =>
    h.2.2 i x y ((L.walk_iff B _ _).mp e)⟩

theorem points (B : Geometry D θ U) (k : Key A θ U g R) (n : M) :
    Points A n R (fun i => B.point A.U (L.val i)) := by
  constructor
  intro i _ y
  constructor
  · rintro ⟨q,hq,o⟩
    obtain ⟨a,b,t,z,u,m⟩ := (k _).mp hq
    obtain ⟨e,rfl⟩ := o.inj t
    have v := A.inj e
    subst a
    have d := (L.walk_iff B.toOnLevel i z).mp u
    subst z
    exact m.unique B.lim.1 (B.spec A.U _)
  intro eq
  subst y
  obtain ⟨q,o⟩ := ordered A.U (A.bar i) (B.point A.U (L.val i))
  exact ⟨_,(k _).mpr ⟨i,_,o,_,L.walk B.toOnLevel i,B.spec A.U _⟩,o⟩

end PowerSequence
end
end F1PA.Sets
