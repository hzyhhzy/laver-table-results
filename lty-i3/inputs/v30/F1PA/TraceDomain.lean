import F1PA.OrbitLimit

/-! The admissible family and the relation between traces and target
ordinals are sets. A relation can have several target witnesses. -/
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
variable [Ops M]

variable {θ δ η U V W R T' G H Y d q o s t : X}

variable {a' b' c' f' g' : X}

variable {B D F K P₁ P₂ P₃ R₁ R₂ R₃ : X}

variable {Y₁ Y₂ Y₃ Y₄ Y₅ : X}
def Admissible (r : X → X → Prop) (θ U η R b F V : X) :=
  Limit r b ∧ Sub r θ b ∧ Sub r b η ∧ Level r b V ∧ Elem r F U V ∧
    MemTrace r U F R ∧ Cuts r θ F

def TargetAt (r : X → X → Prop) (θ U η R b : X) :=
  ∃ F V, Admissible r θ U η R b F V

theorem Local.cuts (θ : X) {f : I → X} (p : Var Γ f) :
    Local r Γ (fun e => Cuts r θ (f e)) := by
  unfold Cuts
  apply Local.all
  apply Local.imp (Local.mem (Var.top _) (.const _))
  apply Local.all
  apply Local.imp (Local.at_ p.wk.wk (Var.use (More.prev More.this)) (Var.top _))
  apply Local.imp (Local.mem (Var.use (More.prev More.this)) (Var.top _))
  apply Local.all
  apply Local.imp
  · exact (Local.mem (Var.top _) (.const _)).either (Local.eq (Var.top _) (.const _))
  apply Local.imp (Local.mem (Var.use (More.prev (More.prev More.this))) (Var.top _))
  apply Local.ex; apply Local.ex
  apply Local.both (Local.mem (Var.use (More.prev More.this)) (Var.use (More.prev (More.prev More.this))))
  apply Local.both (Local.at_ p.wk.wk.wk.wk.wk (Var.use (More.prev More.this)) (Var.top _))
  exact (Local.mem (Var.top _) (Var.use (More.prev (More.prev More.this)))).neg

theorem Local.targetAt (θ U η : X) {x y : I → X} (h : Var Γ x) (p : Var Γ y) :
    Local r Γ (fun e => TargetAt r θ U η (x e) (y e)) := by
  unfold TargetAt Admissible
  apply Local.ex; apply Local.ex
  apply Local.both (Local.limit_ p.wk.wk)
  apply Local.both (Local.sub (.const _) p.wk.wk)
  apply Local.both (Local.sub p.wk.wk (.const _))
  apply Local.both (Local.level p.wk.wk (Var.top _))
  apply Local.both (Local.elem (Var.use (More.prev More.this)) (.const _) (Var.top _))
  apply Local.both (Local.memTrace (.const _) (Var.use (More.prev More.this)) h.wk.wk)
  exact Local.cuts _ (Var.use (More.prev More.this))

theorem Admissible.inc (Zf : PureZF r) (o : Ordinal r θ) (L : Level r θ U)
    (h : Admissible r θ U η R b F V) : Sub r U V := by
  rcases Ordinal.subset Zf o.1 h.1.1 h.2.1 with q|q
  · exact h.2.2.2.1.below Zf h.1.1 q L
  subst b
  have eq := L.unique Zf o.1 h.2.2.2.1
  rw [eq]
  exact fun _ p => p

theorem Admissible.trans (h : Admissible r θ U η R b F V) : Trans r V :=
  h.2.2.2.1.transitive h.1.1.1

theorem TargetAt.clean (h : TargetAt r θ U η R b) : Clean r U R := by
  obtain ⟨_,_,_,_,_,_,_,m,_⟩ := h
  exact m.clean

theorem TargetAt.bounded (Zf : PureZF r) (o : Ordinal r η) (h : TargetAt r θ U η R b)
    (s : Succ r η t) : r b t := by
  obtain ⟨_,_,l,_,sub,_⟩ := h
  exact (s _).mpr (Ordinal.subset Zf l.1.1 o sub)

theorem domain_sets (Zf : PureZF r) (o : Ordinal r η) (θ U : X) :
    ∃ S H t, Succ r η t ∧
      (∀ R, r R S ↔ ∃ b, TargetAt r θ U η R b) ∧ (∀ R b, At r H R b ↔ TargetAt r θ U η R b) := by
  obtain ⟨t,q⟩ := succ Zf η
  obtain ⟨B,v⟩ := pair_space Zf U
  obtain ⟨P,u⟩ := power_set Zf B
  have small {R b} (a : TargetAt r θ U η R b) : r R P := by
    apply (u _).mpr
    intro z m
    obtain ⟨x,y,k,l,s⟩ := a.clean z m
    exact v _ _ _ k l s
  obtain ⟨S,a⟩ := Local.set Zf P (P:=fun R => ∃ b, TargetAt r θ U η R b) (by
    apply Local.ex
    exact Local.targetAt _ _ _ (Var.root id).wk (Var.top _))
  obtain ⟨c,p⟩ := pair Zf P t
  obtain ⟨d,g⟩ := union Zf c
  obtain ⟨V,k⟩ := pair_space Zf d
  obtain ⟨H,m⟩ := Local.set Zf V (P:=fun x => ∃ R b, OP r x R b ∧ TargetAt r θ U η R b) (by
    apply Local.ex; apply Local.ex
    apply Local.both (Local.op (Var.root id).wk.wk (Var.use (More.prev More.this)) (Var.top _))
    exact Local.targetAt _ _ _ (Var.use (More.prev More.this)) (Var.top _))
  refine ⟨S,H,t,q,?_,?_⟩
  · intro R
    rw [a]
    exact and_iff_right_of_imp fun h => h.elim fun _ l => small l
  intro R b
  constructor
  · rintro ⟨z,h,i⟩
    obtain ⟨_,_,_,j,d⟩ := (m _).mp h
    obtain ⟨rfl,rfl⟩ := i.inj j
    exact d
  intro a
  obtain ⟨x,xp⟩ := ordered Zf R b
  have xd := (g _).mpr ⟨_,p.left,small a⟩
  have bd := (g _).mpr ⟨_,p.right,a.bounded Zf o q⟩
  exact ⟨_,(m _).mpr ⟨k _ _ _ xd bd xp,_,_,xp,a⟩,xp⟩

end
end F1PA.Sets
