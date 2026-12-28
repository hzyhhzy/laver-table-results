import F1PA.Interchange
/-! Separate the graph of trace composition on the given domain.
The ambient Lean operation is only an accessor for this graph. -/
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

variable {B D C F K P₁ P₂ P₃ R₁ R₂ R₃ : X}

variable {Y₁ Y₂ Y₃ Y₄ Y₅ : X}

def CodeEntry (r : X → X → Prop) (θ U B q : X) :=
  ∃ p x y z, OP r q p z ∧ OP r p x y ∧ r x B ∧ r y B ∧ r z B ∧ Compose r θ U x y z

theorem composition_code (Zf : PureZF r) (θ U B : X) :
    ∃ H, ∀ x y z, ProductAt r H x y z ↔
      r x B ∧ r y B ∧ r z B ∧ Compose r θ U x y z := by
  obtain ⟨D,d⟩ := pair_space Zf B
  obtain ⟨p,t⟩ := pair Zf D B
  obtain ⟨V,u⟩ := union Zf p
  obtain ⟨W,b⟩ := pair_space Zf V
  have h : Local r (Root id) (CodeEntry r θ U B) := by
    unfold CodeEntry
    apply Local.ex; apply Local.ex; apply Local.ex; apply Local.ex
    apply Local.both (Local.op (Var.root id).wk.wk.wk.wk (Var.use (More.prev (More.prev (More.prev More.this)))) (Var.top _))
    apply Local.both (Local.op (Var.use (More.prev (More.prev (More.prev More.this))))
      (Var.use (More.prev (More.prev More.this))) (Var.use (More.prev More.this)))
    apply Local.both (Local.mem (Var.use (More.prev (More.prev More.this))) (.const _))
    apply Local.both (Local.mem (Var.use (More.prev More.this)) (.const _))
    apply Local.both (Local.mem (Var.top _) (.const _))
    exact Local.compose (.const _) (.const _) (Var.use (More.prev (More.prev More.this)))
      (Var.use (More.prev More.this)) (Var.top _)
  obtain ⟨H,hH⟩ := Local.set Zf W h
  refine ⟨H,fun x y z => ?_⟩
  constructor
  · rintro ⟨s,o,q,m,g⟩
    obtain ⟨_,p,x',y',z',i,j,l⟩ := (hH _).mp m
    obtain ⟨rfl,rfl⟩ := g.inj i
    obtain ⟨rfl,rfl⟩ := o.inj j
    exact l
  rintro ⟨xB,yB,zB,e⟩
  obtain ⟨s,o⟩ := ordered Zf x y
  obtain ⟨q,j⟩ := ordered Zf s z
  have sv := (u s).mpr ⟨_,t.left,d _ _ _ xB yB o⟩
  have zv := (u z).mpr ⟨_,t.right,zB⟩
  exact ⟨_,o,q,(hH _).mpr ⟨b _ _ _ sv zv j,_,_,_,_,j,o,xB,yB,zB,e⟩,j⟩

namespace Interpolants
variable (Ω : Interpolants r θ U g)
variable [IsPA M] (A : Presentation r w M)
include A

theorem into_algebra :
    ∃ D : Algebra r, D.carrier = Ω.space ∧ D.one = Ω.one ∧ OnLevel D θ U := by
  obtain ⟨H,h⟩ := composition_code A.U θ U Ω.space
  have t (x y : X) : ∃ z, r x Ω.space → r y Ω.space → r z Ω.space ∧ Compose r θ U x y z := by
    by_cases u : r x Ω.space ∧ r y Ω.space
    · obtain ⟨z,l⟩ := Ω.total A.U u.1 u.2
      exact ⟨_,fun _ _ => l⟩
    exact ⟨Ω.one,fun a b => (u ⟨a,b⟩).elim⟩
  let op := fun x y => Classical.choose (t x y)
  have s {x y : X} (m : r x Ω.space) (n : r y Ω.space) :
      r (op x y) Ω.space ∧ Compose r θ U x y (op x y) :=
    Classical.choose_spec (t x y) m n
  have c {x y} (m : r x Ω.space) (n : r y Ω.space) := (s m n).1
  have l {x y} (m : r x Ω.space) (n : r y Ω.space) := (s m n).2
  have read {x y} (m : r x Ω.space) (n : r y Ω.space) (z : X) :
      ProductAt r H x y z ↔ op x y = z := by
    rw [h]
    exact ⟨fun u => (l m n).unique A.U Ω.lim Ω.level u.2.2.2,
      by rintro rfl; exact ⟨m,n,s m n⟩⟩
  have one {x} (m : r x Ω.space) : op Ω.one x = x :=
    (l Ω.mem m).unique A.U Ω.lim Ω.level (Ω.left_id A.U m)
  have last {x} (m : r x Ω.space) : op x Ω.one = Ω.one :=
    Ω.right_zero A m (c m Ω.mem) (l m Ω.mem)
  have ld {x y z} (m : r x Ω.space) (n : r y Ω.space) (v : r z Ω.space) :
      op x (op y z) = op (op x y) (op x z) :=
    Ω.ld A m n v (l m n) (l m v) (l n v) (l m (c n v)) (l (c m n) (c m v))
  exact ⟨⟨Ω.space,Ω.one,op,H,Ω.mem,@c,@read,@one,@last,@ld⟩,
    rfl,rfl,Ω.lim,Ω.level,Ω.id,@l⟩

end Interpolants
end
end F1PA.Sets
