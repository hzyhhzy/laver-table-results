import F1PA.TracePool
/-! The one-step compatibility of ordinary application with trace
application is used only along the given sequence of powers. -/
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

def Transfer (r : X → X → Prop) (w l v j p θ U g : X) :=
  ∀ i, r i w → ∀ f f', At r p i f → Elem r f v v → Applied r l j f f' → Fn r f' v →
    ∀ T R, MemTrace r U f T → MemTrace r U f' R → Compose r θ U g T R

namespace PowerSequence
variable (L : PowerSequence A D g) [IsPA M]

theorem action (C : Core r w l v j k p) (B : OnLevel D θ U) (initial : MemTrace r U j g)
    (compat : Transfer r w l v j p θ U g) (ret : L.First m) (i a : M) (f : X)
    (pf : At r p (A.bar i) f) (pow : Power m i a) : MemTrace r U f (L.val a) := by
  let P := fun i => ∀ a, Power m i a → ∀ f, At r p (A.bar i) f → MemTrace r U f (L.val a)
  have definable : Local r (Root A.bar) P := by
    unfold P
    apply Local.forallM A
    apply Local.imp
    · exact Local.power A m (Var.root _).wk (Var.top _)
    apply Local.all
    apply Local.imp (Local.at_ (.const _) (Var.root _).wk.wk (Var.top _))
    have z : Local r (More (More (Root A.bar) A.bar) id)
        (fun e => ∃ x, L.val e.1.2 = x ∧ MemTrace r U e.2 x) := by
      apply Local.ex
      apply Local.both
      · exact L.value (Var.use (More.prev (More.prev More.this))) (Var.top _)
      exact Local.memTrace (.const _) (Var.use (More.prev More.this)) (Var.top _)
    exact z.change fun _ => ⟨by rintro ⟨_,rfl,h⟩; exact h,fun h => ⟨_,rfl,h⟩⟩
  suffices P i from this a pow f pf
  apply A.strong definable
  intro n ih b u y d
  rcases u.out with ⟨rfl,rfl⟩|⟨t,z,rfl,h,q⟩
  · rw [C.powers.1.unique d (C.power_zero A),L.first]
    exact initial
  obtain ⟨x,z',px,pz,e,ap⟩ := C.next_power A t
  have eq := C.powers.1.unique pz d
  subst z'
  have t₀ := ih t (lt_succ_self t) z h x px
  obtain ⟨R,H⟩ := trace_exists A.U U y
  have op := compat _ (A.mem t) x y px e ap (C.element A d).1.1 _ _ t₀ H
  have z₀ : D.op g (L.val z) = L.val b := by
    have e := L.table ret.2.1 (show Look m (num 1) z b from q)
    rw [L.first] at e
    exact e
  have eq := op.unique A.U B.lim B.rank (B.law L.seed (L.valid z))
  rw [← z₀,← eq]
  exact H

theorem reset_point (B : Geometry D θ U) (a t b : M)
    (h : ¬r (B.point A.U (L.val a)) (B.point A.U (L.val b))) :
    ¬r (B.point A.U (L.val (add a t))) (B.point A.U (L.val b)) ↔
    ¬r (B.point A.U (L.val t)) (B.point A.U (L.val b)) := by
  obtain ⟨lim,W,l⟩ := B.cut_rank A.U (L.valid b)
  have sub := (B.spec A.U (L.val b)).sub B.lim.1
  have cut (i : M) := (B.spec A.U (L.val i)).cut A.U B.lim.1 lim.1.1 sub
  have s := B.fixes (L.valid a) lim sub l ((cut a).mp h)
  rw [cut,cut]
  exact (L.reset B.toOnLevel lim l sub s t).quiet A.U lim.1.1 l

theorem asBlock (C : Core r w l v j k p) (B : Geometry D θ U)
    (z : At r k (A.bar (num 0)) a) (height : At r k (A.bar h) θ)
    (init : Generator r l v j a θ U g) (compat : Transfer r w l v j p θ U g)
    (H : L.First (size n)) (K : Key A θ U g R) :
    ∃ T : TraceBlock A l v j k p, T.h = h ∧ T.n = n ∧ T.θ = θ ∧ T.U = U ∧
      T.key = R ∧ T.row = L.val := by
  let cp := fun i => B.point A.U (L.val i)
  have first (i : M) (pi : lt (num 0) i) (hi : lt i (size n)) :
      FirstDiagonal r θ (L.val i) (cp i) :=
    B.first A.U (L.valid i) (H.2.2 _ pi hi) (B.spec A.U _)
  have seed : ∃ x, At r k (A.bar (num 0)) x ∧ Generator r l v j x θ U (L.val (num 1)) :=
    ⟨a,z,by rw [L.first]; exact init⟩
  have cap : cp (size n) = θ := by unfold cp; rw [H.2.1,B.cap A.U]
  have unit : Quiet r θ (L.val (size n)) := H.2.1.symm ▸ B.one_quiet A.U
  have act := L.action C B.toOnLevel init.trace compat H
  have prod (i b c : M) (q : Look (size n) i b c) (l : lt b (size n)) :
      ∀ y, r y θ → (At r (L.val i) (cp b) y ↔ r y (cp c)) := by
    have m : Mark r θ (D.op (L.val i) (L.val b)) (cp c) := by
      rw [L.table H.2.1 q]; exact B.spec A.U _
    exact B.image (L.valid _) (L.valid _) (first _ q.right.1 l) m
  exact ⟨⟨h,n,θ,U,R,L.val,cp,height,seed,L.points B K _,cap,unit,first,
    fun b _ a t _ _ _ => L.reset_point B a t b,fun i a f _ e q => act i a f e q,prod⟩,
    rfl,rfl,rfl,rfl,rfl,rfl⟩

end PowerSequence
end
end F1PA.Sets
