import F1PA.AlgebraIteration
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


structure PowerSequence (A : Presentation r w M) (D : Algebra r) (g : X) where
  seed : r g D.carrier
  val : M → X
  valid : ∀ i, r (val i) D.carrier
  cert : ∀ i, D.Run g (A.bar i) (val i)

namespace PowerSequence
variable (L : PowerSequence A D g)

def build (A : Presentation r w M) (D : Algebra r) (h : r g D.carrier) : PowerSequence A D g where
  seed := h
  val n := Classical.choose (D.run_total A h n)
  valid n := (Classical.choose_spec (D.run_total A h n)).1
  cert n := (Classical.choose_spec (D.run_total A h n)).2

theorem exact_ (i : M) (x : X) : D.Run g (A.bar i) x ↔ L.val i = x :=
  ⟨fun h => D.run_unique A L.seed (L.cert _) h,fun e => e ▸ L.cert _⟩

theorem value {a : I → M} {b : I → X} (u : Var Γ (fun t => A.bar (a t)))
    (v : Var Γ b) : Local r Γ (fun t => L.val (a t) = b t) :=
  (D.run_def (Var.const g) u v).change (fun _ => L.exact_ _ _)

theorem zero : L.val (num 0) = D.one :=
  (L.exact_ _ _).mp (RecGraph.start A.U A.zero rfl)

theorem step (i : M) : L.val (S i) = D.op (L.val i) g :=
  (L.exact_ _ _).mp (RecGraph.next A.U (L.cert _) (A.next i)
    ((D.read (L.valid _) L.seed _).mpr rfl))

theorem first : L.val (num 1) = g := by
  rw [A.numeral 0,L.step,L.zero,D.unit L.seed]

theorem product_def {a b c : I → M} (x : Var Γ (fun t => A.bar (a t)))
    (y : Var Γ (fun t => A.bar (b t))) (z : Var Γ (fun t => A.bar (c t))) :
    Local r Γ (fun t => D.op (L.val (a t)) (L.val (b t)) = L.val (c t)) := by
  let P := fun t => ∃ u v w, L.val (a t) = u ∧ L.val (b t) = v ∧ L.val (c t) = w ∧
    ProductAt r D.code u v w
  have u : Local r Γ P := by
    unfold P
    apply Local.ex; apply Local.ex; apply Local.ex
    apply Local.both (L.value x.wk.wk.wk (Var.use (More.prev (More.prev More.this))))
    apply Local.both (L.value y.wk.wk.wk (Var.use (More.prev More.this)))
    apply Local.both (L.value z.wk.wk.wk (Var.top _))
    exact Local.prodAt (.const _) (Var.use (More.prev (More.prev More.this)))
      (Var.use (More.prev More.this)) (Var.top _)
  apply u.change
  intro t
  unfold P
  constructor
  · rintro ⟨u,v,w,rfl,rfl,rfl,h⟩; exact (D.read (L.valid _) (L.valid _) _).mp h
  · exact fun h => ⟨_,_,_,rfl,rfl,rfl,(D.read (L.valid _) (L.valid _) _).mpr h⟩
  
theorem equal_def {a b : I → M} (x : Var Γ (fun t => A.bar (a t)))
    (y : Var Γ (fun t => A.bar (b t))) :
    Local r Γ (fun t => L.val (a t) = L.val (b t)) := by
  have u : Local r Γ (fun t => ∃ z, L.val (a t) = z ∧ L.val (b t) = z) := by
    apply Local.ex
    exact (L.value x.wk (Var.top _)).both (L.value y.wk (Var.top _))
  exact u.change (fun _ => by simp [eq_comm])

def First (m : M) := lt (num 0) m ∧ L.val m = D.one ∧
  ∀ i, lt (num 0) i → lt i m → L.val i ≠ D.one

theorem least {m : M} (h : lt (num 0) m) (q : L.val m = D.one) : ∃ n, L.First n := by
  have d : Local r (Root A.bar) (fun t => lt (num 0) t ∧ L.val t = D.one) :=
    (Local.lt A (Var.const _) (Var.root _)).both (L.value (Var.root _) (.const _))
  obtain ⟨n,⟨p,r⟩,v⟩ := A.first d ⟨h,q⟩
  exact ⟨n,p,r,fun i u l e => v _ l ⟨u,e⟩⟩

variable [IsPA M]

theorem restart (h : L.val m = D.one) (a : M) : L.val (add m a) = L.val a := by
  let P := fun i => ∀ t, add m i = t → L.val t = L.val i
  have d : Local r (Root A.bar) P := by
    unfold P
    apply Local.forallM A
    exact (Local.sumM A (Var.const _) (Var.root _).wk (Var.top _)).imp
      (L.equal_def (Var.top _) (Var.root _).wk)
  suffices P a from this _ rfl
  apply A.induct d
  · rintro t rfl; rw [add_zero,h,L.zero]
  · rintro i ih t rfl
    rw [add_succ,L.step,L.step,ih _ rfl]

theorem First.reflect (H : L.First m) {a b : M} (v : Valid m a) (u : Valid m b)
    (t : L.val a = L.val b) : a = b := by
  have aux {a b : M} (v : Valid m a) (u : Valid m b) (t : L.val a = L.val b)
      (ab : lt a b) : False := by
    obtain ⟨e,h⟩ := Machine.add_repr u.2
    let P := fun i => ∀ s t, add a i = s → add b i = t → L.val s = L.val t
    have dp : Local r (Root A.bar) P := by
      unfold P
      apply Local.forallM A; apply Local.forallM A
      apply Local.imp (Local.sumM A (Var.const _) (Var.root _).wk.wk (Var.use (More.prev More.this)))
      apply Local.imp (Local.sumM A (Var.const _) (Var.root _).wk.wk (Var.top _))
      exact L.equal_def (Var.use (More.prev More.this)) (Var.top _)
    have f : P e := by
      apply A.induct dp
      · rintro s t rfl rfl; rw [add_zero,add_zero]; assumption
      · rintro n ih s t rfl rfl
        rw [add_succ,add_succ,L.step,L.step,ih _ _ rfl rfl]
    have x := f _ _ rfl h
    have y := LTF.A.Model.add_lt_add_right ab e
    rw [h] at y
    exact H.2.2 _ (lt_of_lt_of_le v.1 (le_add_right _ _)) y (x.trans H.2.1)
  rcases lt_trichotomy a b with k|k|k
  · exact (aux v u t k).elim
  · exact k
  exact (aux u v t.symm k).elim

end PowerSequence
end
end F1PA.Sets

