import F1PA.ChainCoherence
/-! Tarski's chain argument for all internal formula codes. A new
quantified assignment is moved to one common higher member, while
the old assignment and its truth value are kept. -/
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

namespace Chain
variable (C : Chain A l v k) [IsPA M]


def Reflects (N L T p : X) :=
  ∀ i D, Part r k (A.bar i) D → ∀ a, Maps r a N D → ∀ B, Table r N D L B →
    (At r B p a ↔ At r T p a)

omit [IsPA M] in
theorem reflects_def (A : Presentation r w M) (k N L T : X) :
    Local r (Root id) (Reflects (A:=A) (k:=k) N L T) := by
  unfold Reflects
  apply Local.forallM A
  apply Local.all
  apply Local.imp (Local.part k (Var.top A.bar).wk (Var.top _))
  apply Local.all
  apply Local.imp (Local.maps (Var.top _) (.const _) (Var.use (More.prev More.this)))
  apply Local.all
  apply Local.imp (Local.table N L (Var.use (More.prev (More.prev More.this))) (Var.top _))
  exact (Local.at_ (Var.top _) (Var.root id).wk.wk.wk.wk (Var.use (More.prev More.this))).iff
    (Local.at_ (.const _) (Var.root id).wk.wk.wk.wk (Var.use (More.prev More.this)))

variable {C} (Tg : C.Adjacent)
include Tg

theorem union_all (d : NatSet r N) (h : Lang r N L) (z : Table r N v L T)
    (u : r j N) (b : r x L) (q : Node4 r p j x) (ih : Reflects (A:=A) (k:=k) N L T x) :
    Reflects (A:=A) (k:=k) N L T p := by
  intro i D t a m B e
  have l := C.unique i t
  subst D
  rw [(e.2 a m).2.2.2.2 _ _ _ ⟨u,b,q⟩,(z.2 a (m.weaken (C.sub i))).2.2.2.2 _ _ _ ⟨u,b,q⟩]
  constructor
  · intro f y g
    obtain ⟨n,y'⟩ := C.contains d g.1
    have α := le_add_right i n
    have β := le_add_left i n
    have μ := m.weaken (C.monotone α)
    have ν := y'.weaken (C.monotone β)
    obtain ⟨F,k⟩ := C.table (add i n) d h
    have p' := (compare Tg d h α a m B F e k p (h.1.2.2.2 _ _ _ ⟨u,b,q⟩)).mp
      (((e.2 a m).2.2.2.2 _ _ _ ⟨u,b,q⟩).mpr f)
    have k' := ((k.2 a μ).2.2.2.2 _ _ _ ⟨u,b,q⟩).mp p' y ⟨ν,g.2⟩
    exact (ih _ _ (C.isPart _) y ν F k).mp k'
  intro f y g
  exact (ih _ _ t y g.1 B e).mpr (f y ⟨g.1.weaken (C.sub i),g.2⟩)

theorem union_truth (d : NatSet r N) (h : Lang r N L) (z : Table r N v L T) :
    ∀ p, r p L → Reflects (A:=A) (k:=k) N L T p := by
  apply h.induction A.U (reflects_def ..)
  · intro x y p u t q i D b a m B e
    have m' : Maps r a N v := m.weaken (by rw [← C.unique i b]; exact C.sub i)
    rcases q with q|q
    · exact ((e.2 a m).1 _ _ _ ⟨u,t,q⟩).trans ((z.2 a m').1 _ _ _ ⟨u,t,q⟩).symm
    exact ((e.2 a m).2.1 _ _ _ ⟨u,t,q⟩).trans ((z.2 a m').2.1 _ _ _ ⟨u,t,q⟩).symm
  · intro x p u f q i D b a m B e
    have m' : Maps r a N v := m.weaken (by rw [← C.unique i b]; exact C.sub i)
    rw [(e.2 a m).2.2.1 _ _ ⟨u,q⟩,(z.2 a m').2.2.1 _ _ ⟨u,q⟩,f i D b a m B e]
  · intro x y p u f t g q i D b a m B e
    have m' : Maps r a N v := m.weaken (by rw [← C.unique i b]; exact C.sub i)
    rw [(e.2 a m).2.2.2.1 _ _ _ ⟨u,t,q⟩,(z.2 a m').2.2.2.1 _ _ _ ⟨u,t,q⟩,
      f i D b a m B e,g i D b a m B e]
  exact fun _ _ _ u t f q => union_all Tg d h z u t q f

end Chain

end
end F1PA.Sets

