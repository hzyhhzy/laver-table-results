import F1PA.FromRows
/-! A cofinal chain of actual rank segments, indexed by the
natural numbers of the inner model. -/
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


theorem Maps.weaken (b : Maps r a N D) (s : Sub r D E) : Maps r a N E :=
  ⟨b.1,fun _ _ e => s _ (b.2 _ _ e)⟩

theorem Lang.unique (u : LTF.HUGE.Standard.PureZF r) (b : Lang r N L) (d : Lang r N D) : L = D :=
  ext u fun x => ⟨b.2 D d.1 x,d.2 L b.1 x⟩

def Part (r : X → X → Prop) (k i D : X) := ∃ b, At r k i b ∧ Level r b D

structure Chain (A : Presentation r w M) (l v k : X) where
  lim : Limit r l
  rank : Level r l v
  seq : Maps r k w l
  unbounded : ∀ a, r a l → ∃ i b, At r k (A.bar i) b ∧ r a b
  asc : ∀ i a b, At r k (A.bar i) a → At r k (A.bar (S i)) b → r a b
  part : M → X
  isPart : ∀ i, Part r k (A.bar i) (part i)

namespace Local
theorem part {s t : I → X} (k : X) (b : Var Γ s) (d : Var Γ t) :
    Local r Γ (fun e => Part r k (s e) (t e)) := by
  unfold Part
  apply ex
  exact (at_ (.const _) b.wk (Var.top _)).both (level (Var.top _) d.wk)
end Local

namespace Chain
variable (C : Chain A l v k)

theorem unique (i : M) (a : Part r k (A.bar i) D) : C.part i = D := by
  obtain ⟨x,d,u⟩ := C.isPart i
  obtain ⟨y,b,g⟩ := a
  have e := C.seq.1.unique b d
  subst y
  exact u.unique A.U (C.lim.1.2.1 _ (C.seq.2 _ _ d)) g

theorem inside (i : M) : r (C.part i) v := by
  obtain ⟨x,d,u⟩ := C.isPart i
  exact C.rank.member A.U C.lim.1 (C.seq.2 _ _ d) u

theorem sub (i : M) : Sub r (C.part i) v := by
  obtain ⟨x,d,u⟩ := C.isPart i
  exact C.rank.below A.U C.lim.1 (C.seq.2 _ _ d) u

theorem next (i : M) : Sub r (C.part i) (C.part (S i)) := by
  obtain ⟨x,d,u⟩ := C.isPart i
  obtain ⟨y,b,g⟩ := C.isPart (S i)
  exact g.below A.U (C.lim.1.lower (C.seq.2 _ _ b)) (C.asc _ _ _ d b) u

theorem cover (a : r x v) : ∃ i, r x (C.part i) := by
  obtain ⟨b,Y,j,q,c⟩ := C.rank.down A.U C.lim a
  obtain ⟨i,z,e,d⟩ := C.unbounded b j
  obtain ⟨V,g⟩ := C.rank.lower A.U C.lim.1 (C.seq.2 _ _ e)
  exact ⟨i,by rw [C.unique i ⟨_,e,g⟩]; exact g.below A.U (C.lim.1.lower (C.seq.2 _ _ e)) d q _ c⟩

variable [IsPA M]
theorem monotone (d : le i n) : Sub r (C.part i) (C.part n) := by
  let P := fun n => le i n → ∀ D, Part r k (A.bar n) D → Sub r (C.part i) D
  have p : Local r (Root A.bar) P := by
    unfold P
    apply Local.imp (Local.leM A (.const _) (Var.root _))
    apply Local.all
    exact (Local.part k (Var.root A.bar).wk (Var.top _)).imp (Local.sub (.const _) (Var.top _))
  suffices P n from this d _ (C.isPart _)
  apply A.induct p
  · intro h D e
    have a := LTF.A.Model.le_antisymm h (zero_le i)
    subst i
    rw [← C.unique _ e]
    exact fun _ k => k
  intro j ih l D e
  rw [← C.unique _ e]
  rcases l with q|rfl
  · exact fun x t => C.next _ _ (ih (lt_succ.mp q) _ (C.isPart _) _ t)
  exact fun _ t => t

end Chain

end
end F1PA.Sets

