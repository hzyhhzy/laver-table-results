import F1PA.FromLayers
/-! Only λ ⊆ λ₀ is needed on the direct Seg route. The argument
also covers equality, so no regularity theorem for λ₀ is required. -/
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


structure Supremum (A : Presentation r w M) (k b l : X) : Prop where
  limit : Limit r l
  below : Sub r l b
  sequence : Maps r k w l
  cofinal : ∀ x, r x l → ∃ i y, At r k (A.bar i) y ∧ r x y

variable (A₀ : Presentation r w M)

theorem critical_sup (ord : Ordinal r b) (q : Maps r k w b)
    (h : ∀ i x y, At r k (A₀.bar i) x → At r k (A₀.bar (S i)) y → r x y) :
    ∃ l, Supremum A₀ k b l := by
  let P := fun x => ∃ i y, At r k (A₀.bar i) y ∧ r x y
  have d : Local r (Root id) P := by
    unfold P
    apply Local.existsM A₀
    apply Local.ex
    exact (Local.at_ (.const _) (Var.top A₀.bar).wk (Var.top _)).both
      (Local.mem (Var.root id).wk.wk (Var.top _))
  obtain ⟨l,e⟩ := d.set A₀.U b
  have low : Sub r l b := fun _ s => ((e _).mp s).1
  have exact' : ∀ x, r x l ↔ P x := by
    intro x
    refine ⟨fun s => ((e _).mp s).2,fun s => (e _).mpr ⟨?_,s⟩⟩
    obtain ⟨_,_,j,t⟩ := s
    exact ord.1 _ (q.2 _ _ j) _ t
  have m : Maps r k w l := by
    refine ⟨q.1,?_⟩
    intro z x f
    obtain ⟨i,rfl⟩ := A₀.full _ (q.1.dom f)
    obtain ⟨y,v⟩ := q.1.get (A₀.mem (S i))
    exact (exact' _).mpr ⟨_,_,v,h _ _ _ f v⟩
  refine ⟨l,⟨⟨?_,fun x p => ord.2.1 _ (low _ p),fun x p y t =>
    ord.2.2 _ (low _ p) _ (low _ t)⟩,?_,?_⟩,low,m,fun _ j => (exact' _).mp j⟩
  · intro x u y v
    obtain ⟨i,z,s,a⟩ := (exact' _).mp u
    exact (exact' _).mpr ⟨_,_,s,ord.2.1 _ (q.2 _ _ s) _ a _ v⟩
  · obtain ⟨x,s⟩ := q.1.get (A₀.mem (num 0))
    exact fun a => a x (m.2 _ _ s)
  intro x u
  obtain ⟨i,z,s,a⟩ := (exact' _).mp u
  exact ⟨_,m.2 _ _ s,a⟩

theorem Supremum.above_omega (H : Supremum A k b l) (ord : Ordinal r b) (big : r w b)
    (mov : ∀ x, At r k (A.bar (num 0)) x → ¬r x w) : r w l := by
  obtain ⟨x,s⟩ := H.sequence.1.get (A.mem (num 0))
  have a := H.sequence.2 _ _ s
  rcases ord.2.2 w big x (H.below _ a) with h|e|p
  · exact H.limit.1.1 _ a _ h
  · exact e.symm ▸ a
  exact (mov _ s p).elim


end
end F1PA.Sets

