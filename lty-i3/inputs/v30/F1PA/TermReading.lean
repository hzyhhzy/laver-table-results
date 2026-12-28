import F1PA.Stacks
/-! Term values at all sufficiently large cutoffs. The same relation
is used on both sides of the substitution tape. -/
namespace F1PA.Reading.Matrix
open LTF.A.Model LTF.A.Model.Cutoff
open LTF.A.Model.Sequence (Prov tag)
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 6000
variable {M : Type} [Ops M]
variable {a b c d e f g h i j k l n m x y z q t u v w p r s B : M}

def Term (x a v : M) := Large (fun B => TB B x a v)
def Twin (x s y t : M) := ∃ v, Term x s v ∧ Term y t v

namespace Term
variable [IsPA M]

theorem unique (h : Term c a v) (g : TB B c a w) : v = w := by
  obtain ⟨l,p⟩ := h
  exact tb_unique_cross (p _ (lt_succ_self _)) g

theorem zero (a : M) : Term (node 1 (num 0) (num 0)) a (num 0) := by
  apply (Large.bound (node 1 (num 0) (num 0) : M)).map
  intro B d
  have z := lt_of_le_of_lt (zero_le _) d
  exact tb_step d z z z z z (.inl ⟨rfl,rfl⟩)

theorem var (g : Gets a i x) : Term (node 0 i (num 0)) a x := by
  apply ((Large.bound (node 0 i (num 0))).both (Large.bound x)).map
  rintro B ⟨d,b⟩
  have z := lt_of_le_of_lt (zero_le _) d
  exact tb_step d b (lt_trans (node_left ..) d) z z z (.inr (.inl ⟨rfl,g⟩))

theorem succ (h : Term x a v) : Term (node 2 x (num 0)) a (S v) := by
  apply ((h.both (Large.bound (node 2 x (num 0)))).both (Large.bound (S v))).map
  rintro B ⟨⟨u,k⟩,w⟩
  have z := lt_of_le_of_lt (zero_le _) k
  exact tb_step k w u.1 z u.2.1 z (.inr (.inr ⟨u,.inl ⟨rfl,rfl⟩⟩))

theorem bin {k : Nat} (h : Term x a v) (g : Term y a w)
    (e : (k = 3 ∧ z = add v w) ∨ (k = 4 ∧ z = mul v w) ∨ (k = 5 ∧ z = pow v w)) :
    Term (node k x y) a z := by
  apply (((h.both g).both (Large.bound (node k x y))).both (Large.bound z)).map
  rintro B ⟨⟨⟨u,t⟩,b⟩,d⟩
  refine tb_step b d u.1 t.1 u.2.1 t.2.1 (.inr (.inr ⟨u,.inr ⟨t,?_⟩⟩))
  rcases e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact .inl ⟨rfl,rfl⟩
  · exact .inr (.inl ⟨rfl,rfl⟩)
  exact .inr (.inr ⟨rfl,rfl⟩)

end Term

variable [IsPA M]
theorem Twin.next (h : Twin x s y t) :
    Twin (node 2 x (num 0)) s (node 2 y (num 0)) t := by
  obtain ⟨v,k,l⟩ := h
  exact ⟨_,k.succ,l.succ⟩

theorem Twin.combine (l : Twin x s z t) (r : Twin y s w t)
    (e : Sequence.Same p q x y z w 3 ∨ Sequence.Same p q x y z w 4 ∨
      Sequence.Same p q x y z w 5) : Twin p s q t := by
  obtain ⟨u,h,g⟩ := l
  obtain ⟨v,m,k⟩ := r
  rcases e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨add u v,h.bin m (.inl ⟨rfl,rfl⟩),g.bin k (.inl ⟨rfl,rfl⟩)⟩
  · exact ⟨mul u v,h.bin m (.inr (.inl ⟨rfl,rfl⟩)),g.bin k (.inr (.inl ⟨rfl,rfl⟩))⟩
  exact ⟨pow u v,h.bin m (.inr (.inr ⟨rfl,rfl⟩)),g.bin k (.inr (.inr ⟨rfl,rfl⟩))⟩

end
end F1PA.Reading.Matrix

