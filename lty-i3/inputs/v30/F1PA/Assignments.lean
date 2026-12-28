import F1PA.TableTotal

/-! Finite assignments as graphs *in the model*. Here n is the
standard number of names of one fixed set formula. -/
namespace F1PA.Sets
open LTF.HUGE.Standard (PureZF)
open LTF.HUGE.Standard.Template
open LTF.B.Fm (setAt)
open LTF.A.Model (Ops IsPA num S le lt)
noncomputable section
set_option maxHeartbeats 900000
set_option maxRecDepth 4500
variable {X M : Type} [Ops M] {r : X → X → Prop} {w v l k p g f u x y z a b c e j : X}
variable {n i h : Nat} {s t : Nat → X}

theorem Level.transitive (L : Level r l v) (T : Trans r l) : Trans r v := by
  obtain ⟨d,F,_,_,fv,q⟩ := L
  intro a ha b hb
  obtain ⟨i,il,u,fu,au⟩ := (q _ _ fv a).mp ha
  obtain ⟨t,ti,z,fz,bz⟩ := (q _ _ fu b).mp (au b hb)
  exact (q _ _ fv b).mpr ⟨t,T i il t ti,z,fz,bz⟩

namespace Presentation
open LTF.A.Model (lt_num_iff num_inj num_lt)
variable (A : Presentation r w M)

def ixN (i : Nat) := A.bar (num i)
theorem ixNext (i : Nat) : Succ r (A.ixN i) (A.ixN (i+1)) := by
  unfold ixN
  rw [A.numeral]; exact A.next _
theorem ixNat (i : Nat) : NatSet r (A.ixN i) := (A.omega _).mp (A.mem _)

def Agrees (n : Nat) (f : X) (s : Nat → X) := ∀ i, i < n → At r f (A.ixN i) (s i)

theorem finite_graph (s : Nat → X) (n : Nat) :
    ∃ f, A.Agrees n f s ∧ ∀ p, r p f → ∃ i, i < n ∧ OP r p (A.ixN i) (s i) := by
  induction n with
  | zero =>
    obtain ⟨f,hf⟩ := empty A.U w
    exact ⟨f,fun i e => False.elim (Nat.not_lt_zero i e),fun p h => (hf p h).elim⟩
  | succ n ih =>
    obtain ⟨f,hf,q⟩ := ih
    obtain ⟨p,hp⟩ := ordered A.U (A.ixN n) (s n)
    obtain ⟨g,hg⟩ := insert A.U f p
    refine ⟨g,?_,?_⟩
    · intro i hi
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with l|rfl
      · obtain ⟨t,ht,op⟩ := hf i l
        exact ⟨t,(hg t).mpr (.inl ht),op⟩
      exact ⟨p,(hg p).mpr (.inr rfl),hp⟩
    · intro t ht
      rcases (hg _).mp ht with d|rfl
      · obtain ⟨i,hi,a⟩ := q t d
        exact ⟨i,Nat.lt_succ_of_lt hi,a⟩
      exact ⟨_,Nat.lt_succ_self _,hp⟩

variable [IsPA M]
theorem index_lt (d : i < n) : r (A.ixN i) (A.ixN n) :=
  (A.order _ _).mpr (num_lt.mpr d)
theorem ix_inj (d : A.ixN i = A.ixN h) : i = h := num_inj.mp (A.inj d)
theorem enum (d : r x (A.ixN n)) : ∃ i, i < n ∧ x = A.ixN i := by
  obtain ⟨y,rfl⟩ := A.full _ ((nice A.U A.omega (A.ixNat n)).2.1 x d)
  obtain ⟨i,hi,rfl⟩ := lt_num_iff.mp ((A.order _ _).mp d)
  exact ⟨i,hi,rfl⟩

theorem realize (d : ∀ i, i < n → r (s i) v) :
    ∃ f, Maps r f (A.ixN n) v ∧ A.Agrees n f s := by
  obtain ⟨f,hf,q⟩ := A.finite_graph s n
  refine ⟨f,⟨⟨?_,?_⟩,?_⟩,hf⟩
  · intro p hp
    obtain ⟨i,hi,op⟩ := q p hp
    exact ⟨_,A.index_lt hi,_,op⟩
  · intro y hy
    obtain ⟨i,hi,rfl⟩ := A.enum hy
    refine ⟨_,hf i hi,?_⟩
    rintro z ⟨p,hp,op⟩
    obtain ⟨j,hj,op'⟩ := q p hp
    obtain ⟨e₁,e₂⟩ := op'.inj op
    exact (A.ix_inj e₁) ▸ e₂
  · rintro y z ⟨p,hp,op⟩
    obtain ⟨i,hi,op'⟩ := q p hp
    exact (op'.inj op).2 ▸ d i hi

theorem vary (m : Maps r f (A.ixN n) v) (a : A.Agrees n f s)
    (_d : i < n) (hx : r x v) :
    ∃ g, Maps r g (A.ixN n) v ∧ Agree r (A.ixN i) f g ∧ A.Agrees n g (setAt s i x) := by
  have h (j : Nat) (e : j < n) : r (setAt s i x j) v := by
    by_cases ji : j = i
    · simpa [setAt,ji] using hx
    rw [setAt,ite_eq_right ji]
    exact m.2 _ _ (a j e)
  obtain ⟨g,mg,b⟩ := A.realize h
  refine ⟨g,mg,?_,b⟩
  rintro k y ⟨ne,t⟩
  obtain ⟨j,hj,rfl⟩ := A.enum (m.1.dom t)
  have dj : j ≠ i := fun q => ne (q ▸ rfl)
  have u := b j hj
  rw [setAt,ite_eq_right dj] at u
  exact (m.1.unique (a j hj) t) ▸ u

theorem update (a : A.Agrees n f s) (d : i < n) (m : Maps r g (A.ixN n) v)
    (q : Agree r (A.ixN i) f g) :
    ∃ x, r x v ∧ A.Agrees n g (setAt s i x) := by
  obtain ⟨x,hx⟩ := m.1.get (A.index_lt d)
  refine ⟨x,m.2 _ _ hx,?_⟩
  intro j hj
  by_cases e : j = i
  · subst j; simpa [setAt] using hx
  rw [setAt,ite_eq_right e]
  exact q _ _ ⟨fun l => e (A.ix_inj l).symm,a j hj⟩

end Presentation
end
end F1PA.Sets
