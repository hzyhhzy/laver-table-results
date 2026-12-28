import F1PA.NamedQuotient
/-! Parallel evaluation environments for substitution. Slot i below h
is at list position h-1-i. Only the first list keeps the input tail. -/
namespace F1PA.Reading.Matrix
open LTF.A.Model LTF.A.Model.Cutoff
open LTF.A.Model.Sequence (Prov tag)
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 6000
variable {M : Type} [Ops M]
variable {a b c d e f g h i j k l n m x y z q t u v w p r s B : M}

def Frames (a h s t : M) :=
  Drops s h a ∧ Drops t h (num 0) ∧
  (∀ i, lt i h → ∃ x, Gets s i x ∧ Gets t i x) ∧
  (∀ i x u, Drops a i (pair x u) → Gets s (add h i) x)

def Reads (V : M → M → Prop) (h s : M) :=
  ∀ i j, h = add i (S j) → ∃ x, V i x ∧ Gets s j x

variable [IsPA M]
theorem Frames.empty (a : M) : Frames a (num 0) a (num 0) := by
  refine ⟨drops_start _,drops_start _,fun i e => (not_lt_zero _ e).elim,?_⟩
  intro i x u k
  rw [zero_add]
  exact ⟨u,lt_of_lt_of_le (snd_lt_pair ..) (lt_succ.mp k.2.1),k⟩

theorem Frames.push (h' : Frames a h s t) (x : M) :
    Frames a (S h) (pair x s) (pair x t) := by
  refine ⟨drops_next _ h'.1,drops_next _ h'.2.1,?_,?_⟩
  · intro i u
    rcases zero_or_succ i with rfl|⟨i,rfl⟩
    · exact ⟨x,gets_first ..,gets_first ..⟩
    obtain ⟨v,l,k⟩ := h'.2.2.1 i (lt_of_le_of_lt (le_refl _) (by
      have k := lt_succ.mp u
      exact lt_of_lt_of_le (lt_succ_self _) k))
    exact ⟨_,gets_next _ l,gets_next _ k⟩
  intro i y u v
  rw [succ_add]
  exact gets_next _ (h'.2.2.2 i y u v)

theorem Reads.push {V : M → M → Prop} (d : Reads V n s) (k : V n x) :
    Reads V (S n) (pair x s) := by
  intro i j e
  rw [add_succ] at e
  have l := succ_inj e
  rcases zero_or_succ j with rfl|⟨j,rfl⟩
  · rw [add_zero] at l
    exact ⟨_,l ▸ k,gets_first ..⟩
  obtain ⟨v,t,u⟩ := d i j l
  exact ⟨_,t,gets_next _ u⟩

theorem fill (a n : M) {V : M → M → Prop} (D : Definable₂ V)
    (h : ∀ i, lt i n → ∃ x, V i x) :
    ∃ s t, Frames a n s t ∧ Reads V n t := by
  let P := fun n => (∀ i, lt i n → ∃ x, V i x) → ∃ s t, Frames a n s t ∧ Reads V n t
  have d : Definable P := by
    unfold P Frames Reads Gets Drops DropClosed mark bit
    definable
  suffices P n from this h
  apply induction_on n d
  · refine fun _ => ⟨a,_,Frames.empty _,?_⟩
    intro i j e
    exact (not_lt_zero i (lt_iff_add.mpr ⟨j,e⟩)).elim
  intro i ih t
  obtain ⟨s,u,f,k⟩ := ih (fun _ g => t _ (lt_trans g (lt_succ_self _)))
  obtain ⟨x,a⟩ := t _ (lt_succ_self _)
  exact ⟨_,_,f.push x,k.push a⟩

end
end F1PA.Reading.Matrix

