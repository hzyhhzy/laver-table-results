import F1PA.FromRecords
import LTF.A.Comprehension
/-! Internally finite sets of tests and uniformization of bounded alternatives.
Both the bound on the alternatives and the height threshold are model numbers. -/
namespace F1PA.Reading
open LTF.A.Model
open LTF.A.Model.Sequence
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 5000
variable {M : Type} [Ops M]
variable {a b c d e f g h i j k l n m x y z q t u : M}

namespace Packet

def Sub (c d : M) := ∀ a, bit c a → bit d a

theorem bit_def : Definable₂ (bit (M := M)) := dp_bit (dt_var 0) (dt_var 1)

theorem sub_def : Definable₂ (Sub (M := M)) := by
  have ht := bit_def (M:=M)
  unfold Sub
  definable

variable [IsPA M]

theorem power_le (h : bit c a) : le (pow (num 2) a) c := by
  obtain ⟨q,_,r,_,rfl⟩ := h
  exact le_trans (le_mul_of_pos_right _ (lt_of_le_of_lt (zero_le _) (lt_add_of_pos_right _ zero_lt_one)))
    (le_add_right ..)

theorem below (h : bit c a) : lt a c := lt_of_lt_of_le (lt_two_pow_self _) (power_le h)

theorem exact_code {P : M → Prop} (d : Definable P) (b : ∀ i, P i → lt i n) :
    ∃ c, lt c (pow (num 2) n) ∧ ∀ i, bit c i ↔ P i := by
  obtain ⟨c,k,f⟩ := comprehension d n
  refine ⟨_,k,fun i => ?_⟩
  by_cases e : lt i n
  · exact f _ e
  refine ⟨fun h => ?_,fun h => (e (b _ h)).elim⟩
  exact (not_lt_of_le (le_trans (pow_le_pow_two (le_of_not_lt e)) (power_le h)) k).elim

theorem union (c d : M) : ∃ e, ∀ a, bit e a ↔ bit c a ∨ bit d a := by
  have ht := bit_def (M:=M)
  have h : Definable (fun a => bit c a ∨ bit d a) := by definable
  obtain ⟨x,_,u⟩ := exact_code (n:=add c d) h (by
    rintro i (p|p)
    · exact lt_of_lt_of_le (below p) (le_add_right ..)
    exact lt_of_lt_of_le (below p) (le_add_left ..))
  exact ⟨x,u⟩

theorem singleton (x : M) : ∃ c, ∀ i, bit c i ↔ i = x := by
  obtain ⟨y,_,u⟩ := exact_code (P:=fun i => i = x) (n:=S x)
    (by definable) (by rintro _ rfl; exact lt_succ_self _)
  exact ⟨y,u⟩

/-- A bounded disjunction of downward closed, definable subsets of M can
cover M only if one alternative covers M. -/
theorem uniform {P : M → M → Prop} (D : Definable₂ P)
    (mono : ∀ i l j, lt j l → P i l → P i j)
    (cover : ∀ j, ∃ i, lt i n ∧ P i j) :
    ∃ i, lt i n ∧ ∀ j, P i j := by
  apply Classical.byContradiction
  intro no
  let Q := fun i j => lt i n → ¬P i j
  have d : Definable₂ Q := by unfold Q; definable
  have large : ∀ i, Cutoff.Large (Q i) := by
    intro i
    by_cases v : lt i n
    · obtain ⟨j,k⟩ := Classical.not_forall.mp (fun h => no ⟨i,v,h⟩)
      exact ⟨j,fun l r _ h => k (mono _ _ _ r h)⟩
    exact ⟨num 0,fun _ _ h => (v h).elim⟩
  obtain ⟨l,h⟩ := Cutoff.collect n _ d large
  obtain ⟨i,s,t⟩ := cover (S l)
  exact h _ (lt_succ_self _) _ s s t

end Packet

end
end F1PA.Reading

