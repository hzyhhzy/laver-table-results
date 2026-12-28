import F1PA.Compression
/-! Total environments of representatives for the outer model. A code is
an internally finite binary relation. A lookup having no unique answer
reads the distinguished code 0. Updates erase the whole old fiber. -/
namespace F1PA.Reading
open LTF.A.Model
open LTF.A.Model.Sequence
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 5000
variable {M : Type} [Ops M]
variable {a b c d e f g h i j k l n m x y z q t u : M}

namespace Store

def one (a i x : M) := bit a (pair i x) ∧ ∀ y, bit a (pair i y) → y = x
def get (a i x : M) := one a i x ∨ (x = num 0 ∧ ¬∃ y, one a i y)

theorem one_def : Definable (fun s : M => ∃ a i x, s = pair a (pair i x) ∧ one a i x) := by
  unfold one bit
  definable

theorem unique (p : get a i x) (q : get a i y) : x = y := by
  rcases p with p|⟨rfl,k⟩ <;> rcases q with q|⟨rfl,t⟩
  · exact q.2 x p.1
  · exact (t ⟨_,p⟩).elim
  · exact (k ⟨_,q⟩).elim
  rfl

theorem total (a i : M) : ∃ x, get a i x := by
  by_cases h : ∃ x, one a i x
  · obtain ⟨x,r⟩ := h
    exact ⟨x,.inl r⟩
  exact ⟨_,.inr ⟨rfl,h⟩⟩

def read (a i : M) := Classical.choose (total a i)
theorem get_read (a i : M) : get a i (read a i) := Classical.choose_spec (total a i)
theorem lookup : get a i x ↔ read a i = x :=
  ⟨fun h => unique (get_read ..) h,fun e => e ▸ get_read a i⟩

def writes (a i x d : M) :=
  ∀ j y, bit d (pair j y) ↔ (j = i ∧ y = x) ∨ (¬ j = i ∧ bit a (pair j y))

variable [IsPA M]
theorem builds (a i x : M) : ∃ d, writes a i x d := by
  let P := fun t => t = pair i x ∨ (bit a t ∧ ¬ ∃ y, t = pair i y)
  have D : Definable P := by unfold P bit; definable
  obtain ⟨d,_,p⟩ := Packet.exact_code (n:=add a (S (pair i x))) D (by
    rintro t (rfl|⟨h,_⟩)
    · exact lt_of_lt_of_le (lt_succ_self _) (le_add_left ..)
    exact lt_of_lt_of_le (Packet.below h) (le_add_right ..))
  refine ⟨d,fun j y => (p _).trans ?_⟩
  constructor
  · rintro (e|⟨h,k⟩)
    · exact .inl (pair_inj e)
    exact .inr ⟨fun e => k ⟨y,by rw [e]⟩,h⟩
  rintro (⟨rfl,rfl⟩|⟨u,h⟩)
  · exact .inl rfl
  exact .inr ⟨h,fun ⟨_,e⟩ => u (pair_inj e).1⟩

def write (a i x : M) := Classical.choose (builds a i x)

theorem wrote (a i x : M) : writes a i x (write a i x) := Classical.choose_spec (builds a i x)

@[simp] theorem top (a i x : M) : read (write a i x) i = x := by
  apply lookup.mp
  left
  refine ⟨(wrote a i x i x).mpr (.inl ⟨rfl,rfl⟩),fun y b => ?_⟩
  exact ((wrote a i x i y).mp b).elim And.right (fun k => (k.1 rfl).elim)

theorem keep (a i x j : M) (h : j ≠ i) : read (write a i x) j = read a j := by
  apply lookup.mp
  have e (v : M) : bit (write a i x) (pair j v) ↔ bit a (pair j v) := by
    rw [wrote a i x j v]
    simp [h]
  simp only [get,one,e]
  exact get_read a j

theorem put_eq (a i x : M) : read (write a i x) = put (read a) i x := by
  funext j
  by_cases h : j = i
  · subst j; rw [top,here]
  rw [keep _ _ _ _ h,away _ _ h]

end Store

end
end F1PA.Reading

