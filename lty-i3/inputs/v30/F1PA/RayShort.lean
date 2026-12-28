import F1PA.RayQualifiedSupply
/-! The short columns of Lemma 5.2, for any internally given
length n, are all described by one and the same row number. -/
namespace F1PA.Machine.Ray
open LTF.A.Model
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 6800
variable {M : Type} [Ops M] [IsPA M]
variable {a b i j k h m n t u v r z : M} {U W X Y : M → M}


theorem Edge.crop (p : Edge z (S h) U W) : Edge z h U W :=
  ⟨p.left.lower (le_of_lt (lt_succ_self _)),p.right.lower (le_of_lt (lt_succ_self _)),
    lt_of_le_of_lt (p.left.high (le_of_lt (lt_succ_self _))) p.gap,
    fun _ l => p.witness _ (lt_trans l (lt_succ_self _))⟩

def short (c : M → M) (z h a i x : M) := act z a (col c (S h) i x)

structure Short (c : M → M) (z h n : M) (U : M → M) (a : M) : Prop where
  row : Valid (size z) a
  initial : ∀ i, lt i n → Edge z h U (short c z h a i)
  between : ∀ i j, lt i j → lt j n → Edge z h (short c z h a i) (short c z h a j)
  final : ∀ i, lt i n → lt (short c z h a i h) (U (S h))

theorem before_front {H : sat (Internal.empty (M:=M)) Tot}
    (r : lt (add h (mul n (delta h h))) t)
    (l : lt i n) : lt (V H h i h) (critical H t) := by
  apply critical_lt
  rw [idx_last]
  exact lt_of_le_of_lt (add_le_add_left (mul_le_mul_right (succ_le_of_lt l) _) _) r

variable {H : sat (Internal.empty (M:=M)) Tot}
theorem short_chain (p : Edge z (S h) (critical H) U)
    (g : le (critical H t) (U (num 0)))
    (r : lt (add (S h) (mul n (delta (S h) (S h)))) t) :
    ∃ a, Short (critical H) z h n U a := by
  obtain ⟨a,v,_,f,k⟩ := p.witness h (lt_succ_self _)
  have b := fun i (l : lt i n) => lt_of_lt_of_le (before_front (H:=H) r l) g
  have c := fun i (l : lt i n) => lt_trans (b i l) (p.right.inRange (zero_le _))
  have d : ∀ i, lt i n → lt (short (critical H) z h a i h) (U (S h)) := by
    intro i l
    have u := (colV H (c i l)).high (le_of_lt (lt_succ_self _))
    have y := lt_of_le_of_lt u (lt_of_lt_of_le (b i l) (p.right.mono (zero_le h)
      (le_of_lt (lt_succ_self _))))
    have q := lt_of_le_of_lt k p.right.room
    exact lt_of_lt_of_le (strict v y (le_of_lt (p.right.inRange (le_of_lt (lt_succ_self _)))) q) k
  refine ⟨a,v,?_,?_,d⟩
  · intro i l
    exact (available H (c i l)).crop.carry v f (fun _ _ => rfl) (lt_trans (d i l) p.right.room)
  intro i j s l
  exact (any_edge H s (c j l)).crop.carry v (fun _ _ => rfl) (fun _ _ => rfl)
    (lt_trans (d j l) p.right.room)
end
end F1PA.Machine.Ray
