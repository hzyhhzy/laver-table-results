import F1PA.RayClip
/-! Stage digits in the notation of §5. At time b(k+1)+u with
0 ≤ u < δ, the greatest permitted digit is k. -/
namespace F1PA.Machine.Ray
open LTF.A.Model
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 6800
variable {M : Type} [Ops M] [IsPA M]
variable {a b i j k h m n t u v r z : M} {U V W X Y : M → M}

def AtDigit (h t k : M) :=
  ∃ u, lt u (delta h h) ∧ t = add (start h (delta h h) (S k)) u

theorem AtDigit.bump (s : AtDigit h t k) : AtDigit h (add t (delta h h)) (S k) := by
  obtain ⟨u,v,rfl⟩ := s
  refine ⟨u,v,?_⟩
  rw [start_next h _ (S k),add_assoc,add_assoc,add_comm u]

theorem AtDigit.early (s : AtDigit h t k) (l : le n k) :
    lt (add h (mul n (delta h h))) t := by
  obtain ⟨u,_,rfl⟩ := s
  apply lt_of_lt_of_le _ (le_add_right ..)
  exact lt_of_le_of_lt (add_le_add_left
    (mul_le_mul_right (le_trans l (le_of_lt (lt_succ_self _))) _) _)
    (add_lt_add_right (lt_succ_self _) _)

theorem AtDigit.enough (s : AtDigit h t k) : le (delta h h) t := by
  obtain ⟨u,_,rfl⟩ := s
  unfold start
  rw [succ_mul]
  exact le_trans (le_add_left ..) (le_trans (le_add_left ..) (le_add_right ..))

theorem AtDigit.unique (s : AtDigit h t k) (g : AtDigit h t n) : k = n := by
  have f : ∀ {i j}, AtDigit h t i → AtDigit h t j → ¬ lt i j := by
    rintro i j ⟨u,r,rfl⟩ ⟨w,_,e⟩ l
    have b := add_lt_add_left r (start h (delta h h) (S i))
    rw [← start_next,e] at b
    have m := succ_le_of_lt (succ_lt_succ l)
    exact not_lt_of_le (le_trans (add_le_add_left (mul_le_mul_right m _) _)
      (le_add_right ..)) b
  exact le_antisymm (le_of_not_lt (f g s)) (le_of_not_lt (f s g))

theorem AtDigit.existsShort {H : sat (Internal.empty (M:=M)) Tot} (s : AtDigit (S h) t k)
    (p : Edge z (S h) (critical H) U) (g : le (critical H t) (U (num 0))) (l : le n k) :
    ∃ a, Short (critical H) z h n U a := short_chain p g (s.early l)

theorem AtDigit.clearance {H : sat (Internal.empty (M:=M)) Tot} (s : AtDigit (S h) t k)
    (p : Edge z (S h) (critical H) U) (g : le (critical H t) (U (num 0)))
    (y : le (num 1) h) : lt (add (U (num 1)) (delta (S h) (S h))) z :=
  lt_of_le_of_lt (le_trans (add_le_add_left (le_trans s.enough
    (le_trans (critical_above H _) g)) _) (edge_margin p y)) p.right.room
end
end F1PA.Machine.Ray
