import F1PA.RayAcross
/-! Coordinate the clock of available digits with the uniquely
determined counter history of the program. -/
namespace F1PA.Machine.Ray
open LTF.A.Model
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 6800
variable {M : Type} [Ops M] [IsPA M]
variable {a b i j k h m n t u v r z : M} {U V W X Y : M → M}
variable {x y d c e w : M}

theorem time_division (h d : M) :
    ∃ q r, lt r (delta h h) ∧ d = add (mul q (delta h h)) r := by
  obtain ⟨x,⟨u,v⟩,q,e⟩ := Residue.exists_of_pos (delta_pos h h) (zero_lt_succ d)
  obtain ⟨r,rfl⟩ := pos_is_succ u
  rw [mul_comm,add_succ] at e
  exact ⟨q,r,lt_of_lt_of_le (lt_succ_self _) v,succ_inj e⟩

theorem AtDigit.later (g : AtDigit h t k) (d : M) :
    ∃ n, le k n ∧ AtDigit h (add t d) n := by
  obtain ⟨u,_,rfl⟩ := g
  obtain ⟨q,r,p,e⟩ := time_division h (add u d)
  refine ⟨add k q,le_add_right _ _,r,p,?_⟩
  unfold start
  rw [add_assoc _ u d,e,← succ_add,add_mul]
  simp only [add_assoc]

theorem AtDigit.order (g : AtDigit h t k) (j : AtDigit h u n) (p : le t u) : le k n := by
  obtain ⟨d,rfl⟩ := add_repr p
  obtain ⟨m,s,q⟩ := g.later d
  rwa [q.unique j] at s

theorem AtDigit.existsLarge (g : AtDigit h t k) (n : M) :
    ∃ d, AtDigit h (add t d) (add k n) := by
  obtain ⟨u,v,rfl⟩ := g
  refine ⟨mul n (delta h h),u,v,?_⟩
  unfold start
  rw [← succ_add,add_mul,add_assoc _ u,add_comm u]
  simp only [add_assoc]

variable (H : sat (Internal.empty (M:=M)) Tot)
theorem left_bound (t b i : M) (p : lt i (cutoff H t b)) :
    Valuation (add t i) (limitAt H t b i) (S (limitAt H t b (S i))) := by
  have g := lt_of_le_of_lt (zero_le _) ((retained_iff H).mpr p)
  have v := value_spec H (add t i) (limitAt H t b i)
  rw [next_value H _ g] at v
  unfold limitAt
  rw [walk_succ]
  exact v

theorem AtDigit.keep (g : AtDigit (S h) (add t i) k)
    (p : Edge (limitAt H t b i) (S h) (critical H) U)
    (q : le (critical H (add t i)) (U (num 0))) (u : le (num 1) h) :
    Room (critical H) (add t i) (limitAt H t b i) h k U
      (fun j => limitAt H t b (add i j)) := by
  rw [show (fun j => limitAt H t b (add i j)) = limitAt H (add t i) (limitAt H t b i)
    from funext (limit_split H t b i)]
  exact successor H g p q u
end
end F1PA.Machine.Ray
