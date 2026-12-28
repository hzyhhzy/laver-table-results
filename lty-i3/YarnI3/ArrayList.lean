import YarnI3.ArrayRows

/-! An index is interpreted at the target, including indices not yet present at the source. The previously available readings are preserved. -/
namespace YarnI3
open YarnI3.Dyadic F1PA.Machine Scene LTF.HUGE.Finite
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 9000
variable {H : Periods} {P Q S T : Domain H} {W : Scene H} {i j k : W.Ix}
  {n m a q : Nat} {C : Nat → Nat → Nat} {D : W.Route i j} {E : W.Route j k}

open Scene.Route
namespace ArrayRows
open scoped Classical

def entry (i : W.Ix) (q : Nat) : W.Local i :=
  if h : ∃ z : Nat × Nat, z.1 < z.2 ∧ tag z.1 z.2 = q then
    part i h.choose.1 h.choose.2 else top i

theorem entry_at (i : W.Ix) {a b : Nat} (p : a < b) : entry i (tag a b) = part i a b := by
  have h : ∃ z : Nat × Nat, z.1 < z.2 ∧ tag z.1 z.2 = tag a b := ⟨(a,b),p,rfl⟩
  rw [entry,dite_eq_left h]
  obtain ⟨e,g⟩ := tag_inj h.choose_spec.2
  rw [e,g]

theorem entry_zero (i : W.Ix) : entry i 0 = top i := by
  unfold entry
  apply dite_eq_right
  rintro ⟨⟨a,b⟩,_,e⟩
  exact Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le _) (tag_big a b)) e

theorem cases_entry (i : W.Ix) (q : Nat) (P : W.Local i → Prop) (t : P (top i))
    (g : ∀ a b, a < b → tag a b = q → P (part i a b)) : P (entry i q) := by
  unfold entry
  split
  next h => exact g _ _ h.choose_spec.1 h.choose_spec.2
  exact t

theorem next_entry (D : W.Route i j) (h : q ≤ W.d i) :
    D.raise (entry i q) = D.factor.raise (entry j q) := by
  by_cases u : ∃ z : Nat × Nat, z.1 < z.2 ∧ tag z.1 z.2 = q
  · obtain ⟨⟨a,b⟩,l,rfl⟩ := u
    change a < b at l
    rw [entry_at i l,entry_at j l]
    exact part_flow D (fits h)
  rw [entry,entry,dite_eq_right u,dite_eq_right u]
  exact D.ahead_flow _

def book (i : W.Ix) : Roster i :=
  ⟨fun {j} D q => D.factor.raise (entry j q)⟩

theorem book_at (i : W.Ix) (q : Nat) : (book i).now q = entry i q := by
  change (refl i).factor.raise _ = _
  rw [factor_id,raise_id]

theorem book_keep (D : W.Route i j) (E : W.Route j k) (h : q ≤ W.d j) :
    E.raise ((book i).row D q) = (book i).row (D.thenDo E) q :=
  D.carry_factor E (next_entry E h)

theorem high (i : W.Ix) (h : q ≤ W.d i) {b : Nat} (p : (W.stage i).t ≤ b)
    (k : c H (b+step W.h) < W.cap i) :
    (entry i q).go (c H b) = c H (b+step W.h) := by
  apply cases_entry i q (fun L => L.go (c H b) = c H (b+step W.h))
  · exact window_shift i p _ k
  rintro a m l rfl
  exact past_shift i (mono W.h (Nat.le_of_lt l)) (fits h) p k

end ArrayRows

end
end YarnI3
