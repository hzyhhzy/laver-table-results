import YarnI3.BandMoves

/-! The upper bands and the new positions for previously unavailable indices. Every old position commutes with an arbitrary further arrow. -/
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

def sky (h t b : Nat) := t + b * step h

theorem sky_next (h t b) : sky h t (b+1) = sky h t b + step h := by
  unfold sky; rw [Nat.succ_mul,Nat.add_assoc]
theorem sky_mono (h t : Nat) {a b} (l : a ≤ b) : sky h t a ≤ sky h t b :=
  Nat.add_le_add_left (Nat.mul_le_mul_right _ l) t
theorem sky_up (h t b) : t ≤ sky h t b := Nat.le_add_right ..
theorem sky_pair (H : Periods) (h t b a) :
    relative H h t (2*b+a) = relative H h (sky h t b) a := by
  induction b generalizing a with
  | zero => simp [sky]
  | succ b ih =>
    rw [show 2*(b+1)+a = 2*b+(a+2) by omega,ih,sky_next,next_pair]

def date (h t q : Nat) :=
  if e : ∃ a, tag a (a+1) = q then index h e.choose else t

theorem date_at (h t a : Nat) : date h t (tag a (a+1)) = index h a := by
  have u : ∃ b, tag b (b+1) = tag a (a+1) := ⟨a,rfl⟩
  rw [date,dite_eq_left u,(tag_inj u.choose_spec).1]

theorem date_range (i : W.Ix) (l : q ≤ W.d i) :
    time W.h 0 ≤ date W.h (W.stage i).t q ∧ date W.h (W.stage i).t q ≤ (W.stage i).t := by
  by_cases e : ∃ a, tag a (a+1) = q
  · obtain ⟨a,rfl⟩ := e
    rw [date_at]
    exact ⟨mono W.h (Nat.zero_le a),Nat.le_trans
      (mono W.h (Nat.le_succ _)) (fits l)⟩
  rw [date,dite_eq_right e]
  exact ⟨W.starts i,Nat.le_refl _⟩

def upper (D : W.Route i j) (m : Nat) :=
  (band H W.h (sky W.h (W.stage j).t m)).map D.factor

def lower (D : W.Route i j) (n : Nat) :=
  (band H W.h (date W.h (W.stage j).t n)).map D.factor

theorem upper_carry (D : W.Route i j) (E : W.Route j k) (m : Nat) (l : 5 ≤ W.h) :
    (upper D m).map E = upper (D.thenDo E) m := by
  apply band_change D E l
  intro x _
  unfold sky
  rw [Nat.add_assoc,Nat.add_assoc,push_c H E.arrow.later]

theorem lower_carry (D : W.Route i j) (E : W.Route j k) (l : 5 ≤ W.h) (p : q ≤ W.d j) :
    (lower D q).map E = lower (D.thenDo E) q := by
  apply band_change D E l
  intro x h
  by_cases e : ∃ a, tag a (a+1) = q
  · obtain ⟨a,rfl⟩ := e
    rw [date_at,date_at]
    have m := fits p
    rw [next] at m
    exact push_fixed H (c_strict H (by omega))
  rw [date,date,dite_eq_right e,dite_eq_right e]
  exact push_c H E.arrow.later _

end ArrayRows

end
end YarnI3
