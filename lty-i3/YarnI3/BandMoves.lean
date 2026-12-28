import YarnI3.Bands

/-! Pointwise computation of the action on an entire band. A low band is unchanged under a later pure step once its index is available. -/
namespace YarnI3
open YarnI3.Dyadic F1PA.Machine Scene LTF.HUGE.Finite
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 9000
variable {H : Periods} {P Q S T : Domain H} {W : Scene H} {i j k : W.Ix}
  {n m a q : Nat} {C : Nat → Nat → Nat} {D : W.Route i j} {E : W.Route j k}

open Scene.Route
namespace ArrayRows
variable {s t b : Nat} {L : W.Local i}

theorem moves (h : 5 ≤ W.h) (f : ∀ r, r < step W.h →
    L.go (c H (s+r)) = c H (t+r)) :
    (band H W.h s).map L = band H W.h t := by
  unfold band Cell.next
  simp only [Cell.map,origin]
  have g := f 0 (Nat.add_pos_left (stride_pos _) _)
  rw [Nat.add_zero,Nat.add_zero] at g
  rw [g]
  exact congrArg (Cell.upper _) (funext fun x => f _
    (limit W.h 1 (min x 5) (by decide) (Nat.le_trans (Nat.min_le_right _ _) h)))

theorem above_band (i : W.Ix) (d : q ≤ W.d i) (l : 5 ≤ W.h)
    (e : (W.stage i).t ≤ s) (p : s+step W.h+step W.h ≤ t) (g : c H t ≤ W.cap i) :
    (band H W.h s).map (entry i q) = band H W.h (s+step W.h) := by
  apply moves l
  intro x h
  rw [show s+step W.h+x = s+x+step W.h by omega]
  exact high i d (by omega) (Nat.lt_of_lt_of_le (c_strict H (by omega)) g)

theorem before_band {a v b : Nat} (i : W.Ix) (l : 5 ≤ W.h) (e : a ≤ v)
    (p : v+1 < b) (g : c H (index W.h b) ≤ W.cap i) :
    (band H W.h (index W.h v)).map (part i a b) = band H W.h (index W.h (v+1)) := by
  apply moves l
  intro x h
  have t := mono W.h p
  rw [next,next] at t
  rw [next,show index W.h v+step W.h+x = index W.h v+x+step W.h by omega]
  exact past_before i (Nat.le_trans (mono W.h e) (Nat.le_add_right ..)) (by omega) g

theorem boundary_band {a v : Nat} (i : W.Ix) (l : 5 ≤ W.h) (e : a ≤ v)
    (p : index W.h (v+1) ≤ (W.stage i).t) (g : c H ((W.stage i).t+step W.h) ≤ W.cap i) :
    (band H W.h (index W.h v)).map (part i a (v+1)) = band H W.h (W.stage i).t := by
  apply moves l
  intro x h
  apply past_exit i (Nat.le_trans (mono W.h e) (Nat.le_add_right ..)) _ p _
    (Nat.lt_of_lt_of_le (c_strict H (Nat.add_lt_add_left h _)) g)
  · rw [next]; omega
  rw [next]; omega

theorem next_factor (D : W.Route i j) (E : W.Route j k) (x : Nat) :
    E.go (D.factor.go x) = (D.thenDo E).factor.go ((yarn H).push (W.stage j).t (W.stage k).t x) := by
  rw [← Route.chain,(D.factor.thenDo E).as_window]
  rfl

theorem band_change (D : W.Route i j) (E : W.Route j k) (l : 5 ≤ W.h)
    (f : ∀ x, x < step W.h →
      (yarn H).push (W.stage j).t (W.stage k).t (c H (s+x)) = c H (t+x)) :
    ((band H W.h s).map D.factor).map E = (band H W.h t).map (D.thenDo E).factor := by
  unfold band Cell.next
  simp only [Cell.map,origin]
  have e (x) (h : x < step W.h) : E.go (D.factor.go (c H (s+x))) =
      (D.thenDo E).factor.go (c H (t+x)) := by rw [next_factor,f x h]
  have z := e 0 (Nat.add_pos_left (stride_pos _) _)
  rw [Nat.add_zero,Nat.add_zero] at z
  rw [z]
  exact congrArg (Cell.upper _) (funext fun x => e _
    (limit W.h 1 (min x 5) (by decide) (Nat.le_trans (Nat.min_le_right _ _) l)))

end ArrayRows

end
end YarnI3
