import YarnI3.Windows

/-! Transporting old indices through a change of table height. Application commutes with a full prefix of a block even when the new table is larger. -/
namespace YarnI3
open YarnI3.Dyadic F1PA.Machine Scene LTF.HUGE.Finite
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 9000
variable {H : Periods} {P Q S T : Domain H} {W : Scene H} {i j k : W.Ix}
  {n m a q : Nat} {C : Nat → Nat → Nat} {D : W.Route i j} {E : W.Route j k}

open F1PA.Machine.Ray
namespace Scene.Route
variable (D : W.Route i j) (E : W.Route j k)

theorem raise_window (a d : Nat) :
    D.raise (window i a d) = D.factor.raise (D.track.raise (window j a d)) := by
  apply ext
  rw [raised_row,raised_row]
  let z := W.cap i + W.cap j
  have u := res_block (pa_le.mpr (show W.cap i ≤ z by unfold z; omega)) a d
  have v := res_block (pa_le.mpr (show W.cap j ≤ z by unfold z; omega)) a d
  exact (D.arrow.change_rep W.total (vb _ a d) u v).trans
    (comp_act (last _) D.arrow.raw.vl D.arrow.raw.vp (vb _ a d))

theorem carry_factor {L : W.Local j} {M : W.Local k}
    (h : E.raise L = E.factor.raise M) :
    E.raise (D.factor.raise L) = (D.thenDo E).factor.raise M := by
  rw [E.distribute,h,E.raise_factor D.factor,← E.factor.distribute,factor_comp,raise_chain]

def past (i : W.Ix) (s a d : Nat) :=
  (window i s ((W.stage i).t-s)).raise (window i a d)

theorem past_flow {s : Nat} (h : s ≤ (W.stage i).t) (a d : Nat) :
    D.raise (past i s a d) = D.factor.raise (past j s a d) := by
  have t := D.arrow.later
  unfold past
  rw [D.distribute,D.raise_window,D.raise_window,← D.factor.distribute,← D.track.distribute,
    ← raise_chain _ D.track]
  have e : (window j s ((W.stage i).t-s)).thenDo D.track = window j s ((W.stage j).t-s) := by
    have m := window_comp j s ((W.stage i).t-s) ((W.stage j).t-(W.stage i).t)
    rw [Nat.add_sub_of_le h,show (W.stage i).t-s+((W.stage j).t-(W.stage i).t) =
      (W.stage j).t-s by omega] at m
    exact m
  rw [e]

theorem ahead_flow (d : Nat) :
    D.raise (window i (W.stage i).t d) = D.factor.raise (window j (W.stage j).t d) := by
  rw [raise_window,track,window_app j (Nat.le_refl _),Nat.add_sub_of_le D.arrow.later]

end Scene.Route

end
end YarnI3
