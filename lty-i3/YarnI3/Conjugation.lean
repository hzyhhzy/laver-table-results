import YarnI3.Slots

/-! Covariance of row application under a change of table height.
A lift of a local row can be compared with any other representative
at the target because the source cap is sent to the target cap. -/
namespace YarnI3.Dyadic.Dir
open F1PA F1PA.Machine F1PA.Machine.Ray LTF.HUGE.Finite
noncomputable section
set_option maxHeartbeats 2700000
set_option maxRecDepth 7500
variable {H : Periods} {a b d : Stage} {x y z w : Nat}
  (D : Dir H a b) (E : Dir H b d)

theorem change_rep (u : Total) (p : Valid (size a.cap) x)
    (small : Residue (size a.cap) w x) (big : Residue (size b.cap) w y) :
    D.applyRow x p = D.raw.applyRow y := by
  rcases Nat.le_total a.cap b.cap with h|h
  · have v := lift_valid p h
    have t : Residue (size a.cap) y x := by
      have r := recode_spec a.cap big.1
      rwa [← (res_trans (pa_le.mpr h) big r).unique small]
    obtain ⟨_,_,e⟩ := t
    have g := (recode_spec b.cap p).unique (Residue.start v)
    unfold applyRow
    rw [g]
    exact (representative D.raw.vt (D.go_cap u) v big.1 e).1.symm
  have q := (res_trans (pa_le.mpr h) small (recode_spec b.cap p)).unique big
  exact congrArg D.raw.applyRow q

theorem applied_proj (u : Total) (p : Valid (size a.cap) x) (l : b.cap ≤ w)
    (v : Valid (size w) y) (r : Residue (size a.cap) y x) :
    Residue (size b.cap) ((D.lift l).applyRow y) (D.applyRow x p) := by
  have j := (D.lift l).projects b.cap
  rw [D.lift_proj l] at j
  have q := recode_spec b.cap v
  rw [D.change_rep u p r q]
  exact j.applyRow (pa_le.mpr l) v q

theorem apply_compose (u : Total) (p : Valid (size a.cap) x) :
    (D.thenDir E).applyRow x p = E.applyRow (D.applyRow x p) (D.applied_valid p) := by
  let w := a.cap + b.cap + d.cap
  have l : a.cap ≤ w := by omega
  have m : b.cap ≤ w := by omega
  have n : d.cap ≤ w := by omega
  have v := lift_valid p l
  have r := D.applied_proj u p m v (Residue.start p)
  have g := ((D.lift m).projects d.cap).applyRow (pa_le.mpr n) v (recode_spec d.cap v)
  have s := E.change_rep u (D.applied_valid p) r g
  have t : (D.thenDir E).raw = E.raw.join ((D.lift m).proj d.cap) := by
    rw [← (D.thenDir E).lift_proj n,D.lift_then E m n,Ray.Pair.thenAt_proj,E.lift_proj n]
  rw [s,(D.thenDir E).change_rep u p (Residue.start p) (recode_spec d.cap v),t]
  unfold Ray.Pair.applyRow
  rw [Ray.Pair.total_join,comp_act (last _) E.raw.vt ((D.lift m).proj d.cap).vt
    (recode_spec d.cap v).1]

theorem distribute (u : Total) (p : Valid (size a.cap) x) (q : Valid (size a.cap) y) :
    D.applyRow (star (size a.cap) x y) (legal p q) =
      star (size b.cap) (D.applyRow x p) (D.applyRow y q) := by
  let w := a.cap+b.cap
  have l : a.cap ≤ w := by omega
  have m : b.cap ≤ w := by omega
  have v := lift_valid p l
  have t := lift_valid q l
  have r := res_star (pa_le.mpr l) v t (Residue.start p) (Residue.start q)
  have s := res_star (pa_le.mpr m) v t (recode_spec b.cap v) (recode_spec b.cap t)
  rw [D.change_rep u _ r s,D.change_rep u p (Residue.start p) (recode_spec b.cap v),
    D.change_rep u q (Residue.start q) (recode_spec b.cap t)]
  exact ld (last _) D.raw.vt (recode_spec b.cap v).1 (recode_spec b.cap t).1

theorem distribute_comp (u : Total) (p : Valid (size a.cap) x) (q : Valid (size a.cap) y) :
    D.applyRow (comp (size a.cap) x y) (cvalid p q) =
      comp (size b.cap) (D.applyRow x p) (D.applyRow y q) := by
  let w := a.cap+b.cap
  have l : a.cap ≤ w := by omega
  have m : b.cap ≤ w := by omega
  have v := lift_valid p l
  have t := lift_valid q l
  have r := res_comp (pa_le.mpr l) v t (Residue.start p) (Residue.start q)
  have s := res_comp (pa_le.mpr m) v t (recode_spec b.cap v) (recode_spec b.cap t)
  rw [D.change_rep u _ r s,D.change_rep u p (Residue.start p) (recode_spec b.cap v),
    D.change_rep u q (Residue.start q) (recode_spec b.cap t)]
  exact Ray.map (last _) D.raw.vt (recode_spec b.cap v).1 (recode_spec b.cap t).1

end
end YarnI3.Dyadic.Dir
