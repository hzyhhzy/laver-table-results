import YarnI3.LocalReading

/-! Range conditions and the two readings of a record. On invalid
codes we choose the same constant values as outside the lower cells. -/
namespace YarnI3.Label
open YarnI3.Dyadic F1PA.Machine LTF.HUGE.Finite Scene
noncomputable section
set_option maxHeartbeats 3100000
set_option maxRecDepth 10000
variable {H : Periods} {W : Scene H} {i j k : W.Ix} {u v w : Nat} {P : Domain H}
  {F : Clause P} {x x' y y' z : Label W} {U V T : Col} {b : Bool}
  {D : W.Route i j} {E : W.Route j k} {L M Q : W.Local i}

namespace Seed
variable (a : Seed F i)

def permitted (x y : Label W) := x.cell.le a.d ∧ y.cell.below a.c
def eligible (U : Col) (x y : Label W) := ok i (U 0) x ∧ ok i (U 0) y ∧ a.permitted x y

open Classical in
def reply (b : Bool) (U : Col) (x y : Label W) :=
  if a.eligible U x y then a.claim b U x y else b = false

theorem reply_yes (g : a.eligible U x y) : a.reply b U x y ↔ a.claim b U x y := by
  simp only [reply,g,↓reduceIte]

theorem reply_no (g : ¬ a.eligible U x y) : a.reply b U x y ↔ b = false := by
  simp only [reply,g,↓reduceIte]

theorem permitted_below (h : a.permitted x y) : x.cell.below a.c ∧ y.cell.below a.c :=
  ⟨Cell.lower_le a.gd h.1 a.dc,h.2⟩

theorem permitted_iff (g : D.go a.r < W.cap j) (f : a.Fits u)
    (s : Slot D u v) (p : ok i u x) (q : ok i u y) :
    (a.lift D g).permitted (move D u v x) (move D u v y) ↔ a.permitted x y := by
  unfold permitted
  rw [p.place s,q.place s]
  exact and_congr (Cell.le_iff p.spot (a.fits_domain f) s) (Cell.below_iff q.spot (a.fits_cell f) s)

theorem reply_send (g : D.go a.r < W.cap j) (f : a.Fits (U 0))
    (p : ok i (U 0) x) (q : ok i (U 0) y) (s : Step D 2 U V) (t : a.reply b U x y) :
    (a.lift D g).reply b V (move D (U 0) (V 0) x) (move D (U 0) (V 0) y) := by
  have e := a.permitted_iff g f s.slot p q
  by_cases r : a.permitted x y
  · apply ((a.lift D g).reply_yes ⟨p.extend s.slot,q.extend s.slot,e.mpr r⟩).mpr
    exact a.claim_cov g p q s ((a.reply_yes ⟨p,q,r⟩).mp t)
  exact ((a.lift D g).reply_no (fun h => r (e.mp h.2.2))).mpr
    ((a.reply_no (fun h => r h.2.2)).mp t)

theorem reply_mono (p : ok i (U 0) x) (q : ok i (U 0) y)
    (p' : ok i (U 0) x') (q' : ok i (U 0) y')
    (f : Pre i (U 0) x x') (g : Pre i (U 0) y y') (t : a.reply b U x y) :
    a.reply b U x' y' := by
  have e : a.permitted x y ↔ a.permitted x' y' := by unfold permitted; rw [f.same,g.same]
  by_cases r : a.permitted x y
  · apply (a.reply_yes ⟨p',q',e.mp r⟩).mpr
    exact a.claim_mono p q p' q' f g ((a.reply_yes ⟨p,q,r⟩).mp t)
  exact (a.reply_no (fun h => r (e.mpr h.2.2))).mpr ((a.reply_no (fun h => r h.2.2)).mp t)

theorem same_eligible (l : L.go a.r < W.cap i) (f : L.Fixes a.c.cut) :
    (a.lift L l).eligible U x y ↔ a.eligible U x y := by
  unfold eligible permitted
  change (_ ∧ _ ∧ x.cell.le (a.d.map L) ∧ y.cell.below (a.c.map L)) ↔ _
  rw [Cell.lower_fixed a.gc a.gd a.dc f,Cell.below_fixed a.gc f]

theorem reply_back (l : L.go a.r < W.cap i) (f : L.Fixes a.c.cut)
    (t : (a.lift L l).reply b U x y) : a.reply b U x y := by
  unfold reply at *
  rw [a.same_eligible l f] at t
  split <;> rename_i h
  · simp only [h,↓reduceIte] at t
    exact a.claim_back l f t
  simpa only [h,↓reduceIte] using t

theorem reply_fixed (l : L.go a.r < W.cap i) (f : L.go a.r = a.r) :
    (a.lift L l).reply = a.reply := by
  funext b U x y
  have e := a.same_eligible (U := U) (x := x) (y := y) l
    (fun _ q => a.fixing f _ (Nat.lt_trans q (Nat.lt_trans a.cut (a.before 0))))
  unfold reply
  rw [e]
  split
  · rename_i h
    exact propext (a.claim_fixed l f h.1)
  rfl
end Seed

end
end YarnI3.Label
