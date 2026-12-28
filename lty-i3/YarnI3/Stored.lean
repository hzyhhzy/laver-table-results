import YarnI3.StorageTests

/-! A stored test can be transported forward, pulled back along a
local action below the cell cutoff, and compared at a common time
even when the local action saturates at that time. -/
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

def trialData (u : Nat) : Data W := ⟨a.c,0,(Bits.off F W).set a u,a.reply⟩

theorem fixed_data (g : L.go a.r < W.cap i) (e : L.go a.r = a.r) :
    (a.lift L g).trialData u = a.trialData u := by
  unfold trialData
  rw [a.same_c g e,a.reply_fixed g e,(Bits.off F W).keep a g e]

theorem trial_equal (g : L.go a.r < W.cap i) (e : L.go a.r = a.r)
    (f : a.Fits u) (p : (a.lift L g).Fits u) :
    (a.lift L g).trial p = a.trial f := by
  apply (Bits.off F W).plan.equal
  refine ⟨a.fixed_data g e,?_⟩
  intro j v D s
  let l := a.fits_slot f s
  let h := (a.lift L g).fits_slot p s
  change ((a.lift L g).lift D h).trialData v = (a.lift D l).trialData v
  rw [a.swap g l h (a.diamond g l h)]
  exact (a.lift D l).fixed_data _ (a.lift_holds l e)

def passes (b : Bool) (U : Col) := ∃ f : a.Fits (U 0), Stored i b U (a.trial f)

theorem passes_iff (f : a.Fits (U 0)) : a.passes b U ↔ Stored i b U (a.trial f) :=
  ⟨fun ⟨_,t⟩ => t,fun t => ⟨f,t⟩⟩

theorem fixed_passes (g : L.go a.r < W.cap i) (e : L.go a.r = a.r) :
    (a.lift L g).passes b U ↔ a.passes b U := by
  have t : (a.lift L g).Fits (U 0) ↔ a.Fits (U 0) := by
    unfold Fits
    rw [a.lift_r,e]
  constructor
  · rintro ⟨p,h⟩
    rw [a.trial_equal g e (t.mp p) p] at h
    exact ⟨_,h⟩
  rintro ⟨f,h⟩
  exact ⟨t.mpr f,by rw [a.trial_equal g e f]; exact h⟩

theorem pass_send (g : D.go a.r < W.cap j) (s : Step D 4 U V)
    (h : a.passes b U) : (a.lift D g).passes b V := by
  obtain ⟨f,t⟩ := h
  have r := stored_send (a.trial_ok f) s t
  rw [a.trial_move f s.slot] at r
  exact ⟨_,r⟩

theorem pass_back (g : L.go a.r < W.cap i) (f : L.Fixes a.c.cut) (e : a.Fits u)
    (s : Slot L u (U 0)) (c : Ray.Column (W.cap i) 4 U)
    (h : (a.lift L g).passes b U) : a.passes b U := by
  have t := a.trial_ok e
  have q := Weaker.restrict t s (by
    change L.Fixes ((Bits.off F W).draw a e).cell.cut
    rw [Bits.cell]
    exact f)
  have v : a.Fits (U 0) := ⟨Nat.lt_of_lt_of_le e.1 s.inc,s.room⟩
  have p := t.extend s
  rw [a.trial_move e s,a.trial_ext e v s.inc] at q
  exact ⟨v,stored_weaker ((a.lift L g).trial_ok _) (a.trial_ok v) q c
    (((a.lift L g).passes_iff _).mp h)⟩

end Seed

end
end YarnI3.Label
