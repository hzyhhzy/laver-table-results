import YarnI3.BitStorage

/-! Retrieving a stored test. The transported action fixes the entire
lower part of the current slot. Its fifth coordinate is still below
the last point supplied by cell admissibility. -/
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

theorem retrieve (f : a.Fits (U 0)) (c : Ray.Column (W.cap i) 6 U)
    (e : Cell.free i U a.c) (t : a.saved (U 0) b) :
    ∃ (L : W.Local i) (V : Col), Step L 5 U V ∧
      Stored i b V (move L (U 0) (V 0) (a.trial f)) := by
  obtain ⟨Q,h,r,g⟩ := Cell.admit_witness a.pos e
  obtain ⟨M,l,m,p⟩ := t
  let A := M.go ∘ a.c.seq
  let V := Q.go ∘ A
  have before : Ray.Column (W.cap i) 5 A := M.image a.cellCol (Nat.lt_trans m f.2)
  have u₀ : Q.go (U 0) < W.cap i :=
    Nat.lt_of_le_of_lt (Nat.le_trans (Q.mono (ascending c (Nat.zero_le _) (by decide : 5 ≤ 6))) g)
      c.room
  have live : Q.go (A 5) < W.cap i := Q.take u₀ (Nat.le_of_lt m)
  have col : Ray.Column (W.cap i) 5 V := Q.image before live
  have atU (n) (k : n ≤ 5) : (Q.raise M).go (U n) = V n := by
    rw [← r n k]
    exact Q.raise_go M _
  have s : Step (Q.raise M) 5 U V :=
    ⟨lower c (by decide),col,fun n k => atU n (Nat.le_of_lt k),
      Nat.le_of_eq (atU 5 (Nat.le_refl _))⟩
  have fix : (Q.raise M).Fixes (U 0) := by
    rw [← r 0 (Nat.zero_le _),← Cell.cut_eq]
    exact Q.transport_fix M l (Nat.le_of_lt (Nat.lt_trans a.cut a.edgeSlot.source))
  have e' : Step Q 4 A V := Step.arrive (lower before (by decide))
    (Q.take live (Scene.below before (by decide : 4 ≤ 5)))
  have a₀ : a.Fits (A 0) := p.choose
  have low := a.fits_slot a₀ e'.slot
  have z := a.pass_back low h a₀ e'.slot (lower col (by decide : 4 ≤ 5)) (a.pass_send low e' p)
  have y : a.Fits (V 0) := z.choose
  refine ⟨_,V,s,?_⟩
  rw [(a.trial_ok f).form.local_eq s.slot fix,a.trial_ext f y s.slot.inc]
  exact (a.passes_iff y).mp z

theorem no_rejection (f : a.Fits (U 0)) (c : Ray.Column (W.cap i) 6 U)
    (e : Cell.free i U a.c) (t : a.saved (U 0) b) :
    ¬ (((store H b).reject).test W).holds i U (a.trial f) := by
  intro r
  obtain ⟨L,V,s,g⟩ := a.retrieve f c e t
  exact r L V (by rw [storage_rank]; exact s) g

theorem reject_iff (f : a.Fits (U 0)) :
    reject i U (a.record f) b x y ↔ reject i U (a.trial f) b x y := by
  have e {j} (D : W.Route i j) V (s : Step D 3 U V) :
      value (move D (U 0) (V 0) (a.record f)) b V (move D (U 0) (V 0) x) (move D (U 0) (V 0) y) ↔
      value (move D (U 0) (V 0) (a.trial f)) b V (move D (U 0) (V 0) x) (move D (U 0) (V 0) y) := by
    rw [a.record_move f s.slot,a.trial_move f s.slot,record_reply,trial_at]
  constructor
  · intro t j D V s h
    exact t D V s ((e D V s).mpr h)
  intro t j D V s h
  exact t D V s ((e D V s).mp h)

end Seed

end
end YarnI3.Label
