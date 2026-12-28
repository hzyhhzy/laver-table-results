import YarnI3.Prepared
import YarnI3.Paired

/-! A named record retains its source, actual synchronizing row and parameter tuple, as well as both the active test and admissibility. -/
namespace YarnI3.Label
open YarnI3.Dyadic F1PA.Machine LTF.HUGE.Finite Scene
noncomputable section
set_option maxHeartbeats 3100000
set_option maxRecDepth 10000
variable {H : Periods} {W : Scene H} {i j k : W.Ix} {u v w : Nat} {P : Domain H}
  {F : Clause P} {x x' y y' z : Label W} {U V T : Col} {b : Bool}
  {D : W.Route i j} {E : W.Route j k} {L M Q : W.Local i}

namespace Clause

def Witness (F : Clause P) (L : W.Local i) (U : Col) (p : (P W).α) (d c : Cell) (z : Label W) :=
  ∃ (a : Seed F i) (h : a.StoredAt U), a.R = L ∧ a.args (U 0) = p ∧
    a.d = d ∧ a.c = c ∧ a.record h.prior.fits = z

namespace Witness
variable {p : (P W).α} {d c : Cell} (h : F.Witness L U p d c z)
include h

theorem full : Label.full i U z := by
  obtain ⟨_,q,_,_,_,_,rfl⟩ := h
  exact q.full

theorem place : z.cell = c := by
  obtain ⟨a,q,_,_,_,rfl,rfl⟩ := h
  exact a.record_cell q.prior.fits

theorem pass (e : Ray.Edge (W.cap i) W.h U V) :
    F.Witness L V ((P W).stretch i (U 0) (V 0) p) d c (prolong i (U 0) (V 0) z) := by
  obtain ⟨a,q,rfl,rfl,rfl,rfl,rfl⟩ := h
  have w := q.pass e
  exact ⟨a,w,rfl,(a.args_ext q.prior.fits (edge_slot e)).symm,rfl,rfl,
    (a.record_ext q.prior.fits w.prior.fits (edge_slot e).inc).symm⟩

theorem send (D : W.Route i j) (l : D.go (U W.h) < W.cap j) :
    F.Witness (D.raise L) (D.go ∘ U) ((P W).move D (U 0) (D.go (U 0)) p)
      (d.map D) (c.map D) (move D (U 0) (D.go (U 0)) z) := by
  obtain ⟨a,q,rfl,rfl,rfl,rfl,rfl⟩ := h
  have s := Slot.arrive (D.take l (Scene.below q.prior.column (Nat.zero_le _)))
  have f := a.fits_slot q.prior.fits s
  exact ⟨a.lift D f,q.send D l f,rfl,(a.args_move q.prior.fits s f).symm,rfl,rfl,
    (a.record_move q.prior.fits s).symm⟩

end Witness

abbrev Data (P : Domain H) :=
  (Domain.number H).prod (P.prod ((Cell.space H).prod (Cell.space H)))

abbrev DataZ (P : Domain H) := (Data P).prod (space H)

def trigger (F : Clause P) : Request (Data P) := ⟨max F.active.rank 6,fun W => {
  holds := fun i U x => (F.active.test W).holds i U x.2.1 ∧ Cell.free i U x.2.2.2
  transfer := fun g s h => ⟨(F.active.test W).transfer g.2.1
    (s.short (Nat.le_max_left ..)) h.1,Cell.transfer g.2.2.2 (s.short (Nat.le_max_right ..)) h.2⟩ }⟩

def good (F : Clause P) : Marked (DataZ P) where
  holds := fun _ _ _ C R x =>
    F.Witness (R.now x.1.1) (C 0) x.1.2.1 x.1.2.2.1 x.1.2.2.2 x.2
  tail := by
    rintro W i n C R ⟨⟨q,p,d,c⟩,z⟩ a m b ⟨⟨l,g,g₁,g₂⟩,k⟩ r t h
    change F.Witness (R.now q) (C 0) p d c z at t
    change F.Witness (R.now q) (C a) ((P W).stretch i (C 0 0) (C a 0) p)
      (d.map (Route.refl i)) (c.map (Route.refl i)) (prolong i (C 0 0) (C a 0) z)
    have s := (Block.slot b (Nat.zero_le _)).source
    rw [Cell.stay g₁ s,Cell.stay g₂ s]
    rcases Nat.eq_zero_or_pos a with rfl|o
    · unfold Params.stretch prolong
      change Label W at z
      rw [self,(P W).stay g s]
      exact t
    exact t.pass (b.2 _ _ o (by omega))
  image := by
    rintro W i j n C R ⟨⟨q,p,d,c⟩,z⟩ D b ⟨⟨l,g,g₁,g₂⟩,k⟩ r t h
    change F.Witness (R.now q) (C 0) p d c z at t
    have v := t.send D (D.take h (b.below (Nat.zero_le _) (Nat.le_refl _)))
    rw [r.shift (Block.entry b h).low l] at v
    exact v

end Clause

end
end YarnI3.Label
