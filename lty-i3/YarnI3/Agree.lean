import YarnI3.RecordsAt

/-! A comparison valid in all profiles carrying the synchronized
data. In particular the two readings are complementary before we
have established the full admissibility of the record itself. -/
namespace YarnI3.Label
open YarnI3.Dyadic F1PA.Machine LTF.HUGE.Finite Scene
noncomputable section
set_option maxHeartbeats 3100000
set_option maxRecDepth 10000
variable {H : Periods} {W : Scene H} {i j k : W.Ix} {u v w : Nat} {P : Domain H}
  {F : Clause P} {x x' y y' z : Label W} {U V T : Col} {b : Bool}
  {D : W.Route i j} {E : W.Route j k} {L M Q : W.Local i}

namespace Clause
variable (F : Clause P)

def sideInputs := (F.minimal.pull (view₁ P)).both
  (((lows H).pull ((space H).second (Pair H))).pull (view₂ P))

def settings := F.frame.every.add F.sideInputs

theorem snapshot (q : Profile (Review P)) (e : q.has F.settings) (b : Bool) :
    (q.project (view₁ P)).sees (F.B b) ↔ (q.project (view₂ P)).sees (reading H b) := by
  obtain ⟨d,u⟩ := (q.both _ _).mp e
  have t := (q.has_iff _).mp u
  let p := q.project (view₁ P)
  let v := q.project (view₂ P)
  constructor
  · intro s
    apply Classical.byContradiction
    intro f
    have h : q.sees ((F.B b).pull (view₁ P)) := s
    have l : q.sees ((reading H b).reject.pull (view₂ P)) := (v.reject _).mpr f
    obtain ⟨w,k,g,d',z,h',l'⟩ := q.get (q.and (q.long (F.cost+1)) (q.and (q.high F.active.rank)
      (q.and d (q.and t (q.and h l)))))
    obtain ⟨a,U,x,y,r,m⟩ := F.frame.first w.o d'
    change (F.sideInputs.test w.W).holds w.i (w.C 0) w.o.x at z
    change ((F.B b).test w.W).holds w.i (w.C 0) w.o.x.1 at h'
    change ((reading H b).reject.test w.W).holds w.i (w.C 0) w.o.x.2 at l'
    rw [m] at z h' l'
    exact r.forward (b := b) (C := w.C) (w.o.block.truncate k) (Nat.le_refl _)
      (Nat.le_trans (Nat.le_of_succ_le k) w.o.high)
      (Nat.le_trans (Nat.le_of_succ_le k) w.o.wide) g z.1.1 h' l'
  intro s
  apply Classical.byContradiction
  intro f
  have h : q.sees ((F.KB b).pull (view₁ P)) := (p.reject _).mpr f
  have l : q.sees ((reading H b).pull (view₂ P)) := s
  obtain ⟨w,d',z,h',l'⟩ := q.get (q.and d (q.and t (q.and h l)))
  obtain ⟨a,U,x,y,r,m⟩ := F.frame.first w.o d'
  change (F.sideInputs.test w.W).holds w.i (w.C 0) w.o.x at z
  change ((F.KB b).test w.W).holds w.i (w.C 0) w.o.x.1 at h'
  change ((reading H b).test w.W).holds w.i (w.C 0) w.o.x.2 at l'
  rw [m] at z h' l'
  exact r.backward (b := b) z.2.1 z.2.2 z.1.2.1 l' h'

theorem meet_inputs (q : Profile (Review P)) (e : q.has F.settings) :
    (q.project (view₁ P)).sees F.minimal := by
  have k := (q.both _ _).mp e
  exact ((q.conj _ _).mp ((q.has_iff _).mp k.2)).1

theorem opposite (q : Profile (Review P)) (e : q.has F.settings) (b : Bool) :
    (q.project (view₂ P)).sees (reading H (!b)) ↔ ¬ (q.project (view₂ P)).sees (reading H b) := by
  rw [← F.snapshot q e,← F.snapshot q e]
  exact F.plus (F.meet_inputs q e) _

def tested (b : Bool) := ((F.origin b).pull (view₁ P)).both
  ((openCells P).pull (view₁ P))

theorem comparison (q : Profile (Review P)) (e : q.has F.settings) (b : Bool)
    (t : q.sees (F.tested b)) : ¬ (q.project (view₂ P)).sees (reading H (!b)) := by
  obtain ⟨r,w⟩ := (q.conj _ _).mp t
  intro m
  exact (F.opposite q e b).mp m
    ((F.snapshot q e b).mp ((F.agrees (q := q.project (view₁ P)) w b).mpr r))

end Clause

end
end YarnI3.Label
