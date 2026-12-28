import YarnI3.OnFile

/-! An early source for every target-stage index. Covariance only applies at indices already present. The final link may be a composite edge. -/
namespace YarnI3.Label
open YarnI3.Dyadic F1PA.Machine LTF.HUGE.Finite Scene
noncomputable section
set_option maxHeartbeats 3100000
set_option maxRecDepth 10000
variable {H : Periods} {W : Scene H} {i j k : W.Ix} {u v w : Nat} {P : Domain H}
  {F : Clause P} {x x' y y' z : Label W} {U V T : Col} {b : Bool}
  {D : W.Route i j} {E : W.Route j k} {L M Q : W.Local i}

structure Series (F : Clause P) (i : W.Ix) (U : Col) where
  C : Nat → Col
  block : Block W i (F.length+5) C
  link : Ray.Edge (W.cap i) W.h (C (F.length+5)) U
  high : F.length ≤ W.h
  wide : F.length ≤ W.d i
  choose : ∀ {j} (D : W.Route i j), D.go (U 0) < W.cap j → ∀ n, n ≤ W.d j →
    Source F j (D.go ∘ C 0) (D.go ∘ C 1)
  active : ∀ {j} {D : W.Route i j} (g : D.go (U 0) < W.cap j) {n} (l : n ≤ W.d j),
    (F.active.test W).holds j (D.go ∘ C 0) (choose D g n l).p
  free : ∀ {j} {D : W.Route i j} (g : D.go (U 0) < W.cap j) {n} (l : n ≤ W.d j),
    Cell.free j (D.go ∘ C 0) (choose D g n l).c
  align : ∀ {j} {D : W.Route i j} (g : D.go (U 0) < W.cap j) {n} (l : n ≤ W.d j),
    Aligned (choose D g n l).R (F.length+5) (fun m => D.go ∘ C m)
  transport : ∀ {j k} {D : W.Route i j} {E : W.Route j k}
    (g : D.go (U 0) < W.cap j) (h : (D.thenDo E).go (U 0) < W.cap k)
    {n} (l : n ≤ W.d j) (z : E.go (choose D g n l).seed.r < W.cap k),
    ((choose D g n l).seed.lift E z) = (choose (D.thenDo E) h n (Nat.le_trans l E.depth)).seed

namespace Series
variable (A : Series F i U) {n : Nat}

abbrev pick (D : W.Route i j) (g : D.go (U 0) < W.cap j) (n : Nat) (l : n ≤ W.d j) :=
  (A.choose D g n l).seed

theorem stored (g : D.go (U 0) < W.cap j) (l : n ≤ W.d j) :
    (A.pick D g n l).StoredAt (D.go ∘ A.C (F.length+5)) := by
  have m := A.block.map W.total (W.index_large _) D.arrow (D.take g (Nat.le_of_lt A.link.gap))
  exact (A.choose D g n l).store (C := fun a => D.go ∘ A.C a) m (A.align g l)
    (Nat.le_refl _) A.high (Nat.le_trans A.wide D.depth) (A.active g l) (A.free g l)

theorem fits (s : Slot D (U 0) v) (l : n ≤ W.d j) :
    (A.pick D s.low n l).Fits v := by
  have g := (A.stored s.low l).prior.fits.1
  have m := D.strict (edge_start A.link) s.low
  exact ⟨Nat.lt_of_lt_of_le (Nat.lt_trans g m) s.reach,s.room⟩

def fields : Fields i (U 0) :=
  Fields.make (edge_slot A.link).room
    (fun D _ s n l => (A.pick D s.low n l).record (A.fits s l))
    (fun s _ l => (A.pick _ s.low _ l).record_ok (A.fits s l)) (by
      intro j k D E v w s t n l
      rw [Seed.record_move _ _ t]
      have aux {a b : Seed F k} (e : a = b) {f : a.Fits w} {g : b.Fits w} :
          a.record f = b.record g := by subst b; rfl
      exact aux (A.transport s.low (s.comp t).low l _))

theorem admissible : Table.available i U (Table.pack A.fields) := by
  apply Table.entries
  intro j D s n l
  have h := A.stored s.slot.low l
  have e := carry_edge D (prefix_edge A.link h.prior.six) s.right.room
  have k := pass_full (Seed.record_ok _ h.prior.fits) e (Nat.le_refl _) h.full
  rw [Seed.record_ext _ h.prior.fits (A.fits s.slot l) (edge_slot e).inc] at k
  exact k

theorem current (l : n ≤ W.d i) :
    (Table.pack A.fields).get n =
    (A.pick (Route.refl i) (Slot.refl A.fields.room).low n l).record
      (A.fits (Slot.refl A.fields.room) l) := Table.get_pack A.fields l

end Series

end
end YarnI3.Label
