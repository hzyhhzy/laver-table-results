import YarnI3.Series

/-! Producing a simultaneous table from a single parameter tuple, two cells and transported row numbers. No source, label or table is supplied as an assumption. -/
namespace YarnI3.Label
open YarnI3.Dyadic F1PA.Machine LTF.HUGE.Finite Scene
noncomputable section
set_option maxHeartbeats 3100000
set_option maxRecDepth 10000
variable {H : Periods} {W : Scene H} {i j k : W.Ix} {u v w : Nat} {P : Domain H}
  {F : Clause P} {x x' y y' z : Label W} {U V T : Col} {b : Bool}
  {D : W.Route i j} {E : W.Route j k} {L M Q : W.Local i}

structure Prepared (F : Clause P) (i : W.Ix) (U : Col) where
  C : Nat → Col
  block : Block W i (F.length+5) C
  link : Ray.Edge (W.cap i) W.h (C (F.length+5)) U
  high : F.length ≤ W.h
  wide : F.length ≤ W.d i
  p : (P W).α
  param : (P W).ok i (C 0 0) p
  active : (F.active.test W).holds i (C 0) p
  d : Cell
  c : Cell
  gd : Cell.ok W (C 0 0) d
  gc : Cell.ok W (C 0 0) c
  free : Cell.free i (C 0) c
  dc : d.below c
  row : ∀ {j}, W.Route i j → Nat → W.Local j
  align : ∀ {j} {D : W.Route i j}, D.go (U 0) < W.cap j → ∀ {n}, n ≤ W.d j →
    Aligned (row D n) (F.length+5) (fun m => D.go ∘ C m)
  small : ∀ {j} {D : W.Route i j}, D.go (U 0) < W.cap j → ∀ {n}, n ≤ W.d j →
    ((d.map D).map (row D n)).below (c.map D)
  keep : ∀ {j k} {D : W.Route i j} {E : W.Route j k}, (D.thenDo E).go (U 0) < W.cap k →
    ∀ {n}, n ≤ W.d j → E.raise (row D n) = row (D.thenDo E) n

namespace Prepared
variable (A : Prepared F i U) {n : Nat}

theorem column (g : D.go (U 0) < W.cap j) {m : Nat} (l : m ≤ F.length+5) :
    D.go (A.C m W.h) < W.cap j :=
  D.take g (Nat.le_of_lt (Nat.lt_of_le_of_lt (A.block.below l (Nat.le_refl _)) A.link.gap))

theorem head (g : D.go (U 0) < W.cap j) :
    Step D W.h (A.C 0) (D.go ∘ A.C 0) :=
  Step.arrive (A.block.1 _ (Nat.zero_le _)).column (A.column g (Nat.zero_le _))

include A in
theorem six : 6 ≤ W.h :=
  Nat.le_trans (Nat.le_of_lt (Nat.lt_trans F.six F.tall)) A.high

def choice (D : W.Route i j) (g : D.go (U 0) < W.cap j) (n : Nat) (l : n ≤ W.d j) :
    Source F j (D.go ∘ A.C 0) (D.go ∘ A.C 1) where
  high := Nat.lt_of_lt_of_le F.tall A.high
  edge := carry_edge D (A.block.2 0 1 (by decide) (by omega)) (A.column g (by omega))
  R := A.row D n
  sync := A.align g l 0 (Nat.zero_lt_succ _)
  p := (P W).move D (A.C 0 0) (D.go (A.C 0 0)) A.p
  param := (P W).valid A.param (A.head g).slot
  d := A.d.map D
  c := A.c.map D
  gd := Cell.valid A.gd (A.head g).slot
  gc := Cell.valid A.gc (A.head g).slot
  dc := (Cell.below_iff A.gd A.gc (A.head g).slot).mpr A.dc
  dc' := A.small g l

theorem carry (g : D.go (U 0) < W.cap j) (h : (D.thenDo E).go (U 0) < W.cap k)
    (l : n ≤ W.d j) (z : E.go (A.choice D g n l).seed.r < W.cap k) :
    ((A.choice D g n l).seed.lift E z) =
      (A.choice (D.thenDo E) h n (Nat.le_trans l E.depth)).seed := by
  apply Seed.ext
  · exact funext fun _ => (D.chain E _).symm
  · exact A.keep h l
  · change (P W).move E (D.go (A.C 0 0)) (E.go (D.go (A.C 0 0)))
      ((P W).move D (A.C 0 0) (D.go (A.C 0 0)) A.p) =
      (P W).move (D.thenDo E) (A.C 0 0) ((D.thenDo E).go (A.C 0 0)) A.p
    rw [Route.chain]
    exact (P W).compose A.param (A.head g).slot ((A.choice D g n l).seed.baseSlot z)
  · exact Cell.compose D E _
  exact Cell.compose D E _

def series : Series F i U where
  C := A.C
  block := A.block
  link := A.link
  high := A.high
  wide := A.wide
  choose := A.choice
  active := fun g _ _ => (F.active.test W).transfer A.param
    ((A.head g).short (Nat.le_trans F.ranks A.high)) A.active
  free := fun g _ _ => Cell.transfer A.gc ((A.head g).short A.six) A.free
  align := fun g _ l => A.align g l
  transport := fun g h _ l z => A.carry g h l z

def table := Table.pack A.series.fields

theorem available : Table.available i U A.table := A.series.admissible

theorem actual (l : n ≤ W.d i) :
    ∃ (a : Seed F i) (h : a.StoredAt U), a.R = A.row (Route.refl i) n ∧
      a.d = A.d ∧ a.c = A.c ∧ a.p = A.p ∧ A.table.get n = a.record h.prior.fits := by
  let s := Slot.refl A.series.fields.room
  let a := A.series.pick (Route.refl i) s.low n l
  have h : a.StoredAt U := by
    have e := A.series.stored s.low l
    exact e.pass (replace_edge A.link (fun m h => (Route.same _ (inside A.link.left h)).symm)
      (fun _ _ => rfl))
  have k := (A.head s.low).slot.source
  refine ⟨a,h,rfl,Cell.stay A.gd k,Cell.stay A.gc k,?_,A.series.current l⟩
  change (P W).move (Route.refl i) (A.C 0 0) ((Route.refl i).go (A.C 0 0)) A.p = A.p
  rw [Route.same i k,(P W).stay A.param k]

end Prepared

end
end YarnI3.Label
