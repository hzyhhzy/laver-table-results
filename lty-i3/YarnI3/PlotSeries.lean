import YarnI3.Plots

/-! Filling a table simultaneously for all later legal slots. The two cutoff cells may depend on the index, provided they commute with further transport. -/
namespace YarnI3
open YarnI3.Dyadic F1PA.Machine Scene LTF.HUGE.Finite Label
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 9000
variable {H : Periods} {P Q S T : Domain H} {W : Scene H} {i j k : W.Ix}
  {n m a q : Nat} {C : Nat → Nat → Nat} {D : W.Route i j} {E : W.Route j k}

namespace ArrayRows
variable {G : Matrix H} {b : Bool} {U V : Col}

namespace Plot
variable (A : Plot G i)

theorem one : 1 ≤ cost G := Nat.succ_le_succ (Nat.zero_le _)

def source (b : Bool) (D : W.Route i j) (g : D.go (A.U 0) < W.cap j) (q : Nat)
    (l : q ≤ W.d j) : Source G.F j (D.go ∘ early G i 0) (D.go ∘ early G i 1) where
  high := Nat.lt_of_lt_of_le G.F.tall A.high
  edge := carry_edge D (A.block.2 0 1 (by decide) one) (A.before (m := 1) g one)
  R := (book i).row D q
  sync := A.align g l 0 one
  p := ()
  param := trivial
  d := src G D b
  c := dst G D b q
  gd := (A.facts g l b).1
  gc := (A.facts g l b).2.1
  dc := (A.facts g l b).2.2.2.1
  dc' := (A.facts g l b).2.2.2.2

theorem source_transport (g : D.go (A.U 0) < W.cap j)
    (f : (D.thenDo E).go (A.U 0) < W.cap k) (l : q ≤ W.d j)
    (z : E.go (A.source b D g q l).seed.r < W.cap k) :
    ((A.source b D g q l).seed.lift E z) =
      (A.source b (D.thenDo E) f q (Nat.le_trans l E.depth)).seed := by
  apply Seed.ext
  · exact funext fun _ => (D.chain E _).symm
  · exact book_keep D E l
  · rfl
  · cases b
    · rfl
    exact upper_carry D E (G.extra+2) (A.space g).five
  cases b
  · exact lower_carry D E (A.space g).five l
  exact upper_carry D E (G.extra+4) (A.space g).five

def series (b : Bool) : Series G.F i A.U where
  C := early G i
  block := A.block
  link := A.link
  high := A.high
  wide := A.wide
  choose := A.source b
  active := fun _ _ _ => G.active _ _ _
  free := fun g _ l => (A.facts g l b).2.2.1
  align := fun g _ l => A.align g l
  transport := fun g f _ l z => A.source_transport g f l z

def album (b : Bool) := Table.pack (A.series b).fields

theorem available (b : Bool) : Table.available i A.U (A.album b) :=
  (A.series b).admissible

end Plot

end ArrayRows

end
end YarnI3
