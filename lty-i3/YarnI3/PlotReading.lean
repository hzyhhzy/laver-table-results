import YarnI3.PlotSeries

/-! Reading both tables after an arbitrary chain of extensions. The last column of the early block has a direct edge to the current column, regardless of deleted columns. -/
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

def seen (D : W.Route i j) (v : Nat) (b : Bool) :=
  Table.go D (A.U 0) v (A.album b)

theorem seen_ok {v} (s : Slot D (A.U 0) v) (b : Bool) : Table.valid j v (A.seen D v b) :=
  ⟨_,Table.go_pack (A.series b).fields s⟩

theorem seen_move {v w} (s : Slot D (A.U 0) v) (r : Slot E v w) (b : Bool) :
    Table.go E v w (A.seen D v b) = A.seen (D.thenDo E) w b :=
  (Table.space H W).compose (show Table.valid i (A.U 0) (A.album b) from ⟨_,rfl⟩) s r

theorem seen_self (b : Bool) : A.seen (.refl i) (A.U 0) b = A.album b :=
  (Table.space H W).stay (show Table.valid i (A.U 0) (A.album b) from ⟨_,rfl⟩)
    (edge_slot A.link).room

theorem read (s : Slot D (A.U 0) (V 0))
    (e : Ray.Edge (W.cap j) W.h (D.go ∘ early G i (cost G)) V)
    (l : q ≤ W.d j) (b : Bool) :
    G.F.Witness ((book i).row D q) V () (src G D b) (dst G D b q)
      ((A.seen D (V 0) b).get q) := by
  let z := A.series b
  let x := z.pick D s.low q l
  have h : x.StoredAt V := (z.stored s.low l).pass e
  refine ⟨x,h,rfl,rfl,rfl,rfl,?_⟩
  rw [seen,album,Table.go_pack _ s,Table.get_pack _ l,Fields.read_shift]
  rfl

end Plot

end ArrayRows

end
end YarnI3
