import YarnI3.LaterWitness

/-! Comparison at an arbitrary input after the chart has been moved. Only the image of this input under the new row is required. -/
namespace YarnI3
open YarnI3.Dyadic F1PA.Machine Scene LTF.HUGE.Finite Label
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 9000
variable {H : Periods} {P Q S T : Domain H} {W : Scene H} {i j k : W.Ix}
  {n m a q : Nat} {C : Nat → Nat → Nat} {D : W.Route i j} {E : W.Route j k}

namespace ArrayRows
variable {G : Matrix H} {b : Bool} {U V : Col}

namespace Shift
variable {R : Roster i} {x x' y z : Label W} {d c : Cell}

theorem compare (g : Block W i n C) (r : R.Ready n C)
    (h : n ≤ W.h) (v : n ≤ W.d i) (l : G.F.length+3 ≤ n) (idx : q ≤ W.d i)
    (w : G.F.Witness (R.now q) (C 2) () d c (prolong i (C 0 0) (C 2 0) z))
    (px : ok i (C 0 0) x) (py : ok i (C 0 0) y) (pz : ok i (C 0 0) z)
    (pa : ok i (C 0 0) x') (f : full i (C 0) x) (k : full i (C 0) y)
    (first : x.cell.le d) (second : y.cell.below c)
    (pair : (Label.space H W).Matches (R.now q) (C 0 0) (C 1 0) x x')
    (yes : ((G.F.origin b).test W).holds i (C 0) ((),x',y))
    (no : value z (!b) (C 0) x y) : False := by
  have six : 6 ≤ W.h := Nat.le_trans (Nat.le_of_lt (Nat.lt_trans G.F.six G.F.tall)) (by omega)
  let B := fun a => C (2+a)
  have t : 2+(n-2) ≤ n := by omega
  have b' : Block W i (n-2) B := Block.interval g t
  have e := g.2 0 2 (by decide) (by omega)
  have s := edge_slot e
  let z' := prolong i (C 0 0) (C 2 0) z
  let y' := prolong i (C 0 0) (C 2 0) y
  let t' := prolong i (C 0 0) (C 2 0) x
  let a' := prolong i (C 0 0) (C 2 0) x'
  have p : (Label.space H W).Matches (R.now q) (C 2 0) (C 3 0) t' a' :=
    pair.later px pa (r.at_slot g idx (by omega : 0 < n)) s
      (r.at_slot g idx (by omega : 2 < n)) (edge_slot (g.2 1 3 (by decide) (by omega)))
  have d₁ : (Input (Domain.nil H) W).ok i (C 0 0) ((),x',y) := ⟨trivial,pa,py⟩
  have d₂ : (Triple H W).ok i (C 0 0) (z,x,y) := ⟨pz,px,py⟩
  have a : ((G.F.origin b).test W).holds i (C 2) ((),a',y') :=
    ((G.F.origin b).test W).pass e (Nat.le_trans (rank b) (by omega))
      d₁ yes
  have u : value z' (!b) (C 2) t' y' :=
    ((reading H (!b)).test W).pass e (by exact Nat.le_trans (by decide : 2 ≤ 6) six)
      d₂ no
  exact Clause.Witness.block (F := G.F) (x := t') (x' := a') (y := y') (z := z')
    b' (r.tail g t) (by omega) (by omega) (by omega) idx w
    (px.extend s) (pa.extend s) (py.extend s) (pass_full px e six f) (pass_full py e six k)
    (by unfold t'; rw [stable px s]; exact first)
    (by unfold y'; rw [stable py s]; exact second) p a u

end Shift

end ArrayRows

end
end YarnI3
