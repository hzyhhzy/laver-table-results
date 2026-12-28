import YarnI3.Realizations
import YarnI3.LocalRows

/-! A list of synchronizing rows at every later stage. Rows are side data,
not parameters of a test. In particular they need no fixed-slot axiom.
The action at a new stage is restricted only at existing indices. -/
namespace YarnI3
open YarnI3.Dyadic F1PA.Machine Scene LTF.HUGE.Finite
noncomputable section
set_option maxHeartbeats 2500000
variable {H : Periods} {W : Scene H} {i j k : W.Ix}
  {n m a q : Nat} {C : Nat → Nat → Nat} {D : W.Route i j} {E : W.Route j k}

structure Roster (i : W.Ix) where
  row : ∀ {j}, W.Route i j → Nat → W.Local j

namespace Roster
variable (R : Roster i)
abbrev now := R.row (Route.refl i)
def push (D : W.Route i j) : Roster j := ⟨fun E => R.row (D.thenDo E)⟩

theorem now_push (D : W.Route i j) (q : Nat) : (R.push D).now q = R.row D q := by
  change R.row (D.thenDo (Route.refl j)) q = _
  rw [Route.id_last]

theorem chain (D : W.Route i j) (E : W.Route j k) :
    (R.push D).push E = R.push (D.thenDo E) := by
  unfold push
  congr 1
  funext _ _ _
  simp only [Route.assoc]

structure Ready (R : Roster i) (n : Nat) (C : Nat → Nat → Nat) : Prop where
  align : ∀ {j} {D : W.Route i j} {a}, a < n → D.go (C (a+1) W.h) < W.cap j →
    ∀ {q}, q ≤ W.d j → ∀ m, m ≤ W.h → (R.row D q).go (D.go (C a m)) = D.go (C (a+1) m)
  keep : ∀ {j k} {D : W.Route i j} {E : W.Route j k}, (D.thenDo E).go (C 0 0) < W.cap k →
    ∀ {q}, q ≤ W.d j → E.raise (R.row D q) = R.row (D.thenDo E) q

namespace Ready
variable {R : Roster i} (t : R.Ready n C)
include t

theorem tail (b : Block W i n C) (l : a+m ≤ n) :
    R.Ready m (fun z => C (a+z)) := by
  refine ⟨?_,?_⟩
  · intro j D z p h q g k d
    exact t.align (a := a+z) (by omega) h g k d
  intro j k D E h q g
  have z := Block.slot b (show a ≤ n by omega)
  exact t.keep ((D.thenDo E).take h (Nat.le_trans ((Route.refl i).nondecreasing z.low) z.reach)) g

theorem image (D : W.Route i j) : (R.push D).Ready n (fun z => D.go ∘ C z) := by
  constructor
  · intro k E a p h q g m l
    have z : (D.thenDo E).go (C (a+1) W.h) < W.cap k := by rw [Route.chain]; exact h
    have e := t.align p z g m l
    rw [Route.chain,Route.chain] at e
    exact e
  intro m k E F h q g
  have z : ((D.thenDo E).thenDo F).go (C 0 0) < W.cap k := by
    rw [Route.assoc,Route.chain]
    exact h
  have e := t.keep z g
  rw [Route.assoc] at e
  exact e

theorem shift (l : D.go (C 0 0) < W.cap j) (g : q ≤ W.d i) :
    D.raise (R.now q) = (R.push D).now q := by
  have h : ((Route.refl i).thenDo D).go (C 0 0) < W.cap j := by rwa [Route.id_first]
  rw [now_push]
  exact (t.keep h g).trans (congrArg (fun A : W.Route i j => R.row A q) (Route.id_first D))

theorem sync (b : Block W i n C) (g : q ≤ W.d i) (l : a < n) (m : Nat) (p : m ≤ W.h) :
    (R.now q).go (C a m) = C (a+1) m := by
  have c := (b.1 (a+1) l).column
  have k := (b.1 a (Nat.le_of_lt l)).column
  have h : (Route.refl i).go (C (a+1) W.h) < W.cap i := by rw [Route.same _ c.room]; exact c.room
  have z := t.align l h g m p
  rwa [Route.same _ (inside k p),Route.same _ (inside c p)] at z

end Ready
end Roster
end
end YarnI3
