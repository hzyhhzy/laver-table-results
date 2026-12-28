import YarnChoice.Hu
import LTF.CHOICE.TapeLift

/-! In V_lambda only bounded parts of the iteration need be sets.
For each consecutive triple it is enough to have a segment of the
iteration presenting those two projections. No single condition or
iteration in V_lambda has to cover all critical indices. -/
namespace YarnChoice
open LTF.G LTF.CHOICE LTF.CHOICE.Lift LTF.CHOICE.Lift.Iteration
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 7500
variable {X : Type} {r : X → X → Prop} {S : Base r}

inductive Triple (S : Base r) : (P Q R : Poset r) →
    Projection P.order Q.order → Projection Q.order R.order → X → X → X → Prop where
  | segment {P L : Poset r} {D : Policy P} {A : Parameters X} {levels f t s : X}
      {B : Segment D A levels f t L} {N : Network P}
      (F : B.Frame N s) (limits : ∀ θ, r θ D.direct → Limit r θ) (data : F.MasterData S)
      {a b c : Sites r D.tail} (ab : r a.val b.val) (bc : r b.val c.val)
      (db : r b.val D.direct) (dc : r c.val D.direct) :
      Triple S (F.side a) (F.side b) (F.side c)
        (F.between limits ab) (F.between limits bc) a.val b.val c.val

namespace Triple
variable {P Q R : Poset r}
  {π : Projection P.order Q.order} {σ : Projection Q.order R.order}
  {a b c : X} {j : X → X} (T : Triple S P Q R π σ a b c)

include T

theorem pad (p : P.Cond) : ∃ q, π.down q = p := by
  cases T with
  | segment F limits _ ab _ _ _ => exact padding F limits ab p

theorem start {φ : P.Cond → Q.Cond} (h : ∀ x, (φ x).val = x.val) (p : Q.Cond) :
    Aligned π φ p := by
  cases T with
  | segment F limits _ ab _ _ _ => exact F.masterStart limits ab h p

theorem advance (E : Action r id j j Q R b c)
    (act : ∃ g, ∀ (p : Q.Cond) y, Reads r g p.val y ↔ (E.image p).val = y)
    (ht : j a = b) {φ : P.Cond → Q.Cond} (e : ∀ p, (φ p).val = j p.val)
    (p : Q.Cond) (h : Aligned π φ p) :
    ∃ q, σ.down q = p ∧ Aligned σ E.image q := by
  cases T with
  | segment F limits data ab bc db dc =>
    exact F.masterStep limits S data ab bc db dc E act ⟨_,rfl,ht⟩ h e

end Triple

/-- Parameters to which the bounded master theorem is applied. All
images are taken by one elementary map. The action on conditions is
required to be a ground set on each of the bounded carriers used. -/
structure Critical (U : System r) (S : Base r) (j : X → X) where
  κ : Nat → X
  elementary : LTF.CHOICE.Elementary r r j
  next : ∀ i, j (κ i) = κ (i+1)
  base : ∀ i, j (U.P i).base = (U.P (i+1)).base
  graph : ∀ i, j (U.P i).graph = (U.P (i+1)).graph
  fixes : ∀ p : (U.P 0).Cond, j p.val = p.val
  restrictions : ∀ i, ∃ g, ∀ (p : (U.P i).Cond) y, Reads r g p.val y ↔ j p.val = y
  intervals : ∀ i, Triple S (U.P i) (U.P (i+1)) (U.P (i+2))
    (U.proj i) (U.proj (i+1)) (κ i) (κ (i+1)) (κ (i+2))

namespace Critical
variable {U : System r} {j : X → X} (C : Critical U S j)

theorem action (i : Nat) :
    Action r id j j (U.P i) (U.P (i+1)) (C.κ i) (C.κ (i+1)) :=
  ⟨⟨fun _ _ h => h,fun _ _ => Iff.rfl,fun _ z _ => ⟨z,rfl⟩⟩,
    C.elementary.asTV (C.κ 0),fun _ => rfl,⟨_,rfl,C.next i⟩,
      ⟨_,rfl,C.base i⟩,⟨_,rfl,C.graph i⟩⟩

def masters : U.stages.Masters where
  move := fun i => (C.action i).image
  pad := (C.intervals 0).pad
  start := (C.intervals 0).start C.fixes
  extend := fun i p h => (C.intervals i).advance (C.action (i+1)) (C.restrictions (i+1))
    (C.next i) (fun _ => rfl) p h

end Critical
end
end YarnChoice
