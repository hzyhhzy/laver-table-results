import F1PA.ProtectRank
/-! Refusal transfer to the exact parameters in the seventh pair.
The intermediate column is Q A rather than Q C. -/
namespace F1PA.Protect
open LTF.A.Model
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 6000
variable {M W X Y : Type} [Ops M]
variable {k n m g d h t : M} {x y z u : W}
variable {P Q R T U V : W → Prop}

open Path
variable {F : Path M W}

variable {e : Bool}

open F1PA.Reading F1PA.Reading.Rays

namespace Look
variable (L : Look M)

structure Refusal where
  rank : M
  small : lt rank L.b
  test : Ranked L.rays rank
  values : L.rays.Tuple

def Refusal.here (k : L.Refusal) := k.test.holds k.values L.T

/-- The geometric input for the short direction. The slot and
identification laws concern arbitrary tuples of parameters and do
not require either sign of the read to be true. -/
structure Short (k : L.Refusal) where
  push : Push L.rays
  source : L.rays.Edge L.b L.O L.PO
  slot : ∀ w q, L.valid w → L.Prefix push w q →
    L.rays.Slots (L.A w q (num 0)) (L.rays.localMap (push.apply q w) k.values)
  route : ∀ w q, L.valid w → L.rays.fixes q (L.O (num 0)) →
    (∀ i, le i L.b → L.rays.row q (L.O i) = L.T i) → L.Prefix push w q →
    ∃ r : (L.box w (L.asDir q)).Route,
      k.test.holds (L.rays.stretch (L.rays.localMap (push.apply q w) k.values)
        (L.C w q (num 0))) (L.C w q) →
        (L.box w (L.asDir q)).reject (r.I r.shifted) (r.I r.y)

variable {L} [IsPA M] {k : L.Refusal}
theorem Short.transfer (t : L.Short k) (d : k.here) (w q : L.rays.Row)
    (v : L.valid w) (p : L.Prefix t.push w q) :
    k.test.holds (L.rays.stretch (L.rays.localMap (t.push.apply q w) k.values)
        (L.C w q (num 0))) (L.C w q) := by
  have a := succ_le_of_lt k.small
  have r := lt_trans (p.image.before a) (p.image.inside (zero_le _))
  have safe : lt (L.rays.row (t.push.apply q w) (L.T (S k.rank))) L.rays.cap := by
    rwa [p.arrived _ a]
  have m := k.test.move _ _ _ safe d
  have h := k.test.at_prefix a m p.arrived r
  exact k.test.across p.image (t.slot w q v p) k.small h

theorem Short.back (t : L.Short k) (d : k.here) (w : L.test.Candidate) :
    ∃ i, ∃ r : (L.test.atImage w i).Route,
      (L.test.atImage w i).reject (r.I r.shifted) (r.I r.y) := by
  obtain ⟨q,f,u,h,p⟩ := L.prefix_move t.push t.source w
  obtain ⟨r,l⟩ := t.route w.val q w.property f u p
  exact ⟨⟨L.asDir q,h⟩,r,l (t.transfer d _ _ w.property p)⟩

end Look
end
end F1PA.Protect
